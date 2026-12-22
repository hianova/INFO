/* SPDX-License-Identifier: MIT */
#include "info_bundle_internal.h"

#include "flow_prim.h"
#include "info_sheaf.h"

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#define LSHB_TEXT_PROBE   4096U
#define LSHB_PATH_BUF_CAP 4096U

static bool ident_byte(uint8_t c, bool start) {
    bool alpha = (c >= (uint8_t)'a' && c <= (uint8_t)'z') ||
                 (c >= (uint8_t)'A' && c <= (uint8_t)'Z') || (c == (uint8_t)'_');
    return alpha || (!start && c >= (uint8_t)'0' && c <= (uint8_t)'9');
}

static bool is_text_blob(const uint8_t *data, size_t len) {
    if (len == 0U) {
        return false;
    }
    size_t n = (len < LSHB_TEXT_PROBE) ? len : LSHB_TEXT_PROBE;
    return memchr(data, 0, n) == NULL;
}

typedef struct {
    uint8_t *ptr;
    size_t len;
    size_t cap;
} byte_vec_t;

static void bvec_free(byte_vec_t *v) {
    free(v->ptr);
    v->ptr = NULL;
    v->len = 0U;
    v->cap = 0U;
}

static bool bvec_reserve(byte_vec_t *v, size_t add) {
    if (add > SIZE_MAX - v->len) {
        return false;
    }
    size_t need = v->len + add;
    if (need <= v->cap) {
        return true;
    }
    size_t ncap = (v->cap == 0U) ? 4096U : v->cap;
    while (ncap < need) {
        if (ncap > SIZE_MAX / 2U) {
            ncap = need;
            break;
        }
        ncap *= 2U;
    }
    uint8_t *np = (uint8_t *)realloc(v->ptr, ncap);
    if (np == NULL) {
        return false;
    }
    v->ptr = np;
    v->cap = ncap;
    return true;
}

static bool bvec_push(byte_vec_t *v, const void *src, size_t n) {
    if (n == 0U) {
        return true;
    }
    if (!bvec_reserve(v, n)) {
        return false;
    }
    memcpy(v->ptr + v->len, src, n);
    v->len += n;
    return true;
}

typedef struct {
    char rel[INFO_LSHB_MAX_PATH_LEN];
    uint16_t rel_len;
    uint32_t raw_len;
    uint16_t entry_flags;
    uint32_t first_chunk;
    uint32_t chunk_count;
    uint64_t raw_fnv64;
} pack_file_t;

typedef struct {
    pack_file_t *items;
    uint32_t count;
    uint32_t cap;
} file_list_t;

static void flist_free(file_list_t *fl) {
    free(fl->items);
    fl->items = NULL;
    fl->count = 0U;
    fl->cap = 0U;
}

static bool flist_add(file_list_t *fl, const char *rel, size_t rel_len) {
    if (fl->count >= INFO_LSHB_MAX_FILES || !info_bundle__check_safe_rel_path(rel, rel_len)) {
        return false;
    }
    if (fl->count == fl->cap) {
        uint32_t ncap = (fl->cap == 0U) ? 64U : (fl->cap * 2U);
        if (ncap > INFO_LSHB_MAX_FILES) {
            ncap = INFO_LSHB_MAX_FILES;
        }
        pack_file_t *ni = (pack_file_t *)realloc(fl->items, (size_t)ncap * sizeof(*ni));
        if (ni == NULL) {
            return false;
        }
        fl->items = ni;
        fl->cap = ncap;
    }
    pack_file_t *pf = &fl->items[fl->count++];
    memset(pf, 0, sizeof(*pf));
    memcpy(pf->rel, rel, rel_len);
    pf->rel[rel_len] = '\0';
    pf->rel_len = (uint16_t)rel_len;
    return true;
}

static bool should_skip_dir_name(const char *name) {
    return (strcmp(name, ".") == 0) || (strcmp(name, "..") == 0) || (strcmp(name, ".git") == 0) ||
           (strcmp(name, "build") == 0);
}

static bool collect_dir_rec(const char *root, const char *rel_prefix, file_list_t *out) {
    char dir_full[LSHB_PATH_BUF_CAP];
    int dn = 0;
    if (rel_prefix[0] == '\0') {
        dn = snprintf(dir_full, sizeof(dir_full), "%s", root);
    } else {
        dn = snprintf(dir_full, sizeof(dir_full), "%s/%s", root, rel_prefix);
    }
    if (dn < 0 || (size_t)dn >= sizeof(dir_full)) {
        return false;
    }
    DIR *dp = opendir(dir_full);
    if (dp == NULL) {
        return false;
    }
    bool ok = true;
    struct dirent *ent = NULL;
    while (ok && (ent = readdir(dp)) != NULL) {
        const char *name = ent->d_name;
        if (should_skip_dir_name(name)) {
            continue;
        }
        char child_rel[INFO_LSHB_MAX_PATH_LEN];
        int rn = 0;
        if (rel_prefix[0] == '\0') {
            rn = snprintf(child_rel, sizeof(child_rel), "%s", name);
        } else {
            rn = snprintf(child_rel, sizeof(child_rel), "%s/%s", rel_prefix, name);
        }
        if (rn <= 0 || (size_t)rn >= sizeof(child_rel)) {
            ok = false;
            break;
        }
        char child_full[LSHB_PATH_BUF_CAP];
        int fn = snprintf(child_full, sizeof(child_full), "%s/%s", root, child_rel);
        if (fn <= 0 || (size_t)fn >= sizeof(child_full)) {
            ok = false;
            break;
        }
        struct stat st;
        if (lstat(child_full, &st) != 0) {
            ok = false;
            break;
        }
        if (S_ISDIR(st.st_mode)) {
            ok = collect_dir_rec(root, child_rel, out);
        } else if (S_ISREG(st.st_mode)) {
            ok = flist_add(out, child_rel, (size_t)rn);
        }
    }
    closedir(dp);
    return ok;
}

static int cmp_pack_file(const void *a, const void *b) {
    const pack_file_t *pa = (const pack_file_t *)a;
    const pack_file_t *pb = (const pack_file_t *)b;
    return strcmp(pa->rel, pb->rel);
}

typedef struct {
    char *str;
    uint8_t len;
    uint16_t *fids;
    uint16_t count;
    uint16_t cap;
} gsym_entry_t;

typedef struct {
    gsym_entry_t *entries;
    uint32_t *ht;
    uint32_t ht_mask;
    uint32_t count;
    uint32_t cap;
} gsym_tbl_t;

static void gsym_free(gsym_tbl_t *gt) {
    if (gt->entries != NULL) {
        for (uint32_t i = 0U; i < gt->count; i++) {
            free(gt->entries[i].str);
            free(gt->entries[i].fids);
        }
        free(gt->entries);
    }
    free(gt->ht);
    memset(gt, 0, sizeof(*gt));
}

static bool gsym_init(gsym_tbl_t *gt, uint32_t ht_size) {
    memset(gt, 0, sizeof(*gt));
    gt->ht = (uint32_t *)malloc((size_t)ht_size * sizeof(uint32_t));
    if (gt->ht == NULL) {
        return false;
    }
    for (uint32_t i = 0U; i < ht_size; i++) {
        gt->ht[i] = UINT32_MAX;
    }
    gt->ht_mask = ht_size - 1U;
    return true;
}

static bool gsym_rehash(gsym_tbl_t *gt) {
    uint32_t old_sz = gt->ht_mask + 1U;
    if (old_sz > (UINT32_MAX / 2U)) {
        return false;
    }
    uint32_t new_sz = old_sz * 2U;
    uint32_t *nht = (uint32_t *)malloc((size_t)new_sz * sizeof(uint32_t));
    if (nht == NULL) {
        return false;
    }
    for (uint32_t i = 0U; i < new_sz; i++) {
        nht[i] = UINT32_MAX;
    }
    uint32_t nmask = new_sz - 1U;
    for (uint32_t i = 0U; i < gt->count; i++) {
        uint64_t h = flow_fnv1a64_bytes(gt->entries[i].str, gt->entries[i].len);
        uint32_t slot = (uint32_t)h & nmask;
        for (uint32_t probe = 0U; probe < new_sz; probe++) {
            uint32_t cur = (slot + probe) & nmask;
            if (nht[cur] == UINT32_MAX) {
                nht[cur] = i;
                break;
            }
        }
    }
    free(gt->ht);
    gt->ht = nht;
    gt->ht_mask = nmask;
    return true;
}

static bool gsym_record(gsym_tbl_t *gt, const uint8_t *tok, size_t tlen, uint16_t fid) {
    if (tlen < INFO_LSHB_INT_MIN_IDENT || tlen > INFO_LSHB_INT_MAX_IDENT) {
        return true;
    }
    if ((gt->count + 1U) * 2U > (gt->ht_mask + 1U)) {
        if (!gsym_rehash(gt)) {
            return false;
        }
    }
    uint32_t ht_sz = gt->ht_mask + 1U;
    uint32_t slot = (uint32_t)flow_fnv1a64_bytes(tok, tlen) & gt->ht_mask;
    uint32_t idx = UINT32_MAX;
    for (uint32_t probe = 0U; probe < ht_sz; probe++) {
        uint32_t cur = (slot + probe) & gt->ht_mask;
        uint32_t cid = gt->ht[cur];
        if (cid == UINT32_MAX) {
            slot = cur;
            break;
        }
        if ((size_t)gt->entries[cid].len == tlen && memcmp(gt->entries[cid].str, tok, tlen) == 0) {
            idx = cid;
            break;
        }
    }
    if (idx == UINT32_MAX) {
        if (gt->count >= INFO_LSHB_MAX_SYMS) {
            return true;
        }
        if (gt->count == gt->cap) {
            uint32_t ncap = (gt->cap == 0U) ? 1024U : (gt->cap * 2U);
            if (ncap > INFO_LSHB_MAX_SYMS) {
                ncap = INFO_LSHB_MAX_SYMS;
            }
            gsym_entry_t *ne = (gsym_entry_t *)realloc(gt->entries, (size_t)ncap * sizeof(*ne));
            if (ne == NULL) {
                return false;
            }
            gt->entries = ne;
            gt->cap = ncap;
        }
        idx = gt->count;
        gsym_entry_t *e = &gt->entries[idx];
        memset(e, 0, sizeof(*e));
        e->str = (char *)malloc(tlen + 1U);
        if (e->str == NULL) {
            return false;
        }
        memcpy(e->str, tok, tlen);
        e->str[tlen] = '\0';
        e->len = (uint8_t)tlen;
        gt->count++;
        gt->ht[slot] = idx;
    }
    gsym_entry_t *e = &gt->entries[idx];
    if (e->count > 0U && e->fids[e->count - 1U] == fid) {
        return true;
    }
    if (e->count == e->cap) {
        uint16_t ncap = (e->cap == 0U) ? 4U : (uint16_t)(e->cap * 2U);
        if (e->cap >= (UINT16_MAX / 2U)) {
            return false;
        }
        uint16_t *nf = (uint16_t *)realloc(e->fids, (size_t)ncap * sizeof(uint16_t));
        if (nf == NULL) {
            return false;
        }
        e->fids = nf;
        e->cap = ncap;
    }
    e->fids[e->count++] = fid;
    return true;
}

static bool gsym_scan_text(gsym_tbl_t *gt, const uint8_t *buf, size_t len, uint16_t fid) {
    if (gt == NULL || (len > 0U && buf == NULL)) {
        return false;
    }
    size_t i = 0U;
    while (i < len) {
        if (ident_byte(buf[i], true)) {
            size_t j = i + 1U;
            while (j < len && ident_byte(buf[j], false)) {
                j++;
            }
            if (!gsym_record(gt, &buf[i], j - i, fid)) {
                return false;
            }
            i = j;
        } else {
            i++;
        }
    }
    return true;
}

static int cmp_gsym_entry(const void *a, const void *b) {
    const gsym_entry_t *ea = (const gsym_entry_t *)a;
    const gsym_entry_t *eb = (const gsym_entry_t *)b;
    return strcmp(ea->str, eb->str);
}

static bool gsym_serialize(gsym_tbl_t *gt, uint32_t num_files, byte_vec_t *out_raw) {
    if (gt->count == 0U || gt->entries == NULL) {
        return true;
    }
    qsort(gt->entries, (size_t)gt->count, sizeof(gt->entries[0]), cmp_gsym_entry);
    uint8_t hdr[INFO_LSHB_INT_SYM_HDR];
    info_bundle__wr_u32_le(hdr, gt->count);
    info_bundle__wr_u32_le(hdr + 4U, num_files);
    if (!bvec_push(out_raw, hdr, sizeof(hdr))) {
        return false;
    }
    const char *prev = "";
    uint8_t prev_len = 0U;
    for (uint32_t i = 0U; i < gt->count; i++) {
        const gsym_entry_t *e = &gt->entries[i];
        if (e->str == NULL) {
            return false;
        }
        uint8_t pref = 0U;
        while (pref < prev_len && pref < e->len && prev[pref] == e->str[pref]) {
            pref++;
        }
        uint8_t sfx_len = (uint8_t)(e->len - pref);
        uint8_t rec_hdr[4];
        rec_hdr[0] = pref;
        rec_hdr[1] = sfx_len;
        info_bundle__wr_u16_le(rec_hdr + 2U, e->count);
        if (!bvec_push(out_raw, rec_hdr, sizeof(rec_hdr)) ||
            !bvec_push(out_raw, e->str + pref, (size_t)sfx_len)) {
            return false;
        }
        if (e->count > 0U && e->fids == NULL) {
            return false;
        }
        uint16_t prev_fid = 0U;
        for (uint16_t k = 0U; k < e->count; k++) {
            uint16_t delta = (k == 0U) ? e->fids[0] : (uint16_t)(e->fids[k] - prev_fid);
            prev_fid = e->fids[k];
            uint8_t dbuf[2];
            info_bundle__wr_u16_le(dbuf, delta);
            if (!bvec_push(out_raw, dbuf, sizeof(dbuf))) {
                return false;
            }
        }
        prev = e->str;
        prev_len = e->len;
    }
    return true;
}

static bool gsym_serialize_fast(gsym_tbl_t *gt, uint32_t num_files, byte_vec_t *out_raw) {
    if (gt->count == 0U || gt->entries == NULL) {
        return true;
    }
    qsort(gt->entries, (size_t)gt->count, sizeof(gt->entries[0]), cmp_gsym_entry);
    size_t tbl_bytes = (size_t)gt->count * 4U;
    size_t hdr_total = INFO_LSHB_INT_SYM_HDR + tbl_bytes;
    if (!bvec_reserve(out_raw, hdr_total)) {
        return false;
    }
    info_bundle__wr_u32_le(out_raw->ptr, gt->count);
    info_bundle__wr_u32_le(out_raw->ptr + 4U, num_files);
    out_raw->len = hdr_total;

    for (uint32_t i = 0U; i < gt->count; i++) {
        const gsym_entry_t *e = &gt->entries[i];
        if (e->str == NULL || e->len == 0U || e->len > INFO_LSHB_INT_MAX_IDENT || e->count == 0U ||
            e->count > num_files || e->fids == NULL || out_raw->len > INFO_LSHB_MAX_BUNDLE_BYTES) {
            return false;
        }
        uint32_t off = (uint32_t)out_raw->len;
        info_bundle__wr_u32_le(out_raw->ptr + INFO_LSHB_INT_SYM_HDR + ((size_t)i * 4U), off);
        uint8_t rec_hdr[3];
        rec_hdr[0] = e->len;
        info_bundle__wr_u16_le(rec_hdr + 1U, e->count);
        if (!bvec_push(out_raw, rec_hdr, sizeof(rec_hdr)) ||
            !bvec_push(out_raw, e->str, (size_t)e->len)) {
            return false;
        }
        for (uint16_t k = 0U; k < e->count; k++) {
            uint8_t fbuf[2];
            info_bundle__wr_u16_le(fbuf, e->fids[k]);
            if (!bvec_push(out_raw, fbuf, sizeof(fbuf))) {
                return false;
            }
        }
    }
    return out_raw->len <= INFO_LSHB_MAX_BUNDLE_BYTES;
}

static bool read_regular_file_nofollow(const char *path, uint8_t **out_buf, size_t *out_len) {
    int fd = open(path, O_RDONLY | O_NOFOLLOW);
    if (fd < 0) {
        return false;
    }
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_size < 0 ||
        (uint64_t)st.st_size > (uint64_t)INFO_LSHB_MAX_FILE_BYTES) {
        (void)close(fd);
        return false;
    }
    size_t sz = (size_t)st.st_size;
    uint8_t *buf = (uint8_t *)malloc((sz > 0U) ? sz : 1U);
    if (buf == NULL) {
        (void)close(fd);
        return false;
    }
    size_t got = 0U;
    while (got < sz) {
        ssize_t r = read(fd, buf + got, sz - got);
        if (r < 0) {
            if (errno == EINTR) {
                continue;
            }
            free(buf);
            (void)close(fd);
            return false;
        }
        if (r == 0) {
            break;
        }
        got += (size_t)r;
    }
    (void)close(fd);
    if (got != sz) {
        free(buf);
        return false;
    }
    *out_buf = buf;
    *out_len = sz;
    return true;
}

static bool ensure_out_dir_allow_symlinks(const char *out_dir, char clean_out[LSHB_PATH_BUF_CAP]) {
    if (out_dir == NULL || out_dir[0] == '\0') {
        return false;
    }
    size_t len = strlen(out_dir);
    if (len >= LSHB_PATH_BUF_CAP) {
        return false;
    }
    memcpy(clean_out, out_dir, len + 1U);
    while (len > 1U && clean_out[len - 1U] == '/') {
        clean_out[--len] = '\0';
    }
    for (size_t i = 1U; i < len; i++) {
        if (clean_out[i] == '/') {
            clean_out[i] = '\0';
            if (mkdir(clean_out, 0755) != 0 && errno != EEXIST) {
                return false;
            }
            struct stat st;
            if (stat(clean_out, &st) != 0 || !S_ISDIR(st.st_mode)) {
                return false;
            }
            clean_out[i] = '/';
        }
    }
    if (mkdir(clean_out, 0755) != 0 && errno != EEXIST) {
        return false;
    }
    struct stat st;
    return stat(clean_out, &st) == 0 && S_ISDIR(st.st_mode);
}

static bool ensure_rel_parent_dirs_nofollow(const char *clean_out_dir, const char *rel_path) {
    size_t rlen = strlen(rel_path);
    for (size_t i = 0U; i < rlen; i++) {
        if (rel_path[i] == '/') {
            char sub[LSHB_PATH_BUF_CAP];
            int sn = (strcmp(clean_out_dir, "/") == 0)
                         ? snprintf(sub, sizeof(sub), "/%.*s", (int)i, rel_path)
                         : snprintf(sub, sizeof(sub), "%s/%.*s", clean_out_dir, (int)i, rel_path);
            if (sn <= 0 || (size_t)sn >= sizeof(sub)) {
                return false;
            }
            if (mkdir(sub, 0755) != 0 && errno != EEXIST) {
                return false;
            }
            struct stat st;
            if (lstat(sub, &st) != 0 || !S_ISDIR(st.st_mode)) {
                return false;
            }
        }
    }
    return true;
}

static bool write_file_nofollow(const char *clean_out_dir, const char *rel_path,
                                const uint8_t *data, size_t len) {
    if (!ensure_rel_parent_dirs_nofollow(clean_out_dir, rel_path)) {
        return false;
    }
    char full_path[LSHB_PATH_BUF_CAP];
    int fn = (strcmp(clean_out_dir, "/") == 0)
                 ? snprintf(full_path, sizeof(full_path), "/%s", rel_path)
                 : snprintf(full_path, sizeof(full_path), "%s/%s", clean_out_dir, rel_path);
    if (fn <= 0 || (size_t)fn >= sizeof(full_path)) {
        return false;
    }
    int fd = open(full_path, O_WRONLY | O_CREAT | O_TRUNC | O_NOFOLLOW, 0644);
    if (fd < 0) {
        return false;
    }
    size_t off = 0U;
    bool ok = true;
    while (off < len) {
        ssize_t w = write(fd, data + off, len - off);
        if (w <= 0) {
            if (w < 0 && errno == EINTR) {
                continue;
            }
            ok = false;
            break;
        }
        off += (size_t)w;
    }
    if (close(fd) != 0) {
        ok = false;
    }
    return ok;
}

static bool pack_single_chunk(info_codec_ws_t *ws, const uint8_t *raw, size_t chunk_len,
                              const char *rel_path, uint8_t **out_bytes, size_t *out_len,
                              uint8_t *out_codec) {
    if (chunk_len >= INFO_LSHB_INT_SMALL_THRESH) {
        uint8_t *lsh_buf = NULL;
        size_t lsh_len = 0U;
        info_sheaf_stats_t st;
        if (!info_sheaf_pack(raw, chunk_len, INFO_SHEAF_LANG_AUTO, rel_path, &lsh_buf, &lsh_len,
                             &st)) {
            return false;
        }
        if (st.mode_selected == INFO_SHEAF_MODE_INF1_L0 && lsh_len > INFO_LSH2_HDR_BYTES) {
            size_t inf_len = lsh_len - INFO_LSH2_HDR_BYTES;
            if (inf_len < chunk_len) {
                uint8_t *inf_buf = (uint8_t *)malloc(inf_len);
                if (inf_buf == NULL) {
                    free(lsh_buf);
                    return false;
                }
                memcpy(inf_buf, lsh_buf + INFO_LSH2_HDR_BYTES, inf_len);
                free(lsh_buf);
                *out_bytes = inf_buf;
                *out_len = inf_len;
                *out_codec = INFO_LSHB_CODEC_INF1;
                return true;
            }
        } else if (lsh_len < chunk_len) {
            *out_bytes = lsh_buf;
            *out_len = lsh_len;
            *out_codec = INFO_LSHB_CODEC_LSH2;
            return true;
        }
        free(lsh_buf);
    } else if (chunk_len > 0U) {
        uint8_t *inf_buf = NULL;
        size_t inf_len = 0U;
        if (info_bundle__inf1_pack_chunk(ws, raw, chunk_len, &inf_buf, &inf_len)) {
            if (inf_len < chunk_len) {
                *out_bytes = inf_buf;
                *out_len = inf_len;
                *out_codec = INFO_LSHB_CODEC_INF1;
                return true;
            }
            free(inf_buf);
        }
    }
    uint8_t *raw_copy = (uint8_t *)malloc(chunk_len);
    if (raw_copy == NULL) {
        return false;
    }
    memcpy(raw_copy, raw, chunk_len);
    *out_bytes = raw_copy;
    *out_len = chunk_len;
    *out_codec = INFO_LSHB_CODEC_RAW;
    return true;
}

bool info_bundle_pack_dir_ex(const char *dir_path, uint32_t idx_mode, uint8_t **out_buf,
                             size_t *out_len, info_bundle_stats_t *out_stats) {
    if (dir_path == NULL || dir_path[0] == '\0' || out_buf == NULL || out_len == NULL) {
        return false;
    }
    if (idx_mode != INFO_BUNDLE_IDX_COMPACT && idx_mode != INFO_BUNDLE_IDX_FAST) {
        return false;
    }
    *out_buf = NULL;
    *out_len = 0U;

    file_list_t fl;
    memset(&fl, 0, sizeof(fl));
    if (!collect_dir_rec(dir_path, "", &fl)) {
        flist_free(&fl);
        return false;
    }
    if (fl.count > 1U) {
        qsort(fl.items, (size_t)fl.count, sizeof(fl.items[0]), cmp_pack_file);
    }

    info_codec_ws_t *ws = (info_codec_ws_t *)calloc(1U, sizeof(*ws));
    gsym_tbl_t gt;
    if (ws == NULL || !gsym_init(&gt, 16384U)) {
        free(ws);
        flist_free(&fl);
        return false;
    }

    byte_vec_t payload = {0};
    byte_vec_t path_pool = {0};
    byte_vec_t file_tbl = {0};
    byte_vec_t chunk_tbl = {0};
    byte_vec_t sym_raw = {0};
    uint8_t *sym_cmp = NULL;
    size_t sym_cmp_len = 0U;
    uint32_t total_chunks = 0U;
    uint32_t n_lsh2 = 0U;
    uint32_t n_inf1 = 0U;
    uint32_t n_raw = 0U;
    uint64_t total_raw = 0U;
    bool ok = true;

    for (uint32_t fid = 0U; ok && fid < fl.count; fid++) {
        pack_file_t *pf = &fl.items[fid];
        char full[LSHB_PATH_BUF_CAP];
        int fn = snprintf(full, sizeof(full), "%s/%s", dir_path, pf->rel);
        if (fn <= 0 || (size_t)fn >= sizeof(full)) {
            ok = false;
            break;
        }
        uint8_t *fbuf = NULL;
        size_t flen = 0U;
        if (!read_regular_file_nofollow(full, &fbuf, &flen) || fbuf == NULL) {
            free(fbuf);
            ok = false;
            break;
        }
        pf->raw_len = (uint32_t)flen;
        pf->raw_fnv64 = (flen > 0U) ? flow_fnv1a64_bytes(fbuf, flen) : INFO_FNV1A_OFFSET;
        pf->first_chunk = total_chunks;
        total_raw += (uint64_t)flen;
        if (is_text_blob(fbuf, flen)) {
            pf->entry_flags = INFO_LSHB_FILE_TEXT;
            ok = gsym_scan_text(&gt, fbuf, flen, (uint16_t)fid);
        }
        uint32_t path_off = (uint32_t)path_pool.len;
        ok = ok && bvec_push(&path_pool, pf->rel, (size_t)pf->rel_len + 1U);

        size_t off = 0U;
        while (ok && off < flen) {
            size_t take = flen - off;
            if (take > INFO_LSHB_CHUNK_BYTES) {
                take = INFO_LSHB_CHUNK_BYTES;
            }
            uint8_t *cbuf = NULL;
            size_t clen = 0U;
            uint8_t codec = 0U;
            ok = pack_single_chunk(ws, fbuf + off, take, pf->rel, &cbuf, &clen, &codec);
            if (ok && clen < (UINT32_C(1) << 30U)) {
                uint8_t crec[INFO_LSHB_CHUNK_REC_BYTES];
                uint32_t meta = ((uint32_t)codec << 30U) | (uint32_t)clen;
                info_bundle__wr_u32_le(crec, (uint32_t)take);
                info_bundle__wr_u32_le(crec + 4U, meta);
                ok = bvec_push(&chunk_tbl, crec, sizeof(crec)) && bvec_push(&payload, cbuf, clen);
                if (codec == INFO_LSHB_CODEC_LSH2) {
                    n_lsh2++;
                } else if (codec == INFO_LSHB_CODEC_INF1) {
                    n_inf1++;
                } else {
                    n_raw++;
                }
                pf->chunk_count++;
                total_chunks++;
            } else {
                ok = false;
            }
            free(cbuf);
            off += take;
        }
        free(fbuf);

        uint8_t frec[INFO_LSHB_FILE_REC_BYTES];
        info_bundle__wr_u32_le(frec, path_off);
        info_bundle__wr_u16_le(frec + 4U, pf->rel_len);
        info_bundle__wr_u16_le(frec + 6U, pf->entry_flags);
        info_bundle__wr_u32_le(frec + 8U, pf->raw_len);
        info_bundle__wr_u32_le(frec + 12U, pf->chunk_count);
        info_put_u64_le_pub(frec + 16U, pf->raw_fnv64);
        ok = ok && bvec_push(&file_tbl, frec, sizeof(frec));
    }

    const uint8_t *sym_fiber_ptr = NULL;
    size_t sym_fiber_len = 0U;
    if (ok && gt.count > 0U) {
        if (idx_mode == INFO_BUNDLE_IDX_FAST) {
            ok = gsym_serialize_fast(&gt, fl.count, &sym_raw) && sym_raw.ptr != NULL;
            sym_fiber_ptr = sym_raw.ptr;
            sym_fiber_len = sym_raw.len;
        } else {
            ok = gsym_serialize(&gt, fl.count, &sym_raw) && sym_raw.ptr != NULL &&
                 info_bundle__inf1_pack_chunk(ws, sym_raw.ptr, sym_raw.len, &sym_cmp, &sym_cmp_len);
            sym_fiber_ptr = sym_cmp;
            sym_fiber_len = sym_cmp_len;
        }
    }

    uint8_t *bundle = NULL;
    size_t bundle_len = 0U;
    uint64_t bfnv = 0U;
    size_t manifest_len = file_tbl.len + chunk_tbl.len + path_pool.len;
    if (ok) {
        if (manifest_len > INFO_LSHB_MAX_BUNDLE_BYTES - INFO_LSHB_HDR_BYTES ||
            sym_fiber_len > INFO_LSHB_MAX_BUNDLE_BYTES - INFO_LSHB_HDR_BYTES - manifest_len ||
            payload.len >
                INFO_LSHB_MAX_BUNDLE_BYTES - INFO_LSHB_HDR_BYTES - manifest_len - sym_fiber_len) {
            ok = false;
        } else {
            bundle_len = INFO_LSHB_HDR_BYTES + manifest_len + sym_fiber_len + payload.len;
            bundle = (uint8_t *)malloc(bundle_len);
        }
        if (!ok || bundle == NULL) {
            ok = false;
        } else {
            size_t pos = INFO_LSHB_HDR_BYTES;
            if (file_tbl.ptr != NULL && file_tbl.len > 0U) {
                memcpy(bundle + pos, file_tbl.ptr, file_tbl.len);
                pos += file_tbl.len;
            }
            if (chunk_tbl.ptr != NULL && chunk_tbl.len > 0U) {
                memcpy(bundle + pos, chunk_tbl.ptr, chunk_tbl.len);
                pos += chunk_tbl.len;
            }
            if (path_pool.ptr != NULL && path_pool.len > 0U) {
                memcpy(bundle + pos, path_pool.ptr, path_pool.len);
                pos += path_pool.len;
            }
            uint64_t mfnv = (manifest_len > 0U)
                                ? flow_fnv1a64_bytes(bundle + INFO_LSHB_HDR_BYTES, manifest_len)
                                : INFO_FNV1A_OFFSET;
            if (sym_fiber_ptr != NULL && sym_fiber_len > 0U) {
                memcpy(bundle + pos, sym_fiber_ptr, sym_fiber_len);
                pos += sym_fiber_len;
            }
            if (payload.ptr != NULL && payload.len > 0U) {
                memcpy(bundle + pos, payload.ptr, payload.len);
            }
            bfnv =
                flow_fnv1a64_bytes(bundle + INFO_LSHB_HDR_BYTES, bundle_len - INFO_LSHB_HDR_BYTES);

            info_bundle__wr_u32_le(bundle, INFO_LSHB_MAGIC);
            info_bundle__wr_u16_le(bundle + 4U, INFO_LSHB_VERSION);
            info_bundle__wr_u16_le(bundle + 6U, (uint16_t)idx_mode);
            info_bundle__wr_u32_le(bundle + 8U, fl.count);
            info_bundle__wr_u32_le(bundle + 12U, total_chunks);
            info_bundle__wr_u32_le(bundle + 16U, (uint32_t)path_pool.len);
            info_bundle__wr_u32_le(bundle + 20U, (uint32_t)sym_raw.len);
            info_bundle__wr_u32_le(bundle + 24U, (uint32_t)sym_fiber_len);
            info_bundle__wr_u32_le(bundle + 28U, gt.count);
            info_put_u64_le_pub(bundle + 32U, total_raw);
            info_put_u64_le_pub(bundle + 40U, (uint64_t)payload.len);
            info_put_u64_le_pub(bundle + 48U, mfnv);
            info_put_u64_le_pub(bundle + 56U, bfnv);

            if (out_stats != NULL) {
                memset(out_stats, 0, sizeof(*out_stats));
                out_stats->num_files = fl.count;
                out_stats->num_chunks = total_chunks;
                out_stats->num_lsh2_chunks = n_lsh2;
                out_stats->num_inf1_chunks = n_inf1;
                out_stats->num_raw_chunks = n_raw;
                out_stats->num_global_syms = gt.count;
                out_stats->raw_bytes = (size_t)total_raw;
                out_stats->payload_bytes = payload.len;
                out_stats->sym_idx_raw_bytes = sym_raw.len;
                out_stats->sym_idx_cmp_bytes = sym_fiber_len;
                out_stats->manifest_bytes = INFO_LSHB_HDR_BYTES + manifest_len;
                out_stats->bundle_bytes = bundle_len;
                out_stats->bundle_fnv64 = bfnv;
            }
            *out_buf = bundle;
            *out_len = bundle_len;
        }
    }

    free(sym_cmp);
    bvec_free(&sym_raw);
    bvec_free(&chunk_tbl);
    bvec_free(&file_tbl);
    bvec_free(&path_pool);
    bvec_free(&payload);
    gsym_free(&gt);
    free(ws);
    flist_free(&fl);
    return ok;
}

bool info_bundle_pack_dir(const char *dir_path, uint8_t **out_buf, size_t *out_len,
                          info_bundle_stats_t *out_stats) {
    return info_bundle_pack_dir_ex(dir_path, INFO_BUNDLE_IDX_COMPACT, out_buf, out_len, out_stats);
}

bool info_bundle_unpack_dir(const uint8_t *bundle_buf, size_t bundle_len, const char *out_dir) {
    if (out_dir == NULL || out_dir[0] == '\0') {
        return false;
    }
    info_bundle_view_t v;
    if (!info_bundle__parse_view(bundle_buf, bundle_len, true, &v)) {
        return false;
    }
    char clean_out_dir[LSHB_PATH_BUF_CAP];
    if (!ensure_out_dir_allow_symlinks(out_dir, clean_out_dir)) {
        return false;
    }
    info_codec_ws_t *ws = (info_codec_ws_t *)calloc(1U, sizeof(*ws));
    if (ws == NULL) {
        return false;
    }
    uint32_t chunk_idx = 0U;
    size_t data_off = 0U;
    bool ok = true;

    for (uint32_t fid = 0U; ok && fid < v.num_files; fid++) {
        info_bundle_view_file_t f = info_bundle__view_get_file(&v, fid);
        if (f.chunk_count > v.num_chunks - chunk_idx) {
            ok = false;
            break;
        }
        uint8_t *raw = (uint8_t *)malloc((f.raw_len > 0U) ? (size_t)f.raw_len : 1U);
        if (raw == NULL) {
            ok = false;
            break;
        }
        size_t out_off = 0U;
        for (uint32_t c = 0U; ok && c < f.chunk_count; c++) {
            const uint8_t *crec =
                v.chunk_tbl + ((size_t)(chunk_idx + c) * INFO_LSHB_CHUNK_REC_BYTES);
            uint32_t c_raw = info_bundle__rd_u32_le(crec);
            uint32_t meta = info_bundle__rd_u32_le(crec + 4U);
            uint8_t codec = (uint8_t)(meta >> 30U);
            uint32_t c_cmp = meta & ((UINT32_C(1) << 30U) - UINT32_C(1));
            if (c_raw == 0U || c_raw > INFO_LSHB_CHUNK_BYTES ||
                (size_t)c_raw > (size_t)f.raw_len - out_off ||
                (uint64_t)c_cmp > v.data_len - (uint64_t)data_off) {
                ok = false;
                break;
            }
            ok = info_bundle__unpack_one_chunk(ws, codec, v.data_ptr + data_off, (size_t)c_cmp,
                                               c_raw, raw + out_off);
            out_off += (size_t)c_raw;
            data_off += (size_t)c_cmp;
        }
        chunk_idx += f.chunk_count;
        if (ok && out_off != (size_t)f.raw_len) {
            ok = false;
        }
        if (ok) {
            uint64_t got_fnv =
                (f.raw_len > 0U) ? flow_fnv1a64_bytes(raw, (size_t)f.raw_len) : INFO_FNV1A_OFFSET;
            ok = (got_fnv == f.raw_fnv64);
        }
        if (ok) {
            const char *rel = (const char *)(v.path_pool + f.path_off);
            ok = write_file_nofollow(clean_out_dir, rel, raw, (size_t)f.raw_len);
        }
        free(raw);
    }
    if (chunk_idx != v.num_chunks || (uint64_t)data_off != v.data_len) {
        ok = false;
    }
    free(ws);
    return ok;
}
