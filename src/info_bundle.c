/* SPDX-License-Identifier: MIT */
#include "info_bundle_internal.h"

#include "flow_prim.h"
#include "info_sheaf.h"

#include <stdlib.h>
#include <string.h>

void info_bundle__wr_u16_le(uint8_t *p, uint16_t v) {
    p[0] = (uint8_t)(v & 0xFFU);
    p[1] = (uint8_t)(v >> 8U);
}

uint16_t info_bundle__rd_u16_le(const uint8_t *p) {
    return (uint16_t)((uint32_t)p[0] | ((uint32_t)p[1] << 8U));
}

void info_bundle__wr_u32_le(uint8_t *p, uint32_t v) {
    info_bundle__wr_u16_le(p, (uint16_t)(v & 0xFFFFU));
    info_bundle__wr_u16_le(p + 2U, (uint16_t)(v >> 16U));
}

uint32_t info_bundle__rd_u32_le(const uint8_t *p) {
    return (uint32_t)info_bundle__rd_u16_le(p) | ((uint32_t)info_bundle__rd_u16_le(p + 2U) << 16U);
}

bool info_bundle__check_safe_rel_path(const char *rel, size_t len) {
    if (rel == NULL || len == 0U || len >= INFO_LSHB_MAX_PATH_LEN) {
        return false;
    }
    if (rel[0] == '/' || rel[len - 1U] == '/') {
        return false;
    }
    size_t seg_start = 0U;
    for (size_t i = 0U; i <= len; i++) {
        if (i < len) {
            unsigned char ch = (unsigned char)rel[i];
            if (ch < 0x20U || ch == 0x7FU || ch == (unsigned char)'\\') {
                return false;
            }
        }
        if (i == len || rel[i] == '/') {
            size_t slen = i - seg_start;
            if (slen == 0U) {
                return false;
            }
            if (slen == 1U && rel[seg_start] == '.') {
                return false;
            }
            if (slen == 2U && rel[seg_start] == '.' && rel[seg_start + 1U] == '.') {
                return false;
            }
            seg_start = i + 1U;
        }
    }
    return true;
}

bool info_bundle__inf1_pack_chunk(info_codec_ws_t *ws, const uint8_t *src, size_t len,
                                  uint8_t **out_cmp, size_t *out_len) {
    size_t cap = len + 1024U;
    uint8_t *cmp = (uint8_t *)malloc(cap);
    if (cmp == NULL) {
        return false;
    }
    size_t cl = info_compress(ws, src, len, cmp, cap, INFO_CODEC_FLAG_ALG);
    if (cl == 0U || cl > cap) {
        free(cmp);
        return false;
    }
    *out_cmp = cmp;
    *out_len = cl;
    return true;
}

bool info_bundle__inf1_unpack_buf(info_codec_ws_t *ws, const uint8_t *cmp, size_t cmp_len,
                                  size_t expected_len, uint8_t **out_raw, size_t *out_len) {
    if (cmp_len < INFO_INF1_HEADER_BYTES || info_bundle__rd_u32_le(cmp) != INFO_INF1_MAGIC) {
        return false;
    }
    uint32_t orig_sz = info_bundle__rd_u32_le(cmp + 4U);
    if (expected_len != SIZE_MAX && (size_t)orig_sz != expected_len) {
        return false;
    }
    if (orig_sz > INFO_LSHB_MAX_FILE_BYTES) {
        return false;
    }
    uint8_t *raw = (uint8_t *)malloc((orig_sz > 0U) ? (size_t)orig_sz : 1U);
    if (raw == NULL) {
        return false;
    }
    size_t got = info_decompress(ws, cmp, cmp_len, raw, (size_t)orig_sz);
    if (got != (size_t)orig_sz) {
        free(raw);
        return false;
    }
    *out_raw = raw;
    *out_len = (size_t)orig_sz;
    return true;
}

bool info_bundle__unpack_one_chunk(info_codec_ws_t *ws, uint8_t codec, const uint8_t *cdata,
                                   size_t cmp_len, uint32_t exp_raw_len, uint8_t *dst) {
    if (codec == INFO_LSHB_CODEC_RAW) {
        if (cmp_len != (size_t)exp_raw_len) {
            return false;
        }
        memcpy(dst, cdata, cmp_len);
        return true;
    }
    uint8_t *tmp = NULL;
    size_t got = 0U;
    bool ok = false;
    if (codec == INFO_LSHB_CODEC_LSH2) {
        ok = info_sheaf_unpack(cdata, cmp_len, &tmp, &got);
    } else if (codec == INFO_LSHB_CODEC_INF1) {
        ok = info_bundle__inf1_unpack_buf(ws, cdata, cmp_len, (size_t)exp_raw_len, &tmp, &got);
    }
    if (ok && got == (size_t)exp_raw_len) {
        memcpy(dst, tmp, got);
        ok = true;
    } else {
        ok = false;
    }
    free(tmp);
    return ok;
}

info_bundle_view_file_t info_bundle__view_get_file(const info_bundle_view_t *v, uint32_t fid) {
    const uint8_t *r = v->file_tbl + ((size_t)fid * INFO_LSHB_FILE_REC_BYTES);
    info_bundle_view_file_t f;
    f.path_off = info_bundle__rd_u32_le(r);
    f.path_len = info_bundle__rd_u16_le(r + 4U);
    f.flags = info_bundle__rd_u16_le(r + 6U);
    f.raw_len = info_bundle__rd_u32_le(r + 8U);
    f.chunk_count = info_bundle__rd_u32_le(r + 12U);
    f.raw_fnv64 = info_get_u64_le_pub(r + 16U);
    return f;
}

bool info_bundle__parse_view(const uint8_t *buf, size_t len, bool verify_payload_hash,
                             info_bundle_view_t *out) {
    if (buf == NULL || out == NULL || len < INFO_LSHB_HDR_BYTES ||
        len > INFO_LSHB_MAX_BUNDLE_BYTES) {
        return false;
    }
    memset(out, 0, sizeof(*out));
    if (info_bundle__rd_u32_le(buf) != INFO_LSHB_MAGIC ||
        info_bundle__rd_u16_le(buf + 4U) != INFO_LSHB_VERSION) {
        return false;
    }
    uint16_t flags = info_bundle__rd_u16_le(buf + 6U);
    if (flags != INFO_BUNDLE_IDX_COMPACT && flags != INFO_BUNDLE_IDX_FAST) {
        return false;
    }
    out->idx_mode = flags;
    out->num_files = info_bundle__rd_u32_le(buf + 8U);
    out->num_chunks = info_bundle__rd_u32_le(buf + 12U);
    out->path_pool_len = info_bundle__rd_u32_le(buf + 16U);
    out->sym_idx_raw_len = info_bundle__rd_u32_le(buf + 20U);
    out->sym_idx_cmp_len = info_bundle__rd_u32_le(buf + 24U);
    out->num_global_syms = info_bundle__rd_u32_le(buf + 28U);
    out->total_raw_bytes = info_get_u64_le_pub(buf + 32U);
    out->data_len = info_get_u64_le_pub(buf + 40U);
    out->manifest_fnv64 = info_get_u64_le_pub(buf + 48U);
    out->bundle_fnv64 = info_get_u64_le_pub(buf + 56U);

    uint32_t max_chunks = INFO_LSHB_MAX_BUNDLE_BYTES / INFO_LSHB_CHUNK_REC_BYTES;
    if (out->num_files > INFO_LSHB_MAX_FILES || out->num_chunks > max_chunks ||
        out->num_global_syms > INFO_LSHB_MAX_SYMS) {
        return false;
    }
    uint32_t blen = (uint32_t)len;
    uint32_t rem = blen - INFO_LSHB_HDR_BYTES;
    uint32_t pos = INFO_LSHB_HDR_BYTES;
    uint32_t ft_bytes = out->num_files * INFO_LSHB_FILE_REC_BYTES;
    uint32_t ct_bytes = out->num_chunks * INFO_LSHB_CHUNK_REC_BYTES;
    if (ft_bytes > rem) {
        return false;
    }
    out->file_tbl = buf + pos;
    pos += ft_bytes;
    rem -= ft_bytes;
    if (ct_bytes > rem) {
        return false;
    }
    out->chunk_tbl = buf + pos;
    pos += ct_bytes;
    rem -= ct_bytes;
    if (out->path_pool_len > rem) {
        return false;
    }
    out->path_pool = buf + pos;
    pos += out->path_pool_len;
    rem -= out->path_pool_len;
    uint32_t manifest_len = ft_bytes + ct_bytes + out->path_pool_len;
    if (out->sym_idx_cmp_len > rem) {
        return false;
    }
    out->sym_idx_ptr = buf + pos;
    pos += out->sym_idx_cmp_len;
    rem -= out->sym_idx_cmp_len;
    if (out->data_len != (uint64_t)rem) {
        return false;
    }
    out->data_ptr = buf + pos;

    if ((out->sym_idx_raw_len == 0U) != (out->sym_idx_cmp_len == 0U)) {
        return false;
    }
    if (out->sym_idx_cmp_len > 0U) {
        if (out->idx_mode == INFO_BUNDLE_IDX_FAST) {
            if (out->sym_idx_raw_len != out->sym_idx_cmp_len ||
                out->sym_idx_cmp_len < INFO_LSHB_INT_SYM_HDR ||
                info_bundle__rd_u32_le(out->sym_idx_ptr) != out->num_global_syms ||
                info_bundle__rd_u32_le(out->sym_idx_ptr + 4U) != out->num_files) {
                return false;
            }
        } else if (out->sym_idx_cmp_len < INFO_INF1_HEADER_BYTES ||
                   info_bundle__rd_u32_le(out->sym_idx_ptr) != INFO_INF1_MAGIC) {
            return false;
        }
    }
    if (verify_payload_hash) {
        uint64_t got_b =
            flow_fnv1a64_bytes(buf + INFO_LSHB_HDR_BYTES, (size_t)(blen - INFO_LSHB_HDR_BYTES));
        if (got_b != out->bundle_fnv64) {
            return false;
        }
    }
    uint64_t got_m = (manifest_len > 0U) ? flow_fnv1a64_bytes(out->file_tbl, (size_t)manifest_len)
                                         : INFO_FNV1A_OFFSET;
    if (got_m != out->manifest_fnv64) {
        return false;
    }
    for (uint32_t i = 0U; i < out->num_files; i++) {
        info_bundle_view_file_t f = info_bundle__view_get_file(out, i);
        if ((size_t)f.path_off >= (size_t)out->path_pool_len ||
            (size_t)f.path_len + 1U > (size_t)out->path_pool_len - (size_t)f.path_off ||
            out->path_pool[f.path_off + f.path_len] != 0U ||
            !info_bundle__check_safe_rel_path((const char *)(out->path_pool + f.path_off),
                                              (size_t)f.path_len) ||
            f.raw_len > INFO_LSHB_MAX_FILE_BYTES) {
            return false;
        }
    }
    return true;
}

bool info_bundle_inspect(const uint8_t *bundle_buf, size_t bundle_len, bool verify_payload_hash,
                         info_bundle_stats_t *out_stats) {
    if (out_stats == NULL) {
        return false;
    }
    memset(out_stats, 0, sizeof(*out_stats));
    info_bundle_view_t v;
    if (!info_bundle__parse_view(bundle_buf, bundle_len, verify_payload_hash, &v)) {
        return false;
    }
    uint32_t n_lsh2 = 0U;
    uint32_t n_inf1 = 0U;
    uint32_t n_raw = 0U;
    for (uint32_t c = 0U; c < v.num_chunks; c++) {
        const uint8_t *crec = v.chunk_tbl + ((size_t)c * INFO_LSHB_CHUNK_REC_BYTES);
        uint32_t meta = info_bundle__rd_u32_le(crec + 4U);
        uint8_t codec = (uint8_t)(meta >> 30U);
        if (codec == INFO_LSHB_CODEC_LSH2) {
            n_lsh2++;
        } else if (codec == INFO_LSHB_CODEC_INF1) {
            n_inf1++;
        } else {
            n_raw++;
        }
    }
    size_t manifest_len = (size_t)v.num_files * INFO_LSHB_FILE_REC_BYTES +
                          (size_t)v.num_chunks * INFO_LSHB_CHUNK_REC_BYTES +
                          (size_t)v.path_pool_len;
    out_stats->num_files = v.num_files;
    out_stats->num_chunks = v.num_chunks;
    out_stats->num_lsh2_chunks = n_lsh2;
    out_stats->num_inf1_chunks = n_inf1;
    out_stats->num_raw_chunks = n_raw;
    out_stats->num_global_syms = v.num_global_syms;
    out_stats->raw_bytes = (size_t)v.total_raw_bytes;
    out_stats->payload_bytes = (size_t)v.data_len;
    out_stats->sym_idx_raw_bytes = v.sym_idx_raw_len;
    out_stats->sym_idx_cmp_bytes = v.sym_idx_cmp_len;
    out_stats->manifest_bytes = INFO_LSHB_HDR_BYTES + manifest_len;
    out_stats->bundle_bytes = bundle_len;
    out_stats->bundle_fnv64 = v.bundle_fnv64;
    return true;
}

static int cmp_slice_cstr(const uint8_t *a, size_t alen, const char *b, size_t blen) {
    size_t min_len = (alen < blen) ? alen : blen;
    int c = (min_len > 0U) ? memcmp(a, b, min_len) : 0;
    if (c != 0) {
        return c;
    }
    if (alen < blen) {
        return -1;
    }
    return (alen > blen) ? 1 : 0;
}

static bool copy_postings_to_query(const info_bundle_view_t *v, const uint8_t *post_ptr,
                                   uint16_t post_cnt, bool is_delta, info_bundle_query_t *out_res) {
    out_res->found = true;
    out_res->total_match_count = (uint32_t)post_cnt;
    uint32_t prev_fid = 0U;
    for (uint16_t k = 0U; k < post_cnt; k++) {
        uint16_t val = info_bundle__rd_u16_le(post_ptr + ((size_t)k * 2U));
        uint32_t fid = 0U;
        if (is_delta) {
            if (k > 0U && val == 0U) {
                return false;
            }
            fid = (k == 0U) ? (uint32_t)val : (prev_fid + (uint32_t)val);
        } else {
            fid = (uint32_t)val;
            if (k > 0U && fid <= prev_fid) {
                return false;
            }
        }
        prev_fid = fid;
        if (fid >= v->num_files) {
            return false;
        }
        if (out_res->match_count < INFO_LSHB_MAX_QUERY_HITS) {
            info_bundle_view_file_t f = info_bundle__view_get_file(v, fid);
            const char *rel = (const char *)(v->path_pool + f.path_off);
            memcpy(out_res->paths[out_res->match_count], rel, (size_t)f.path_len + 1U);
            out_res->match_count++;
        }
    }
    return true;
}

static bool query_sym_fast(const info_bundle_view_t *v, const char *sym,
                           info_bundle_query_t *out_res) {
    const uint8_t *base = v->sym_idx_ptr;
    size_t idx_len = (size_t)v->sym_idx_cmp_len;
    if (idx_len < INFO_LSHB_INT_SYM_HDR) {
        return false;
    }
    uint32_t n_syms = info_bundle__rd_u32_le(base);
    uint32_t n_files = info_bundle__rd_u32_le(base + 4U);
    if (n_syms != v->num_global_syms || n_files != v->num_files) {
        return false;
    }
    size_t tbl_bytes = (size_t)n_syms * 4U;
    if (tbl_bytes > idx_len - INFO_LSHB_INT_SYM_HDR) {
        return false;
    }
    size_t entries_start = INFO_LSHB_INT_SYM_HDR + tbl_bytes;
    size_t qlen = strlen(sym);

    uint32_t lo = 0U;
    uint32_t hi = n_syms;
    while (lo < hi) {
        uint32_t mid = lo + ((hi - lo) >> 1U);
        size_t eoff =
            (size_t)info_bundle__rd_u32_le(base + INFO_LSHB_INT_SYM_HDR + ((size_t)mid * 4U));
        if (eoff < entries_start || eoff >= idx_len || idx_len - eoff < 3U) {
            return false;
        }
        uint8_t slen = base[eoff];
        uint16_t post_cnt = info_bundle__rd_u16_le(base + eoff + 1U);
        size_t rem = idx_len - eoff - 3U;
        if (slen == 0U || slen > INFO_LSHB_INT_MAX_IDENT || post_cnt == 0U || post_cnt > n_files ||
            (size_t)slen > rem) {
            return false;
        }
        const uint8_t *sp = base + eoff + 3U;
        size_t post_bytes = (size_t)post_cnt * 2U;
        if (post_bytes > rem - (size_t)slen) {
            return false;
        }
        int cmp = cmp_slice_cstr(sp, (size_t)slen, sym, qlen);
        if (cmp == 0) {
            return copy_postings_to_query(v, sp + (size_t)slen, post_cnt, false, out_res);
        }
        if (cmp < 0) {
            lo = mid + 1U;
        } else {
            hi = mid;
        }
    }
    return true;
}

static bool query_sym_compact(const info_bundle_view_t *v, const char *sym,
                              info_bundle_query_t *out_res) {
    info_codec_ws_t *ws = (info_codec_ws_t *)calloc(1U, sizeof(*ws));
    if (ws == NULL) {
        return false;
    }
    uint8_t *idx_raw = NULL;
    size_t idx_len = 0U;
    bool ok = info_bundle__inf1_unpack_buf(ws, v->sym_idx_ptr, (size_t)v->sym_idx_cmp_len,
                                           (size_t)v->sym_idx_raw_len, &idx_raw, &idx_len);
    free(ws);
    if (!ok || idx_len < INFO_LSHB_INT_SYM_HDR) {
        free(idx_raw);
        return false;
    }
    uint32_t n_syms = info_bundle__rd_u32_le(idx_raw);
    uint32_t n_files = info_bundle__rd_u32_le(idx_raw + 4U);
    if (n_syms != v->num_global_syms || n_files != v->num_files) {
        free(idx_raw);
        return false;
    }

    size_t pos = INFO_LSHB_INT_SYM_HDR;
    char cur[INFO_LSHB_INT_MAX_IDENT + 1U];
    uint8_t cur_len = 0U;
    cur[0] = '\0';

    for (uint32_t i = 0U; i < n_syms; i++) {
        if (idx_len - pos < 4U) {
            ok = false;
            break;
        }
        uint8_t pref = idx_raw[pos];
        uint8_t sfx = idx_raw[pos + 1U];
        uint16_t post_cnt = info_bundle__rd_u16_le(idx_raw + pos + 2U);
        pos += 4U;
        if (pref > cur_len || sfx == 0U || (size_t)pref + (size_t)sfx > INFO_LSHB_INT_MAX_IDENT ||
            post_cnt == 0U || post_cnt > n_files || (size_t)sfx > idx_len - pos) {
            ok = false;
            break;
        }
        memcpy(cur + pref, idx_raw + pos, (size_t)sfx);
        cur_len = (uint8_t)(pref + sfx);
        cur[cur_len] = '\0';
        pos += (size_t)sfx;
        size_t post_bytes = (size_t)post_cnt * 2U;
        if (post_bytes > idx_len - pos) {
            ok = false;
            break;
        }
        int cmp = strcmp(cur, sym);
        if (cmp == 0) {
            ok = copy_postings_to_query(v, idx_raw + pos, post_cnt, true, out_res);
            break;
        }
        if (cmp > 0) {
            break;
        }
        pos += post_bytes;
    }

    free(idx_raw);
    return ok;
}

bool info_bundle_query_sym(const uint8_t *bundle_buf, size_t bundle_len, const char *sym,
                           info_bundle_query_t *out_res) {
    if (out_res == NULL) {
        return false;
    }
    memset(out_res, 0, sizeof(*out_res));
    if (sym == NULL || sym[0] == '\0') {
        return false;
    }

    info_bundle_view_t v;
    if (!info_bundle__parse_view(bundle_buf, bundle_len, false, &v)) {
        return false;
    }
    out_res->total_global_syms = v.num_global_syms;
    out_res->sym_idx_cmp_bytes = v.sym_idx_cmp_len;
    out_res->file_chunks_decompressed = 0U;
    out_res->elapsed_us = 0U;
    if (v.sym_idx_cmp_len == 0U || v.num_global_syms == 0U) {
        return true;
    }

    return (v.idx_mode == INFO_BUNDLE_IDX_FAST) ? query_sym_fast(&v, sym, out_res)
                                                : query_sym_compact(&v, sym, out_res);
}

/* --- Bundle Structural Diff --- */

typedef struct {
    uint32_t first_chunk;
    size_t data_off;
} file_span_t;

static bool build_file_spans(const info_bundle_view_t *v, file_span_t **out_spans) {
    if (v->num_files == 0U) {
        *out_spans = NULL;
        return true;
    }
    file_span_t *sp = (file_span_t *)calloc((size_t)v->num_files, sizeof(*sp));
    if (sp == NULL) {
        return false;
    }
    uint32_t ci = 0U;
    size_t off = 0U;
    for (uint32_t i = 0U; i < v->num_files; i++) {
        info_bundle_view_file_t f = info_bundle__view_get_file(v, i);
        if (f.chunk_count > v->num_chunks - ci) {
            free(sp);
            return false;
        }
        sp[i].first_chunk = ci;
        sp[i].data_off = off;
        for (uint32_t c = 0U; c < f.chunk_count; c++) {
            const uint8_t *crec = v->chunk_tbl + ((size_t)(ci + c) * INFO_LSHB_CHUNK_REC_BYTES);
            uint32_t meta = info_bundle__rd_u32_le(crec + 4U);
            uint32_t c_cmp = meta & ((UINT32_C(1) << 30U) - UINT32_C(1));
            if ((uint64_t)c_cmp > v->data_len - (uint64_t)off) {
                free(sp);
                return false;
            }
            off += (size_t)c_cmp;
        }
        ci += f.chunk_count;
    }
    *out_spans = sp;
    return true;
}

static size_t chunk_off_at(const info_bundle_view_t *v, const file_span_t *sp, uint32_t c_idx) {
    size_t off = sp->data_off;
    for (uint32_t k = 0U; k < c_idx; k++) {
        const uint8_t *crec =
            v->chunk_tbl + ((size_t)(sp->first_chunk + k) * INFO_LSHB_CHUNK_REC_BYTES);
        uint32_t meta = info_bundle__rd_u32_le(crec + 4U);
        off += (size_t)(meta & ((UINT32_C(1) << 30U) - UINT32_C(1)));
    }
    return off;
}

static bool chunk_as_lsh2(info_codec_ws_t *ws, uint8_t codec, const uint8_t *cdata, size_t c_cmp,
                          uint32_t c_raw, const char *rel_path, uint8_t **out_pkg,
                          size_t *out_len) {
    if (codec == INFO_LSHB_CODEC_LSH2) {
        uint8_t *dup = (uint8_t *)malloc(c_cmp);
        if (dup == NULL) {
            return false;
        }
        memcpy(dup, cdata, c_cmp);
        *out_pkg = dup;
        *out_len = c_cmp;
        return true;
    }
    uint8_t *raw = (uint8_t *)malloc((c_raw > 0U) ? (size_t)c_raw : 1U);
    if (raw == NULL) {
        return false;
    }
    if (!info_bundle__unpack_one_chunk(ws, codec, cdata, c_cmp, c_raw, raw)) {
        free(raw);
        return false;
    }
    if (codec == INFO_LSHB_CODEC_INF1) {
        size_t plen = INFO_LSH2_HDR_BYTES + c_cmp;
        uint8_t *pkg = (uint8_t *)malloc(plen);
        if (pkg == NULL) {
            free(raw);
            return false;
        }
        memset(pkg, 0, INFO_LSH2_HDR_BYTES);
        info_bundle__wr_u32_le(pkg, INFO_LSH2_MAGIC);
        pkg[4] = INFO_SHEAF_MODE_INF1_L0;
        info_bundle__wr_u32_le(pkg + 8U, c_raw);
        info_put_u64_le_pub(pkg + 12U, flow_fnv1a64_bytes(raw, (size_t)c_raw));
        memcpy(pkg + INFO_LSH2_HDR_BYTES, cdata, c_cmp);
        free(raw);
        *out_pkg = pkg;
        *out_len = plen;
        return true;
    }
    info_sheaf_stats_t st;
    bool ok =
        info_sheaf_pack(raw, (size_t)c_raw, INFO_SHEAF_LANG_AUTO, rel_path, out_pkg, out_len, &st);
    free(raw);
    return ok;
}

static bool diff_modified_file(info_codec_ws_t *ws, const info_bundle_view_t *va,
                               const file_span_t *spa, const info_bundle_view_file_t *fa,
                               const info_bundle_view_t *vb, const file_span_t *spb,
                               const info_bundle_view_file_t *fb, const char *rel_path,
                               info_bundle_mod_t *out_mod) {
    memset(out_mod, 0, sizeof(*out_mod));
    size_t rlen = strlen(rel_path);
    memcpy(out_mod->path, rel_path,
           (rlen < INFO_LSHB_MAX_PATH_LEN) ? rlen + 1U : INFO_LSHB_MAX_PATH_LEN - 1U);
    out_mod->raw_delta_bytes = (int64_t)fb->raw_len - (int64_t)fa->raw_len;
    uint32_t max_c = (fa->chunk_count > fb->chunk_count) ? fa->chunk_count : fb->chunk_count;
    out_mod->chunks_total = max_c;
    bool all_alpha = (fa->chunk_count == fb->chunk_count);

    for (uint32_t c = 0U; c < max_c; c++) {
        if (c >= fa->chunk_count || c >= fb->chunk_count) {
            out_mod->chunks_changed++;
            out_mod->skel_line_changes++;
            all_alpha = false;
            continue;
        }
        const uint8_t *ra =
            va->chunk_tbl + ((size_t)(spa->first_chunk + c) * INFO_LSHB_CHUNK_REC_BYTES);
        const uint8_t *rb =
            vb->chunk_tbl + ((size_t)(spb->first_chunk + c) * INFO_LSHB_CHUNK_REC_BYTES);
        uint32_t raw_a = info_bundle__rd_u32_le(ra);
        uint32_t meta_a = info_bundle__rd_u32_le(ra + 4U);
        uint8_t cod_a = (uint8_t)(meta_a >> 30U);
        uint32_t cmp_a = meta_a & ((UINT32_C(1) << 30U) - UINT32_C(1));
        uint32_t raw_b = info_bundle__rd_u32_le(rb);
        uint32_t meta_b = info_bundle__rd_u32_le(rb + 4U);
        uint8_t cod_b = (uint8_t)(meta_b >> 30U);
        uint32_t cmp_b = meta_b & ((UINT32_C(1) << 30U) - UINT32_C(1));
        size_t off_a = chunk_off_at(va, spa, c);
        size_t off_b = chunk_off_at(vb, spb, c);
        if (raw_a == raw_b && cod_a == cod_b && cmp_a == cmp_b &&
            memcmp(va->data_ptr + off_a, vb->data_ptr + off_b, (size_t)cmp_a) == 0) {
            continue;
        }
        uint8_t *pa = NULL;
        uint8_t *pb = NULL;
        size_t la = 0U;
        size_t lb = 0U;
        bool ok = chunk_as_lsh2(ws, cod_a, va->data_ptr + off_a, (size_t)cmp_a, raw_a, rel_path,
                                &pa, &la) &&
                  chunk_as_lsh2(ws, cod_b, vb->data_ptr + off_b, (size_t)cmp_b, raw_b, rel_path,
                                &pb, &lb);
        info_lsh_diff_t cd;
        if (ok) {
            ok = info_lsh_diff(pa, la, pb, lb, &cd);
        }
        free(pa);
        free(pb);
        if (!ok) {
            return false;
        }
        if (cd.identical) {
            continue;
        }
        out_mod->chunks_changed++;
        out_mod->skel_line_changes += cd.skel_line_changes;
        out_mod->syms_only_a += cd.syms_only_a;
        out_mod->syms_only_b += cd.syms_only_b;
        if (!cd.alpha_equivalent) {
            all_alpha = false;
        }
    }
    out_mod->alpha_equivalent = all_alpha;
    out_mod->structural_change = !all_alpha;
    return true;
}

bool info_bundle_diff(const uint8_t *buf_a, size_t len_a, const uint8_t *buf_b, size_t len_b,
                      info_bundle_diff_t *out_diff) {
    if (out_diff == NULL) {
        return false;
    }
    memset(out_diff, 0, sizeof(*out_diff));
    info_bundle_view_t va;
    info_bundle_view_t vb;
    if (!info_bundle__parse_view(buf_a, len_a, false, &va) ||
        !info_bundle__parse_view(buf_b, len_b, false, &vb)) {
        return false;
    }
    out_diff->files_a = va.num_files;
    out_diff->files_b = vb.num_files;
    if (len_a == len_b && va.bundle_fnv64 == vb.bundle_fnv64 &&
        va.manifest_fnv64 == vb.manifest_fnv64) {
        out_diff->identical = true;
        out_diff->unchanged_count = va.num_files;
        return true;
    }

    file_span_t *spa = NULL;
    file_span_t *spb = NULL;
    info_codec_ws_t *ws = (info_codec_ws_t *)calloc(1U, sizeof(*ws));
    if (ws == NULL || !build_file_spans(&va, &spa) || !build_file_spans(&vb, &spb)) {
        free(spa);
        free(spb);
        free(ws);
        return false;
    }

    uint32_t ia = 0U;
    uint32_t ib = 0U;
    bool ok = true;
    while (ok && (ia < va.num_files || ib < vb.num_files)) {
        int cmp = 0;
        if (ia >= va.num_files) {
            cmp = 1;
        } else if (ib >= vb.num_files) {
            cmp = -1;
        } else {
            info_bundle_view_file_t fa = info_bundle__view_get_file(&va, ia);
            info_bundle_view_file_t fb = info_bundle__view_get_file(&vb, ib);
            cmp = strcmp((const char *)(va.path_pool + fa.path_off),
                         (const char *)(vb.path_pool + fb.path_off));
        }
        if (cmp < 0) {
            info_bundle_view_file_t fa = info_bundle__view_get_file(&va, ia);
            if (out_diff->removed_stored < INFO_LSHB_MAX_DIFF_FILES) {
                memcpy(out_diff->removed_paths[out_diff->removed_stored++],
                       va.path_pool + fa.path_off, (size_t)fa.path_len + 1U);
            }
            out_diff->removed_count++;
            ia++;
        } else if (cmp > 0) {
            info_bundle_view_file_t fb = info_bundle__view_get_file(&vb, ib);
            if (out_diff->added_stored < INFO_LSHB_MAX_DIFF_FILES) {
                memcpy(out_diff->added_paths[out_diff->added_stored++], vb.path_pool + fb.path_off,
                       (size_t)fb.path_len + 1U);
            }
            out_diff->added_count++;
            ib++;
        } else {
            info_bundle_view_file_t fa = info_bundle__view_get_file(&va, ia);
            info_bundle_view_file_t fb = info_bundle__view_get_file(&vb, ib);
            if (fa.raw_len == fb.raw_len && fa.raw_fnv64 == fb.raw_fnv64) {
                out_diff->unchanged_count++;
            } else {
                const char *rel = (const char *)(va.path_pool + fa.path_off);
                info_bundle_mod_t mrec;
                ok = diff_modified_file(ws, &va, &spa[ia], &fa, &vb, &spb[ib], &fb, rel, &mrec);
                if (ok) {
                    out_diff->modified_count++;
                    if (mrec.alpha_equivalent) {
                        out_diff->alpha_equiv_count++;
                    } else {
                        out_diff->structural_count++;
                    }
                    if (out_diff->modified_stored < INFO_LSHB_MAX_DIFF_FILES) {
                        out_diff->modified[out_diff->modified_stored++] = mrec;
                    }
                }
            }
            ia++;
            ib++;
        }
    }

    out_diff->identical = (out_diff->added_count == 0U && out_diff->removed_count == 0U &&
                           out_diff->modified_count == 0U);
    free(spa);
    free(spb);
    free(ws);
    return ok;
}
