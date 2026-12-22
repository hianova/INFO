/* SPDX-License-Identifier: MIT */
#include "info_entity_internal.h"

#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#define ENT_PATH_FULL_CAP 4096U
#define ENT_GIT_MAX_BYTES (2U * 1024U * 1024U)
#define ENT_MAX_GIT_SEEDS 6U

typedef struct {
    char (*paths)[INFO_ENTITY_PATH_CAP];
    uint32_t count;
    uint32_t cap;
} path_vec_t;

static int cmp_path_slot(const void *a, const void *b) {
    return strcmp((const char *)a, (const char *)b);
}

static bool pvec_push(path_vec_t *pv, const char *rel) {
    if (pv->count >= INFO_ENTITY_MAX_FILES) {
        return true;
    }
    char (*np)[INFO_ENTITY_PATH_CAP] = (char (*)[INFO_ENTITY_PATH_CAP])info_entity__grow_array(
        pv->paths, &pv->cap, pv->count + 1U, INFO_ENTITY_PATH_CAP, INFO_ENTITY_MAX_FILES);
    if (np == NULL) {
        return false;
    }
    pv->paths = np;
    info_entity__copy_cstr(pv->paths[pv->count++], INFO_ENTITY_PATH_CAP, rel);
    return true;
}

static bool walk_dir_collect(const char *root, const char *prefix, path_vec_t *pv) {
    char full_dir[ENT_PATH_FULL_CAP];
    int dn = (prefix[0] == '\0') ? snprintf(full_dir, sizeof(full_dir), "%s", root)
                                 : snprintf(full_dir, sizeof(full_dir), "%s/%s", root, prefix);
    if (dn <= 0 || (size_t)dn >= sizeof(full_dir)) {
        return false;
    }
    DIR *dp = opendir(full_dir);
    if (dp == NULL) {
        return false;
    }
    bool ok = true;
    struct dirent *ent = NULL;
    while (ok && (ent = readdir(dp)) != NULL) {
        const char *name = ent->d_name;
        if (info_entity__should_skip_dir(name)) {
            continue;
        }
        char rel[INFO_ENTITY_PATH_CAP];
        int rn = (prefix[0] == '\0') ? snprintf(rel, sizeof(rel), "%s", name)
                                     : snprintf(rel, sizeof(rel), "%s/%s", prefix, name);
        if (rn <= 0 || (size_t)rn >= sizeof(rel)) {
            continue;
        }
        char full[ENT_PATH_FULL_CAP];
        int fn = snprintf(full, sizeof(full), "%s/%s", root, rel);
        if (fn <= 0 || (size_t)fn >= sizeof(full)) {
            continue;
        }
        struct stat st;
        if (lstat(full, &st) != 0) {
            continue;
        }
        if (S_ISDIR(st.st_mode)) {
            ok = walk_dir_collect(root, rel, pv);
        } else if (S_ISREG(st.st_mode) && st.st_size > 0 &&
                   (uint64_t)st.st_size <= (uint64_t)INFO_ENTITY_MAX_FILE_BYTES) {
            if (info_entity__check_safe_rel(rel, (size_t)rn)) {
                ok = pvec_push(pv, rel);
            }
        }
    }
    closedir(dp);
    return ok;
}

static bool read_regular_nofollow(const char *full_path, uint8_t **out_buf, size_t *out_len) {
    int fd = open(full_path, O_RDONLY | O_NOFOLLOW);
    if (fd < 0) {
        return false;
    }
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_size <= 0 ||
        (uint64_t)st.st_size > (uint64_t)INFO_ENTITY_MAX_FILE_BYTES) {
        close(fd);
        return false;
    }
    size_t len = (size_t)st.st_size;
    uint8_t *buf = (uint8_t *)malloc(len);
    if (buf == NULL) {
        close(fd);
        return false;
    }
    size_t got = 0U;
    while (got < len) {
        ssize_t n = read(fd, buf + got, len - got);
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            free(buf);
            close(fd);
            return false;
        }
        if (n == 0) {
            break;
        }
        got += (size_t)n;
    }
    close(fd);
    if (got != len) {
        free(buf);
        return false;
    }
    *out_buf = buf;
    *out_len = len;
    return true;
}

bool info_entity_index_dir(const char *dir_path, info_entity_index_t *out_idx) {
    if (dir_path == NULL || out_idx == NULL) {
        return false;
    }
    memset(out_idx, 0, sizeof(*out_idx));
    path_vec_t pv;
    memset(&pv, 0, sizeof(pv));
    if (!walk_dir_collect(dir_path, "", &pv)) {
        free(pv.paths);
        return false;
    }
    if (pv.count > 1U) {
        qsort(pv.paths, pv.count, INFO_ENTITY_PATH_CAP, cmp_path_slot);
    }
    bool ok = true;
    for (uint32_t i = 0U; i < pv.count && ok; i++) {
        char full[ENT_PATH_FULL_CAP];
        int fn = snprintf(full, sizeof(full), "%s/%s", dir_path, pv.paths[i]);
        if (fn <= 0 || (size_t)fn >= sizeof(full)) {
            continue;
        }
        uint8_t *buf = NULL;
        size_t len = 0U;
        if (!read_regular_nofollow(full, &buf, &len)) {
            continue;
        }
        if (info_entity__is_text_blob(buf, len)) {
            ok = info_entity_extract_buf(pv.paths[i], buf, len, INFO_TOPO_AUTO, out_idx);
        }
        free(buf);
    }
    free(pv.paths);
    if (!ok) {
        info_entity_index_free(out_idx);
    }
    return ok;
}

bool info_entity_diff_dirs(const char *dir_a, const char *dir_b, info_entity_diff_t *out) {
    if (dir_a == NULL || dir_b == NULL || out == NULL) {
        return false;
    }
    info_entity_index_t ia;
    info_entity_index_t ib;
    memset(&ia, 0, sizeof(ia));
    memset(&ib, 0, sizeof(ib));
    bool ok = info_entity_index_dir(dir_a, &ia) && info_entity_index_dir(dir_b, &ib) &&
              info_entity_diff_indices(&ia, &ib, out);
    info_entity_index_free(&ia);
    info_entity_index_free(&ib);
    return ok;
}

static bool validate_git_rev(const char *rev) {
    if (rev == NULL || rev[0] == '\0' || rev[0] == '-') {
        return false;
    }
    size_t n = strlen(rev);
    if (n > 128U) {
        return false;
    }
    for (size_t i = 0U; i < n; i++) {
        unsigned char c = (unsigned char)rev[i];
        bool ok = info_entity__is_alpha_u8(c) || info_entity__is_digit_u8(c) ||
                  c == (unsigned char)'.' || c == (unsigned char)'_' || c == (unsigned char)'/' ||
                  c == (unsigned char)'~' || c == (unsigned char)'^' || c == (unsigned char)'-';
        if (!ok) {
            return false;
        }
        if (c == (unsigned char)'.' && i + 1U < n && rev[i + 1U] == '.') {
            return false;
        }
    }
    return true;
}

static bool run_git_capture(char *const argv[], size_t max_bytes, uint8_t **out_buf,
                            size_t *out_len) {
    *out_buf = NULL;
    *out_len = 0U;
    int pfd[2];
    if (pipe(pfd) != 0) {
        return false;
    }
    pid_t pid = fork();
    if (pid < 0) {
        close(pfd[0]);
        close(pfd[1]);
        return false;
    }
    if (pid == 0) {
        close(pfd[0]);
        if (dup2(pfd[1], STDOUT_FILENO) < 0) {
            _exit(127);
        }
        close(pfd[1]);
        int devnull = open("/dev/null", O_WRONLY);
        if (devnull >= 0) {
            (void)dup2(devnull, STDERR_FILENO);
            close(devnull);
        }
        execvp("git", argv);
        _exit(127);
    }
    close(pfd[1]);
    size_t cap = 4096U;
    size_t len = 0U;
    uint8_t *buf = (uint8_t *)malloc(cap);
    bool truncated = false;
    uint8_t drain[1024];
    for (;;) {
        if (buf == NULL || truncated) {
            ssize_t d = read(pfd[0], drain, sizeof(drain));
            if (d < 0 && errno == EINTR) {
                continue;
            }
            if (d <= 0) {
                break;
            }
            continue;
        }
        if (len + 1U >= cap) {
            if (cap >= max_bytes) {
                truncated = true;
                continue;
            }
            size_t ncap = (cap > max_bytes / 2U) ? max_bytes : (cap * 2U);
            uint8_t *nb = (uint8_t *)realloc(buf, ncap);
            if (nb == NULL) {
                free(buf);
                buf = NULL;
                continue;
            }
            buf = nb;
            cap = ncap;
        }
        size_t avail = cap - len - 1U;
        ssize_t n = read(pfd[0], buf + len, avail);
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            break;
        }
        if (n == 0) {
            break;
        }
        len += (size_t)n;
    }
    close(pfd[0]);
    int status = 0;
    while (waitpid(pid, &status, 0) < 0) {
        if (errno != EINTR) {
            free(buf);
            return false;
        }
    }
    if (buf == NULL || truncated || !WIFEXITED(status) || WEXITSTATUS(status) != 0) {
        free(buf);
        return false;
    }
    buf[len] = (uint8_t)'\0';
    *out_buf = buf;
    *out_len = len;
    return true;
}

static bool path_has_skipped_component(const char *rel) {
    const char *p = rel;
    while (*p != '\0') {
        const char *slash = strchr(p, '/');
        size_t slen = (slash != NULL) ? (size_t)(slash - p) : strlen(p);
        char seg[INFO_ENTITY_PATH_CAP];
        info_entity__copy_slice(seg, sizeof(seg), p, slen);
        if (info_entity__should_skip_dir(seg)) {
            return true;
        }
        if (slash == NULL) {
            break;
        }
        p = slash + 1;
    }
    return false;
}

bool info_entity_diff_git(const char *repo_dir, const char *rev_a, const char *rev_b,
                          info_entity_diff_t *out) {
    if (repo_dir == NULL || repo_dir[0] == '\0' || repo_dir[0] == '-' || !validate_git_rev(rev_a) ||
        !validate_git_rev(rev_b) || out == NULL) {
        return false;
    }
    memset(out, 0, sizeof(*out));
    char *argv_diff[] = {"git", "-C",          (char *)repo_dir, "diff", "--name-only",
                         "-z",  (char *)rev_a, (char *)rev_b,    NULL};
    uint8_t *names_buf = NULL;
    size_t names_len = 0U;
    if (!run_git_capture(argv_diff, ENT_GIT_MAX_BYTES, &names_buf, &names_len)) {
        return false;
    }

    info_entity_index_t ia;
    info_entity_index_t ib;
    memset(&ia, 0, sizeof(ia));
    memset(&ib, 0, sizeof(ib));
    bool ok = true;

    size_t pos = 0U;
    while (pos < names_len && ok) {
        const char *rel = (const char *)(names_buf + pos);
        size_t rlen = strlen(rel);
        pos += rlen + 1U;
        if (rlen == 0U || !info_entity__check_safe_rel(rel, rlen) ||
            path_has_skipped_component(rel)) {
            continue;
        }
        char spec_a[INFO_ENTITY_PATH_CAP + 132U];
        char spec_b[INFO_ENTITY_PATH_CAP + 132U];
        int na = snprintf(spec_a, sizeof(spec_a), "%s:%s", rev_a, rel);
        int nb = snprintf(spec_b, sizeof(spec_b), "%s:%s", rev_b, rel);
        if (na <= 0 || (size_t)na >= sizeof(spec_a) || nb <= 0 || (size_t)nb >= sizeof(spec_b)) {
            continue;
        }
        uint8_t *ba = NULL;
        size_t la = 0U;
        char *argv_sa[] = {"git", "-C", (char *)repo_dir, "show", spec_a, NULL};
        if (run_git_capture(argv_sa, INFO_ENTITY_MAX_FILE_BYTES, &ba, &la) &&
            info_entity__is_text_blob(ba, la)) {
            ok = info_entity_extract_buf(rel, ba, la, INFO_TOPO_AUTO, &ia);
        }
        free(ba);
        if (!ok) {
            break;
        }
        uint8_t *bb = NULL;
        size_t lb = 0U;
        char *argv_sb[] = {"git", "-C", (char *)repo_dir, "show", spec_b, NULL};
        if (run_git_capture(argv_sb, INFO_ENTITY_MAX_FILE_BYTES, &bb, &lb) &&
            info_entity__is_text_blob(bb, lb)) {
            ok = info_entity_extract_buf(rel, bb, lb, INFO_TOPO_AUTO, &ib);
        }
        free(bb);
    }

    free(names_buf);
    if (ok) {
        ok = info_entity_diff_indices(&ia, &ib, out);
    }
    info_entity_index_free(&ia);
    info_entity_index_free(&ib);
    return ok;
}

typedef struct {
    uint32_t eid;
    uint32_t score;
} git_seed_pick_t;

static int cmp_git_seed_desc(const void *pa, const void *pb) {
    const git_seed_pick_t *a = (const git_seed_pick_t *)pa;
    const git_seed_pick_t *b = (const git_seed_pick_t *)pb;
    if (a->score != b->score) {
        return (a->score > b->score) ? -1 : 1;
    }
    return (a->eid < b->eid) ? -1 : ((a->eid > b->eid) ? 1 : 0);
}

static void run_git_bridge(const char *repo_dir, const info_entity_index_t *idx,
                           const info_ent_qterm_t *qterms, uint32_t qn,
                           info_ent_bridge_term_t *bridges, uint32_t *bridge_n,
                           uint32_t max_bridges, info_ent_git_file_boost_t *gfiles,
                           uint32_t *gfile_n, uint32_t *out_commits_scanned,
                           uint32_t *out_max_git_ov) {
    if (repo_dir == NULL || repo_dir[0] == '\0' || repo_dir[0] == '-') {
        return;
    }
    char *argv[] = {"git", "-C",          (char *)repo_dir,          "log", "-n",
                    "64",  "--name-only", "--format=%x1e%s%n%b%x1f", NULL};
    uint8_t *log_buf = NULL;
    size_t log_len = 0U;
    if (!run_git_capture(argv, ENT_GIT_MAX_BYTES, &log_buf, &log_len)) {
        return;
    }
    typedef struct {
        size_t msg_off;
        size_t msg_len;
        size_t files_off;
        size_t files_len;
        uint32_t score;
    } commit_rec_t;
    commit_rec_t commits[64];
    uint32_t cn = 0U;
    size_t pos = 0U;
    while (pos < log_len && cn < 64U) {
        while (pos < log_len && log_buf[pos] != 0x1EU) {
            pos++;
        }
        if (pos >= log_len) {
            break;
        }
        pos++;
        size_t msg_off = pos;
        while (pos < log_len && log_buf[pos] != 0x1FU) {
            pos++;
        }
        size_t msg_len = pos - msg_off;
        if (pos < log_len) {
            pos++;
        }
        size_t files_off = pos;
        while (pos < log_len && log_buf[pos] != 0x1EU) {
            pos++;
        }
        size_t files_len = pos - files_off;
        commits[cn].msg_off = msg_off;
        commits[cn].msg_len = msg_len;
        commits[cn].files_off = files_off;
        commits[cn].files_len = files_len;
        commits[cn].score =
            info_entity__count_query_overlap(qterms, qn, log_buf + msg_off, msg_len);
        cn++;
    }
    *out_commits_scanned = cn;

    git_seed_pick_t picks[64];
    uint32_t pn = 0U;
    uint32_t max_git_ov = 0U;
    for (uint32_t i = 0U; i < cn; i++) {
        if (commits[i].score > 0U) {
            if (commits[i].score > max_git_ov) {
                max_git_ov = commits[i].score;
            }
            picks[pn].eid = i;
            picks[pn].score = commits[i].score;
            pn++;
        }
    }
    if (out_max_git_ov != NULL) {
        *out_max_git_ov = max_git_ov;
    }
    if (pn > 1U) {
        qsort(picks, pn, sizeof(*picks), cmp_git_seed_desc);
    }
    uint32_t take = (pn < ENT_MAX_GIT_SEEDS) ? pn : ENT_MAX_GIT_SEEDS;
    for (uint32_t i = 0U; i < take; i++) {
        const commit_rec_t *cr = &commits[picks[i].eid];
        info_entity__harvest_bridge_idents(idx, log_buf + cr->msg_off, cr->msg_len, 2U,
                                           cr->score * 2U, bridges, bridge_n, max_bridges);
        size_t fp = cr->files_off;
        size_t fe = cr->files_off + cr->files_len;
        while (fp < fe && *gfile_n < INFO_ENT_MAX_GIT_FILES) {
            while (fp < fe && (log_buf[fp] == (uint8_t)'\n' || log_buf[fp] == (uint8_t)'\r')) {
                fp++;
            }
            size_t ls = fp;
            while (fp < fe && log_buf[fp] != (uint8_t)'\n' && log_buf[fp] != (uint8_t)'\r') {
                fp++;
            }
            size_t fl = fp - ls;
            if (fl == 0U || fl >= INFO_ENTITY_PATH_CAP) {
                continue;
            }
            char rel[INFO_ENTITY_PATH_CAP];
            info_entity__copy_slice(rel, sizeof(rel), (const char *)(log_buf + ls), fl);
            bool in_idx = false;
            for (uint32_t f = 0U; f < idx->file_count; f++) {
                if (strcmp(idx->files[f].path, rel) == 0) {
                    in_idx = true;
                    break;
                }
            }
            if (!in_idx) {
                continue;
            }
            bool dup = false;
            for (uint32_t g = 0U; g < *gfile_n; g++) {
                if (strcmp(gfiles[g].path, rel) == 0) {
                    dup = true;
                    break;
                }
            }
            if (!dup) {
                info_entity__copy_cstr(gfiles[*gfile_n].path, sizeof(gfiles[*gfile_n].path), rel);
                info_entity__copy_cstr(gfiles[*gfile_n].term, sizeof(gfiles[*gfile_n].term),
                                       info_entity__path_basename(rel));
                gfiles[*gfile_n].weight = cr->score;
                (*gfile_n)++;
            }
        }
    }
    free(log_buf);
}

bool info_entity_concept_search(const char *repo_dir, const info_entity_index_t *idx,
                                const char *query, size_t max_out_bytes, bool enable_git_hop,
                                info_concept_result_t *out) {
    return info_entity__concept_search_core(idx, query, max_out_bytes, repo_dir, enable_git_hop,
                                            run_git_bridge, out);
}
