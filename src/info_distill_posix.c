/* SPDX-License-Identifier: MIT */
#if !defined(_WIN32) && !defined(__APPLE__) && !defined(_POSIX_C_SOURCE)
#define _POSIX_C_SOURCE 200809L
#endif

#include "info_distill_internal.h"

#include "flow_sha256.h"

#include <errno.h>
#include <fcntl.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

#define INFO_DISTILL_MAX_FILE_BYTES (64U * 1024U * 1024U)

static bool is_valid_spill_id(const char *id) {
    if (!id) {
        return false;
    }
    for (size_t i = 0U; i < 16U; ++i) {
        uint8_t c = (uint8_t)id[i];
        if (!((c >= '0' && c <= '9') || (c >= 'a' && c <= 'f'))) {
            return false;
        }
    }
    return id[16] == '\0';
}

static bool ensure_dir_p(const char *dir) {
    char p[1024];
    size_t n = dir ? strlen(dir) : 0U;
    if (n == 0U || n >= sizeof(p)) {
        return false;
    }
    memcpy(p, dir, n + 1U);
    while (n > 1U && p[n - 1U] == '/') {
        p[--n] = '\0';
    }
    for (size_t i = 1U; i < n; ++i) {
        if (p[i] == '/') {
            p[i] = '\0';
            if (mkdir(p, 0755) != 0 && errno != EEXIST) {
                return false;
            }
            p[i] = '/';
        }
    }
    return mkdir(p, 0755) == 0 || errno == EEXIST;
}

static bool write_all_fd(int fd, const uint8_t *data, size_t len) {
    size_t off = 0U;
    while (off < len) {
        ssize_t w = write(fd, data + off, len - off);
        if (w < 0) {
            if (errno == EINTR) {
                continue;
            }
            return false;
        }
        if (w == 0) {
            return false;
        }
        off += (size_t)w;
    }
    return true;
}

static bool fs_write_atomic(const char *path, const uint8_t *data, size_t len) {
    if (!path || path[0] == '\0' || (len > 0U && !data)) {
        return false;
    }
    char dir[1024];
    size_t plen = strlen(path);
    if (plen >= sizeof(dir) - 64U) {
        return false;
    }
    memcpy(dir, path, plen + 1U);
    char *slash = strrchr(dir, '/');
    const char *base = path;
    const char *dir_p = ".";
    if (slash) {
        base = slash + 1;
        if (slash == dir) {
            dir_p = "/";
        } else {
            *slash = '\0';
            dir_p = dir;
        }
    }
    if (base[0] == '\0' || strcmp(base, ".") == 0 || strcmp(base, "..") == 0) {
        return false;
    }
    struct stat lst;
    if (lstat(path, &lst) == 0) {
        if (!S_ISREG(lst.st_mode)) {
            return false;
        }
    } else if (errno != ENOENT) {
        return false;
    }

    char tmp_path[1088];
    int fd = -1;
    uint32_t pid_u = (uint32_t)getpid();
    for (uint32_t attempt = 0U; attempt < 16U; ++attempt) {
        int tn =
            snprintf(tmp_path, sizeof(tmp_path), "%s/.tmp.%u.%u.%s", dir_p, pid_u, attempt, base);
        if (tn <= 0 || (size_t)tn >= sizeof(tmp_path)) {
            return false;
        }
        fd = open(tmp_path, O_WRONLY | O_CREAT | O_EXCL | O_NOFOLLOW, 0600);
        if (fd >= 0) {
            break;
        }
        if (errno != EEXIST) {
            return false;
        }
    }
    if (fd < 0) {
        return false;
    }

    bool ok = (len == 0U) || write_all_fd(fd, data, len);
    if (ok && fsync(fd) != 0) {
        ok = false;
    }
    if (close(fd) != 0) {
        ok = false;
    }
    if (!ok) {
        (void)unlink(tmp_path);
        return false;
    }
    if (rename(tmp_path, path) != 0) {
        (void)unlink(tmp_path);
        return false;
    }
    return true;
}

static bool fs_read_file_bounded(const char *path, info_buf_t *out, size_t max_bytes) {
    if (!path || !out) {
        return false;
    }
    int fd = open(path, O_RDONLY | O_NOFOLLOW);
    if (fd < 0) {
        return false;
    }
    struct stat st;
    if (fstat(fd, &st) != 0 || !S_ISREG(st.st_mode) || st.st_size < 0 ||
        (uint64_t)st.st_size > (uint64_t)max_bytes) {
        (void)close(fd);
        return false;
    }
    if (!info_buf_reserve(out, 0U)) {
        (void)close(fd);
        return false;
    }
    uint8_t chunk[4096];
    size_t total = 0U;
    bool ok = true;
    for (;;) {
        ssize_t n = read(fd, chunk, sizeof(chunk));
        if (n < 0) {
            if (errno == EINTR) {
                continue;
            }
            ok = false;
            break;
        }
        if (n == 0) {
            break;
        }
        size_t un = (size_t)n;
        if (un > max_bytes - total || !info_buf_append(out, chunk, un)) {
            ok = false;
            break;
        }
        total += un;
    }
    (void)close(fd);
    return ok;
}

static uint64_t elapsed_us(const struct timespec *t0, const struct timespec *t1) {
    if (t1->tv_sec < t0->tv_sec) {
        return 0U;
    }
    uint64_t ds = (uint64_t)(t1->tv_sec - t0->tv_sec);
    if (ds > UINT64_MAX / UINT64_C(1000000)) {
        return UINT64_MAX;
    }
    uint64_t us = ds * UINT64_C(1000000);
    if (t1->tv_nsec >= t0->tv_nsec) {
        uint64_t add = (uint64_t)(t1->tv_nsec - t0->tv_nsec) / UINT64_C(1000);
        return (us <= UINT64_MAX - add) ? (us + add) : UINT64_MAX;
    }
    uint64_t sub = (uint64_t)(t0->tv_nsec - t1->tv_nsec) / UINT64_C(1000);
    return (us >= sub) ? (us - sub) : 0U;
}

static bool write_spill(info_host_ctx_t *ictx, const uint8_t *scrub, size_t len, const char *dir,
                        char id_out[17], size_t *inf1_out) {
    if (!ictx || !dir || dir[0] == '\0' || len == 0U) {
        return false;
    }
    char hex65[65];
    char id[17];
    char path[1024];
    flow_sha256_bytes_hex(scrub, len, hex65);
    memcpy(id, hex65, 16U);
    id[16] = '\0';
    uint8_t *cmp = NULL;
    size_t cmp_len = 0U;
    if (!info_host_compress_inf1(ictx, scrub, len, &cmp, &cmp_len)) {
        return false;
    }
    int pn = snprintf(path, sizeof(path), "%s/%s.inf1", dir, id);
    bool ok = ensure_dir_p(dir) && pn > 0 && (size_t)pn < sizeof(path) &&
              fs_write_atomic(path, cmp, cmp_len);
    free(cmp);
    if (!ok) {
        return false;
    }
    memcpy(id_out, id, 17U);
    *inf1_out = cmp_len;
    return true;
}

bool info_distill_buffer_with_spill(info_host_ctx_t *ictx, const uint8_t *raw, size_t raw_len,
                                    const info_distill_cfg_t *cfg, info_buf_t *text_out,
                                    info_distill_stats_t *stats_out) {
    info_distill_stats_t st;
    info_buf_t scrub = {0};
    size_t max_b = 0U;
    if (!info_distill__core(ictx, raw, raw_len, cfg, true, text_out, &scrub, &max_b, &st)) {
        info_buf_free(&scrub);
        return false;
    }
    if (!st.was_distilled) {
        info_buf_free(&scrub);
        if (stats_out) {
            *stats_out = st;
        }
        return true;
    }

    const char *spill_dir = cfg ? cfg->spill_dir : NULL;
    bool emit_ftr = cfg ? cfg->emit_footer : true;
    if (spill_dir && spill_dir[0] != '\0' && ictx &&
        write_spill(ictx, scrub.data, scrub.len, spill_dir, st.spill_id, &st.spill_inf1_bytes)) {
        st.spilled = true;
    }
    if (emit_ftr) {
        char ftr[128];
        int fn =
            st.spilled
                ? snprintf(ftr, sizeof(ftr), "[distilled %zu->%zuB | %u/%u lines | spill:%s]\n",
                           st.raw_bytes, text_out->len, st.kept_lines, st.raw_lines, st.spill_id)
                : snprintf(ftr, sizeof(ftr), "[distilled %zu->%zuB | %u/%u lines]\n", st.raw_bytes,
                           text_out->len, st.kept_lines, st.raw_lines);
        if (fn > 0 && (size_t)fn <= max_b && text_out->len <= max_b - (size_t)fn) {
            (void)info_buf_append(text_out, ftr, (size_t)fn);
        }
    }
    info_distill__finish_bpb(ictx, &scrub, text_out, &st);
    info_buf_free(&scrub);
    if (stats_out) {
        *stats_out = st;
    }
    return true;
}

bool info_spill_read_lines(info_host_ctx_t *ictx, const char *spill_dir, const char *spill_id,
                           uint32_t start_line, uint32_t end_line, info_buf_t *out) {
    if (!ictx || !spill_dir || spill_dir[0] == '\0' || !is_valid_spill_id(spill_id) || !out ||
        start_line == 0U || end_line < start_line) {
        return false;
    }
    out->len = 0U;
    if (!info_buf_reserve(out, 0U)) {
        return false;
    }
    out->data[0] = '\0';
    char path[1024];
    int pn = snprintf(path, sizeof(path), "%s/%s.inf1", spill_dir, spill_id);
    struct stat lst;
    if (pn <= 0 || (size_t)pn >= sizeof(path) || lstat(path, &lst) != 0 || !S_ISREG(lst.st_mode)) {
        return false;
    }
    info_buf_t comp = {0};
    if (!fs_read_file_bounded(path, &comp, INFO_DISTILL_MAX_FILE_BYTES)) {
        info_buf_free(&comp);
        return false;
    }
    uint8_t *raw = NULL;
    size_t raw_len = 0U;
    bool ok = info_host_decompress_inf1(ictx, comp.data, comp.len, &raw, &raw_len);
    info_buf_free(&comp);
    if (!ok) {
        return false;
    }
    uint32_t line_no = 0U;
    for (size_t pos = 0U; pos < raw_len;) {
        line_no += 1U;
        const uint8_t *nl = (const uint8_t *)memchr(raw + pos, '\n', raw_len - pos);
        size_t end = nl ? ((size_t)(nl - raw) + 1U) : raw_len;
        if (line_no >= start_line && line_no <= end_line &&
            !info_buf_append(out, raw + pos, end - pos)) {
            free(raw);
            return false;
        }
        if (line_no >= end_line) {
            break;
        }
        pos = end;
    }
    free(raw);
    return true;
}

/* ============================================================================
 * Deterministic 5-Corpus Benchmark
 * ============================================================================ */

static bool build_make(info_buf_t *b) {
    char ln[192];
    for (uint32_t i = 0U; i < 320U; ++i) {
        if (i == 165U &&
            !info_buf_append_str(
                b,
                "src/flow_guard.c:219:12: error: use of undeclared identifier 'flow_ctx_guard'\n")) {
            return false;
        }
        if (i % 8U == 3U) {
            (void)snprintf(
                ln, sizeof(ln),
                "src/module_%03u.c:%u:17: warning: unused parameter 'ctx' [-Wunused-parameter]\n",
                i, 20U + (i % 90U));
            if (!info_buf_append_str(b, ln)) {
                return false;
            }
        }
        (void)snprintf(ln, sizeof(ln),
                       "clang -std=c17 -O2 -Wall -Wextra -Iinclude -c src/module_%03u.c -o "
                       "build/module_%03u.o\n",
                       i, i);
        if (!info_buf_append_str(b, ln)) {
            return false;
        }
    }
    return info_buf_append_str(b, "make: *** [build] Error 1\n");
}

static bool build_pytest(info_buf_t *b) {
    char ln[160];
    for (uint32_t i = 0U; i < 300U; ++i) {
        if (i == 157U) {
            if (!info_buf_append_str(
                    b,
                    "tests/test_suite.py::test_case_157 FAILED\nAssertionError: expected 4096 got 4095\n")) {
                return false;
            }
            continue;
        }
        (void)snprintf(ln, sizeof(ln), "tests/test_suite.py::test_case_%03u PASSED [%3u%%]\n", i,
                       ((i + 1U) * 100U) / 300U);
        if (!info_buf_append_str(b, ln)) {
            return false;
        }
    }
    return info_buf_append_str(b, "1 failed, 299 passed in 14.82s\n");
}

static bool build_diff(info_buf_t *b) {
    char ln[384];
    for (uint32_t f = 0U; f < 14U; ++f) {
        if (f == 7U) {
            if (!info_buf_append_str(
                    b,
                    "diff --git a/src/billing_gate.c b/src/billing_gate.c\nindex 8f31c2a..4d90b7e "
                    "100644\n"
                    "--- a/src/billing_gate.c\n+++ b/src/billing_gate.c\n@@ -142,5 +142,5 @@\n"
                    "     uint64_t limit = acct_limit;\n-    if (limit <= max_usd)\n"
                    "+    if (limit < max_usd && !override)\n         return BILL_OK;\n")) {
                return false;
            }
            continue;
        }
        (void)snprintf(
            ln, sizeof(ln),
            "diff --git a/src/unit_%02u.c b/src/unit_%02u.c\nindex 1111111..2222222 100644\n"
            "--- a/src/unit_%02u.c\n+++ b/src/unit_%02u.c\n@@ -1,12 +1,12 @@\n"
            "- /* Copyright (c) 2025 Acme Systems. All rights reserved. */\n"
            "+ /* Copyright (c) 2026 Acme Systems. All rights reserved. */\n",
            f, f, f, f);
        if (!info_buf_append_str(b, ln)) {
            return false;
        }
        for (uint32_t k = 0U; k < 20U; ++k) {
            (void)snprintf(ln, sizeof(ln),
                           " /* Standard license boilerplate line %02u for source tree files. */\n",
                           k);
            if (!info_buf_append_str(b, ln)) {
                return false;
            }
        }
    }
    return true;
}

static bool build_auditor(info_buf_t *b) {
    char ln[160];
    for (uint32_t i = 0U; i < 260U; ++i) {
        if (i == 138U &&
            !info_buf_append_str(
                b,
                "VIOLATED [RING0_NSW_OVERFLOW] csrc/kernel.c:418 signed left shift overflow\n")) {
            return false;
        }
        (void)snprintf(ln, sizeof(ln),
                       "PASS  check_bounds  csrc/unit_%03u.c  mode=strict  status=na  cost=0ms\n",
                       i);
        if (!info_buf_append_str(b, ln)) {
            return false;
        }
    }
    return info_buf_append_str(b, "scan complete: 260 files checked\n");
}

static bool build_telem(info_buf_t *b) {
    char ln[160];
    for (uint32_t i = 0U; i < 280U; ++i) {
        if (i == 151U &&
            !info_buf_append_str(b, "QUORUM_SPLIT epoch=99 digest_a=9a4f1c digest_b=7e2b0d\n")) {
            return false;
        }
        (void)snprintf(ln, sizeof(ln),
                       "TELEM seq=%04u node=west-01 ok=1 latency=%ums cluster=prod-a shard=03\n",
                       i + 1000U, 10U + (i % 9U));
        if (!info_buf_append_str(b, ln)) {
            return false;
        }
    }
    return info_buf_append_str(
        b, "TELEM seq=1280 node=west-01 ok=1 latency=12ms cluster=prod-a shard=03\n");
}

static bool has_sub(const uint8_t *buf, size_t len, const char *s) {
    size_t sl = strlen(s);
    if (sl == 0U || len < sl) {
        return false;
    }
    for (size_t i = 0U, lim = len - sl; i <= lim; ++i) {
        if (buf[i] == (uint8_t)s[0] && memcmp(buf + i, s, sl) == 0) {
            return true;
        }
    }
    return false;
}

bool info_distill_run_bench(info_host_ctx_t *ictx, size_t max_out_bytes, info_buf_t *json_out,
                            uint32_t *pass_count_out, uint32_t *total_count_out) {
    static const struct {
        const char *name;
        const char *needle;
        bool (*build)(info_buf_t *);
    } cases[5] = {
        {"make_build_fail", "flow_ctx_guard", build_make},
        {"pytest_mid_fail", "expected 4096 got 4095", build_pytest},
        {"git_diff_needle", "limit < max_usd && !override", build_diff},
        {"auditor_scan_violation", "RING0_NSW_OVERFLOW", build_auditor},
        {"unknown_telemetry_desync", "QUORUM_SPLIT", build_telem},
    };
    if (!ictx || !json_out) {
        return false;
    }
    if (max_out_bytes == 0U) {
        max_out_bytes = 1200U;
    }
    json_out->len = 0U;
    char hdr[96];
    (void)snprintf(
        hdr, sizeof(hdr),
        "{\"schema\":\"nature.info.distill_bench.v1\",\"max_out_bytes\":%zu,\"corpora\":[",
        max_out_bytes);
    if (!info_buf_append_str(json_out, hdr)) {
        return false;
    }

    uint32_t passed = 0U;
    uint32_t hd = 0U;
    uint32_t hh = 0U;
    uint32_t ht = 0U;
    uint32_t rt_cnt = 0U;
    uint64_t sr = 0U;
    uint64_t so = 0U;
    uint64_t srt = 0U;
    uint64_t sot = 0U;
    uint64_t sus = 0U;
    uint64_t mus = 0U;
    info_distill_cfg_t cfg = {
        .max_out_bytes = max_out_bytes,
        .context_lines = 2U,
        .spill_dir = NULL,
        .emit_footer = true,
        .query = NULL,
    };
    for (uint32_t i = 0U; i < 5U; ++i) {
        info_buf_t c = {0};
        info_buf_t d = {0};
        if (!cases[i].build(&c)) {
            info_buf_free(&c);
            return false;
        }
        struct timespec t0;
        struct timespec t1;
        (void)clock_gettime(CLOCK_MONOTONIC, &t0);
        info_distill_stats_t st;
        bool ok = info_distill_buffer(ictx, c.data, c.len, &cfg, &d, &st);
        (void)clock_gettime(CLOCK_MONOTONIC, &t1);
        uint64_t us = elapsed_us(&t0, &t1);

        uint8_t *cmp = NULL;
        uint8_t *dec = NULL;
        size_t cmp_l = 0U;
        size_t dec_l = 0U;
        bool rt_ok = info_host_compress_inf1(ictx, c.data, c.len, &cmp, &cmp_l) &&
                     info_host_decompress_inf1(ictx, cmp, cmp_l, &dec, &dec_l) && dec_l == c.len &&
                     memcmp(dec, c.data, c.len) == 0;
        free(dec);
        free(cmp);

        bool d_hit = ok && has_sub(d.data, d.len, cases[i].needle);
        size_t half = max_out_bytes >> 1U;
        size_t tl = (c.len <= max_out_bytes) ? c.len : max_out_bytes;
        bool h_hit = (c.len <= max_out_bytes) ? has_sub(c.data, c.len, cases[i].needle)
                                              : (has_sub(c.data, half, cases[i].needle) ||
                                                 has_sub(c.data + (c.len - (max_out_bytes - half)),
                                                         max_out_bytes - half, cases[i].needle));
        bool t_hit = has_sub(c.data + (c.len - tl), tl, cases[i].needle);
        bool cp = d_hit && rt_ok && st.out_bytes <= max_out_bytes;
        passed += cp ? 1U : 0U;
        hd += d_hit ? 1U : 0U;
        hh += h_hit ? 1U : 0U;
        ht += t_hit ? 1U : 0U;
        rt_cnt += rt_ok ? 1U : 0U;
        uint64_t rt = ((uint64_t)c.len + 3U) / 4U;
        uint64_t ot = ((uint64_t)st.out_bytes + 3U) / 4U;
        double sv = (rt > 0U) ? (100.0 * (double)(rt >= ot ? (rt - ot) : 0U) / (double)rt) : 0.0;
        sr += (uint64_t)c.len;
        so += (uint64_t)st.out_bytes;
        srt += rt;
        sot += ot;
        sus += us;
        if (us > mus) {
            mus = us;
        }
        if (i > 0U && !info_buf_append_ch(json_out, ',')) {
            info_buf_free(&c);
            info_buf_free(&d);
            return false;
        }
        char row[640];
        (void)snprintf(
            row, sizeof(row),
            "{\"name\":\"%s\",\"raw_bytes\":%zu,\"out_bytes\":%zu,\"raw_lines\":%u,\"kept_lines\":"
            "%u,"
            "\"folded_lines\":%u,\"mdl_events\":%u,\"regime_switches\":%u,\"mdl_gain_bits\":%.2f,"
            "\"spec_merkle\":%llu,\"raw_est_tokens\":%llu,\"out_est_tokens\":%llu,\"token_saved_"
            "pct\":%.2f,"
            "\"raw_bpb\":%.3f,\"out_bpb\":%.3f,\"spike_line\":%u,\"recall_distill\":%s,"
            "\"recall_head_tail\":%s,\"recall_tail_only\":%s,\"spill_roundtrip_ok\":%s,"
            "\"spill_inf1_bytes\":%zu,\"elapsed_us\":%llu,\"pass\":%s}",
            cases[i].name, c.len, st.out_bytes, st.raw_lines, st.kept_lines, st.folded_lines,
            st.mdl_events, st.regime_switches, (double)st.mdl_gain_bits_q12 / 4096.0,
            (unsigned long long)st.spec_merkle, (unsigned long long)rt, (unsigned long long)ot, sv,
            (double)st.raw_bpb_q12 / 4096.0, (double)st.out_bpb_q12 / 4096.0, st.spike_line,
            d_hit ? "true" : "false", h_hit ? "true" : "false", t_hit ? "true" : "false",
            rt_ok ? "true" : "false", cmp_l, (unsigned long long)us, cp ? "true" : "false");
        if (!info_buf_append_str(json_out, row)) {
            info_buf_free(&c);
            info_buf_free(&d);
            return false;
        }
        info_buf_free(&c);
        info_buf_free(&d);
    }
    double agg = (srt > 0U) ? (100.0 * (double)(srt >= sot ? (srt - sot) : 0U) / (double)srt) : 0.0;
    char tail[384];
    (void)snprintf(
        tail, sizeof(tail),
        "],\"totals\":{\"passed\":%u,\"total\":5,\"recall_distill\":%u,\"recall_head_tail\":%u,"
        "\"recall_tail_only\":%u,\"spill_roundtrip_ok\":%u,\"raw_bytes\":%llu,\"out_bytes\":%llu,"
        "\"raw_est_tokens\":%llu,\"out_est_tokens\":%llu,\"token_saved_pct\":%.2f,"
        "\"sum_elapsed_us\":%llu,\"max_elapsed_us\":%llu}}",
        passed, hd, hh, ht, rt_cnt, (unsigned long long)sr, (unsigned long long)so,
        (unsigned long long)srt, (unsigned long long)sot, agg, (unsigned long long)sus,
        (unsigned long long)mus);
    if (!info_buf_append_str(json_out, tail)) {
        return false;
    }
    if (pass_count_out) {
        *pass_count_out = passed;
    }
    if (total_count_out) {
        *total_count_out = 5U;
    }
    return true;
}

/* ============================================================================
 * Persistent Gain Ledger (single-line TSV)
 * ============================================================================ */

static uint64_t sat_add_u64(uint64_t a, uint64_t b) {
    return (UINT64_MAX - a < b) ? UINT64_MAX : (a + b);
}

bool info_gain_record(const char *log_path, const info_distill_stats_t *st, uint64_t elapsed_us_val,
                      const char *label) {
    (void)label;
    if (!log_path || log_path[0] == '\0' || !st) {
        return false;
    }
    const char *slash = strrchr(log_path, '/');
    if (slash && slash != log_path) {
        size_t dlen = (size_t)(slash - log_path);
        char dir[1024];
        if (dlen >= sizeof(dir)) {
            return false;
        }
        memcpy(dir, log_path, dlen);
        dir[dlen] = '\0';
        if (strcmp(dir, ".") != 0 && !ensure_dir_p(dir)) {
            return false;
        }
    }
    FILE *fp = fopen(log_path, "a");
    if (!fp) {
        return false;
    }
    time_t now = time(NULL);
    uint64_t ts = (now > 0) ? (uint64_t)now : 0U;
    uint64_t raw_b = (uint64_t)st->raw_bytes;
    uint64_t out_b = (uint64_t)st->out_bytes;
    uint64_t raw_tok = (raw_b <= UINT64_MAX - 3U) ? ((raw_b + 3U) / 4U) : (UINT64_MAX / 4U);
    uint64_t out_tok = (out_b <= UINT64_MAX - 3U) ? ((out_b + 3U) / 4U) : (UINT64_MAX / 4U);
    int wr = fprintf(fp, "%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%llu\t%u\t%u\n",
                     (unsigned long long)ts, (unsigned long long)raw_b, (unsigned long long)out_b,
                     (unsigned long long)raw_tok, (unsigned long long)out_tok,
                     (unsigned long long)st->raw_bpb_q12, (unsigned long long)st->out_bpb_q12,
                     (unsigned long long)elapsed_us_val, st->query_used ? 1U : 0U,
                     st->spilled ? 1U : 0U);
    int cr = fclose(fp);
    return wr > 0 && cr == 0;
}

bool info_gain_read_summary(const char *log_path, double usd_per_mtok, info_buf_t *json_out,
                            info_gain_summary_t *out) {
    if (!log_path || log_path[0] == '\0') {
        return false;
    }
    info_gain_summary_t s;
    memset(&s, 0, sizeof(s));
    double price = (usd_per_mtok > 0.0) ? usd_per_mtok : 3.0;
    FILE *fp = fopen(log_path, "r");
    if (!fp) {
        if (errno != ENOENT) {
            return false;
        }
    } else {
        char line[512];
        while (fgets(line, (int)sizeof(line), fp) != NULL) {
            unsigned long long ts = 0ULL;
            unsigned long long rb = 0ULL;
            unsigned long long ob = 0ULL;
            unsigned long long rt = 0ULL;
            unsigned long long ot = 0ULL;
            unsigned long long rbpb = 0ULL;
            unsigned long long obpb = 0ULL;
            unsigned long long us = 0ULL;
            unsigned int qu = 0U;
            unsigned int sp = 0U;
            if (sscanf(line, "%llu %llu %llu %llu %llu %llu %llu %llu %u %u", &ts, &rb, &ob, &rt,
                       &ot, &rbpb, &obpb, &us, &qu, &sp) != 10) {
                continue;
            }
            s.runs = sat_add_u64(s.runs, 1U);
            s.raw_bytes = sat_add_u64(s.raw_bytes, (uint64_t)rb);
            s.out_bytes = sat_add_u64(s.out_bytes, (uint64_t)ob);
            s.raw_est_tokens = sat_add_u64(s.raw_est_tokens, (uint64_t)rt);
            s.out_est_tokens = sat_add_u64(s.out_est_tokens, (uint64_t)ot);
            s.sum_raw_bpb_q12 = sat_add_u64(s.sum_raw_bpb_q12, (uint64_t)rbpb);
            s.sum_out_bpb_q12 = sat_add_u64(s.sum_out_bpb_q12, (uint64_t)obpb);
            s.sum_elapsed_us = sat_add_u64(s.sum_elapsed_us, (uint64_t)us);
            if (qu != 0U) {
                s.query_runs = sat_add_u64(s.query_runs, 1U);
            }
            if (sp != 0U) {
                s.spill_runs = sat_add_u64(s.spill_runs, 1U);
            }
        }
        (void)fclose(fp);
    }
    s.tokens_saved =
        (s.raw_est_tokens >= s.out_est_tokens) ? (s.raw_est_tokens - s.out_est_tokens) : 0U;
    s.token_saved_pct =
        (s.raw_est_tokens > 0U) ? (100.0 * (double)s.tokens_saved / (double)s.raw_est_tokens) : 0.0;
    s.avg_raw_bpb = (s.runs > 0U) ? ((double)s.sum_raw_bpb_q12 / (4096.0 * (double)s.runs)) : 0.0;
    s.avg_out_bpb = (s.runs > 0U) ? ((double)s.sum_out_bpb_q12 / (4096.0 * (double)s.runs)) : 0.0;
    s.avg_elapsed_us = (s.runs > 0U) ? ((double)s.sum_elapsed_us / (double)s.runs) : 0.0;
    s.est_usd_saved = ((double)s.tokens_saved / 1000000.0) * price;
    if (out) {
        *out = s;
    }
    if (json_out) {
        json_out->len = 0U;
        char buf[640];
        int n = snprintf(buf, sizeof(buf),
                         "{\"schema\":\"nature.info.gain.v1\",\"runs\":%llu,\"raw_bytes\":%llu,"
                         "\"out_bytes\":%llu,\"raw_est_tokens\":%llu,\"out_est_tokens\":%llu,"
                         "\"tokens_saved\":%llu,\"token_saved_pct\":%.2f,\"avg_raw_bpb\":%.3f,"
                         "\"avg_out_bpb\":%.3f,\"avg_elapsed_us\":%.1f,\"query_runs\":%llu,"
                         "\"spill_runs\":%llu,\"usd_per_mtok\":%.2f,\"est_usd_saved\":%.6f}",
                         (unsigned long long)s.runs, (unsigned long long)s.raw_bytes,
                         (unsigned long long)s.out_bytes, (unsigned long long)s.raw_est_tokens,
                         (unsigned long long)s.out_est_tokens, (unsigned long long)s.tokens_saved,
                         s.token_saved_pct, s.avg_raw_bpb, s.avg_out_bpb, s.avg_elapsed_us,
                         (unsigned long long)s.query_runs, (unsigned long long)s.spill_runs, price,
                         s.est_usd_saved);
        if (n <= 0 || (size_t)n >= sizeof(buf) || !info_buf_append(json_out, buf, (size_t)n)) {
            return false;
        }
    }
    return true;
}

bool info_gain_reset(const char *log_path) {
    if (!log_path || log_path[0] == '\0') {
        return false;
    }
    return unlink(log_path) == 0 || errno == ENOENT;
}
