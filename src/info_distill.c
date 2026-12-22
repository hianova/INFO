/* SPDX-License-Identifier: MIT */
#include "info_distill_internal.h"

#include "info.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define INFO_HOST_INF1_MAX_ORIG_BYTES UINT32_C(67108864) /* 64 MiB hard cap */

#define DISTILL_DEF_BUDGET            2048U
#define DISTILL_DEF_CTX               2U
#define DISTILL_MAX_CTX               16U
#define DISTILL_BG_CAP                2048U
#define DISTILL_BG_MAX_LINES          24U
#define DISTILL_BG_LINE_CAP           160U
#define DISTILL_CHUNK_MAX             64U
#define DISTILL_SLICE_CAP             4096U
#define DISTILL_ZOOM_WIN              24U
#define DISTILL_TOP_EVENTS            4U
#define DISTILL_MAX_PEAKS             6U
#define DISTILL_HDR_LOOKBACK          40U
#define DISTILL_FTR_RESERVE           96U
#define DISTILL_BPB_CAP               65536U
#define DISTILL_Q_MAX_TERMS           16U
#define DISTILL_Q_TERM_CAP            64U
#define DISTILL_Q_RAW_CAP             256U
#define DISTILL_Q_MAX_CANDS           24U
#define DISTILL_Q_HUNK_MAX            64U
#define DISTILL_Q_BLK_MAX             32U
#define DISTILL_Q_HDR_BACK            120U

struct info_host_ctx {
    info_codec_ws_t *ws;
};

/* ============================================================================
 * Reusable dynamic byte buffer
 * ============================================================================ */

bool info_buf_reserve(info_buf_t *b, size_t extra) {
    if (!b) {
        return false;
    }
    if (b->len >= SIZE_MAX || extra > SIZE_MAX - 1U - b->len) {
        return false;
    }
    size_t need = b->len + extra + 1U;
    if (need <= b->cap) {
        return true;
    }
    size_t ncap = (b->cap == 0U) ? 256U : b->cap;
    while (ncap < need) {
        if (ncap > SIZE_MAX / 2U) {
            ncap = need;
            break;
        }
        ncap *= 2U;
    }
    uint8_t *nd = (uint8_t *)realloc(b->data, ncap);
    if (!nd) {
        return false;
    }
    b->data = nd;
    b->cap = ncap;
    return true;
}

bool info_buf_append(info_buf_t *b, const void *src, size_t n) {
    if (!b) {
        return false;
    }
    if (n == 0U) {
        return info_buf_reserve(b, 0U);
    }
    if (!src || !info_buf_reserve(b, n)) {
        return false;
    }
    memcpy(b->data + b->len, src, n);
    b->len += n;
    b->data[b->len] = '\0';
    return true;
}

bool info_buf_append_str(info_buf_t *b, const char *s) {
    if (!s) {
        return true;
    }
    return info_buf_append(b, s, strlen(s));
}

bool info_buf_append_ch(info_buf_t *b, char c) {
    return info_buf_append(b, &c, 1U);
}

void info_buf_free(info_buf_t *b) {
    if (!b) {
        return;
    }
    free(b->data);
    b->data = NULL;
    b->len = 0U;
    b->cap = 0U;
}

/* ============================================================================
 * Hosted codec workspace wrappers over Ring-0 libinfo.a
 * ============================================================================ */

info_host_ctx_t *info_host_create(void) {
    info_host_ctx_t *ctx = (info_host_ctx_t *)calloc(1U, sizeof(*ctx));
    if (!ctx) {
        return NULL;
    }
    ctx->ws = (info_codec_ws_t *)calloc(1U, sizeof(info_codec_ws_t));
    if (!ctx->ws) {
        free(ctx);
        return NULL;
    }
    return ctx;
}

void info_host_free(info_host_ctx_t *ctx) {
    if (!ctx) {
        return;
    }
    free(ctx->ws);
    ctx->ws = NULL;
    free(ctx);
}

bool info_host_eval_cond(info_host_ctx_t *ctx, const uint8_t *prefix, size_t prefix_len,
                         const uint8_t *src, size_t src_len, uint64_t *cur_bits_q12,
                         uint64_t *cond_bits_q12, uint64_t *max_surprise_q12) {
    if (!ctx || !ctx->ws || !cur_bits_q12 || !cond_bits_q12 || !max_surprise_q12) {
        return false;
    }
    *cur_bits_q12 = 0U;
    *cond_bits_q12 = 0U;
    *max_surprise_q12 = 0U;
    if ((src == NULL && src_len > 0U) || (prefix == NULL && prefix_len > 0U)) {
        return false;
    }
    if (src_len == 0U) {
        return true;
    }
    info_stream_eval_t ev_cur;
    memset(&ev_cur, 0, sizeof(ev_cur));
    info_eval_stream_bits(ctx->ws, NULL, 0U, src, src_len, 0U, &ev_cur);
    *cur_bits_q12 = ev_cur.total_bits_q12;
    *max_surprise_q12 = ev_cur.max_surprise_q12;

    if (prefix && prefix_len > 0U) {
        info_stream_eval_t ev_cond;
        memset(&ev_cond, 0, sizeof(ev_cond));
        info_eval_stream_bits(ctx->ws, prefix, prefix_len, src, src_len, 0U, &ev_cond);
        *cond_bits_q12 = ev_cond.total_bits_q12;
        if (ev_cond.max_surprise_q12 > *max_surprise_q12) {
            *max_surprise_q12 = ev_cond.max_surprise_q12;
        }
    } else {
        *cond_bits_q12 = ev_cur.total_bits_q12;
    }
    return true;
}

bool info_host_eval_window(info_host_ctx_t *ctx, const uint8_t *prefix, size_t prefix_len,
                           const uint8_t *src, size_t src_len, uint64_t *total_bits_q12,
                           uint64_t *max_surprise_q12, uint64_t *spike_offset) {
    if (!ctx || !ctx->ws) {
        return false;
    }
    if (total_bits_q12) {
        *total_bits_q12 = 0U;
    }
    if (max_surprise_q12) {
        *max_surprise_q12 = 0U;
    }
    if (spike_offset) {
        *spike_offset = 0U;
    }
    if ((src == NULL && src_len > 0U) || (prefix == NULL && prefix_len > 0U)) {
        return false;
    }
    if (src_len == 0U) {
        return true;
    }
    info_stream_eval_t ev;
    memset(&ev, 0, sizeof(ev));
    info_eval_stream_bits(ctx->ws, prefix, prefix_len, src, src_len, 0U, &ev);
    if (total_bits_q12) {
        *total_bits_q12 = ev.total_bits_q12;
    }
    if (max_surprise_q12) {
        *max_surprise_q12 = ev.max_surprise_q12;
    }
    if (spike_offset) {
        *spike_offset = ev.spike_offset;
    }
    return true;
}

bool info_host_eval_fast(info_host_ctx_t *ctx, const uint8_t *src, size_t src_len,
                         uint64_t *total_bits_q12) {
    if (!ctx || !ctx->ws || !total_bits_q12) {
        return false;
    }
    *total_bits_q12 = 0U;
    if (src == NULL && src_len > 0U) {
        return false;
    }
    if (src_len == 0U) {
        return true;
    }
    info_fast_mdl_t fm;
    memset(&fm, 0, sizeof(fm));
    info_eval_fast_mdl(ctx->ws, src, src_len, &fm);
    *total_bits_q12 = fm.total_bits_q12;
    return true;
}

bool info_host_compress_inf1(info_host_ctx_t *ctx, const uint8_t *src, size_t src_len,
                             uint8_t **out_buf, size_t *out_len) {
    if (!ctx || !ctx->ws || !out_buf || !out_len) {
        return false;
    }
    *out_buf = NULL;
    *out_len = 0U;
    if ((src == NULL && src_len > 0U) || src_len > SIZE_MAX / 2U - 64U) {
        return false;
    }
    size_t cap = src_len + src_len / 2U + 64U;
    uint8_t *dst = (uint8_t *)malloc(cap);
    if (!dst) {
        return false;
    }
    static const uint8_t empty[1] = {0U};
    size_t n = info_compress(ctx->ws, src ? src : empty, src_len, dst, cap, 0U);
    if (n == 0U) {
        free(dst);
        return false;
    }
    *out_buf = dst;
    *out_len = n;
    return true;
}

bool info_host_decompress_inf1(info_host_ctx_t *ctx, const uint8_t *src, size_t src_len,
                               uint8_t **out_buf, size_t *out_len) {
    if (!ctx || !ctx->ws || !src || src_len < INFO_INF1_HEADER_BYTES || !out_buf || !out_len) {
        return false;
    }
    *out_buf = NULL;
    *out_len = 0U;
    uint32_t magic = (uint32_t)src[0] | ((uint32_t)src[1] << 8U) | ((uint32_t)src[2] << 16U) |
                     ((uint32_t)src[3] << 24U);
    uint32_t orig_len = (uint32_t)src[4] | ((uint32_t)src[5] << 8U) | ((uint32_t)src[6] << 16U) |
                        ((uint32_t)src[7] << 24U);
    if (magic != INFO_INF1_MAGIC || orig_len > INFO_HOST_INF1_MAX_ORIG_BYTES ||
        (uint64_t)orig_len > (uint64_t)(SIZE_MAX - 1U)) {
        return false;
    }
    size_t cap = (size_t)orig_len + 1U;
    uint8_t *dst = (uint8_t *)malloc(cap);
    if (!dst) {
        return false;
    }
    size_t n = info_decompress(ctx->ws, src, src_len, dst, cap);
    if (n != (size_t)orig_len) {
        free(dst);
        return false;
    }
    dst[n] = '\0';
    *out_buf = dst;
    *out_len = n;
    return true;
}

/* ============================================================================
 * Pure-buffer Context Distillation (MDL + Query MI)
 * ============================================================================ */

typedef struct {
    size_t off;
    size_t len;
    uint32_t line_no;
    bool selected;
} dline_t;

typedef struct {
    uint32_t start_line;
    uint32_t end_line;
    uint64_t cond_bpb_q16;
} dchunk_t;

typedef struct {
    uint32_t peaks[DISTILL_MAX_PEAKS];
    uint32_t n_peaks;
    uint32_t header_line;
    bool has_header;
    uint64_t peak_cond_bits_q12;
} dhot_t;

typedef struct {
    char terms[DISTILL_Q_MAX_TERMS][DISTILL_Q_TERM_CAP];
    size_t lens[DISTILL_Q_MAX_TERMS];
    uint32_t count;
    bool has_full;
} qterms_t;

typedef struct {
    uint32_t start_line;
    uint32_t end_line;
    uint32_t best_line;
    uint32_t best_line_score;
    uint32_t term_mask;
    uint32_t distinct_terms;
    uint32_t hit_lines;
    bool full_hit;
    uint64_t mi_q12;
    uint64_t blk_bits_q12;
} qblk_t;

static uint64_t bpb_q16(uint64_t bits_q12, size_t len) {
    if (len == 0U) {
        return 0U;
    }
    return (bits_q12 > (UINT64_MAX >> 4U)) ? UINT64_MAX : ((bits_q12 << 4U) / (uint64_t)len);
}

static void sort_u64(uint64_t *v, uint32_t n) {
    for (uint32_t i = 1U; i < n; ++i) {
        uint64_t k = v[i];
        uint32_t j = i;
        while (j > 0U && v[j - 1U] > k) {
            v[j] = v[j - 1U];
            j -= 1U;
        }
        v[j] = k;
    }
}

/* Stage 0: strip ANSI CSI/OSC, normalize CRLF->LF, collapse inline CR overwrites. */
static bool scrub_ansi_cr(const uint8_t *raw, size_t raw_len, info_buf_t *out) {
    if (!info_buf_reserve(out, raw_len)) {
        return false;
    }
    out->len = 0U;
    size_t lstart = 0U;
    size_t i = 0U;
    while (i < raw_len) {
        uint8_t c = raw[i];
        if (c == 0x1BU && i + 1U < raw_len) {
            if (raw[i + 1U] == '[') {
                size_t j = i + 2U;
                while (j < raw_len && raw[j] >= 0x30U && raw[j] <= 0x3FU) {
                    j += 1U;
                }
                while (j < raw_len && raw[j] >= 0x20U && raw[j] <= 0x2FU) {
                    j += 1U;
                }
                i = (j < raw_len && raw[j] >= 0x40U && raw[j] <= 0x7EU) ? (j + 1U) : j;
                continue;
            }
            if (raw[i + 1U] == ']') {
                size_t j = i + 2U;
                while (j < raw_len) {
                    if (raw[j] == 0x07U) {
                        j += 1U;
                        break;
                    }
                    if (raw[j] == 0x1BU && j + 1U < raw_len && raw[j + 1U] == '\\') {
                        j += 2U;
                        break;
                    }
                    j += 1U;
                }
                i = j;
                continue;
            }
        }
        if (c == '\r') {
            if (i + 1U < raw_len && raw[i + 1U] == '\n') {
                out->data[out->len++] = '\n';
                lstart = out->len;
                i += 2U;
            } else {
                if (i + 1U < raw_len) {
                    out->len = lstart;
                }
                i += 1U;
            }
            continue;
        }
        out->data[out->len++] = c;
        if (c == '\n') {
            lstart = out->len;
        }
        i += 1U;
    }
    out->data[out->len] = '\0';
    return true;
}

static bool index_lines(const uint8_t *buf, size_t len, dline_t **out_arr, uint32_t *out_n) {
    *out_arr = NULL;
    *out_n = 0U;
    if (len == 0U) {
        return true;
    }
    uint32_t n = 0U;
    for (size_t pos = 0U; pos < len;) {
        if (n == UINT32_MAX) {
            return false;
        }
        n += 1U;
        const uint8_t *nl = (const uint8_t *)memchr(buf + pos, '\n', len - pos);
        if (!nl) {
            break;
        }
        pos = (size_t)(nl - buf) + 1U;
    }
    if ((size_t)n > SIZE_MAX / sizeof(dline_t)) {
        return false;
    }
    dline_t *arr = (dline_t *)calloc((size_t)n, sizeof(dline_t));
    if (!arr) {
        return false;
    }
    uint32_t idx = 0U;
    for (size_t pos = 0U; pos < len && idx < n;) {
        const uint8_t *nl = (const uint8_t *)memchr(buf + pos, '\n', len - pos);
        size_t end = nl ? (size_t)(nl - buf) : len;
        arr[idx].off = pos;
        arr[idx].len = end - pos;
        arr[idx].line_no = idx + 1U;
        idx += 1U;
        if (!nl) {
            break;
        }
        pos = end + 1U;
    }
    *out_arr = arr;
    *out_n = idx;
    return true;
}

static void build_bg_range(const uint8_t *scrub, const dline_t *lines, uint32_t start, uint32_t end,
                           info_buf_t *bg) {
    if (end <= start) {
        return;
    }
    uint32_t span = end - start;
    uint32_t target = (span < DISTILL_BG_MAX_LINES) ? span : DISTILL_BG_MAX_LINES;
    for (uint32_t k = 0U; k < target && bg->len < DISTILL_BG_CAP; ++k) {
        uint32_t p = start + (uint32_t)(((uint64_t)k * (uint64_t)span) / (uint64_t)target);
        while (p < end && lines[p].len == 0U) {
            p += 1U;
        }
        if (p >= end) {
            continue;
        }
        size_t take = (lines[p].len > DISTILL_BG_LINE_CAP) ? DISTILL_BG_LINE_CAP : lines[p].len;
        if (take + 1U > DISTILL_BG_CAP - bg->len) {
            break;
        }
        if (!info_buf_append(bg, scrub + lines[p].off, take) || !info_buf_append_ch(bg, '\n')) {
            return;
        }
    }
}

typedef struct {
    info_buf_t lo;
    info_buf_t hi;
    uint64_t lo_bits;
    uint64_t hi_bits;
    uint32_t mid;
} dbg_pair_t;

static void dbg_pair_free(dbg_pair_t *p) {
    info_buf_free(&p->lo);
    info_buf_free(&p->hi);
}

static const info_buf_t *dbg_pick(const dbg_pair_t *p, uint32_t line_idx, uint64_t *bits_out) {
    if (line_idx < p->mid) {
        *bits_out = p->hi_bits;
        return &p->hi;
    }
    *bits_out = p->lo_bits;
    return &p->lo;
}

static uint64_t eval_cond(info_host_ctx_t *ictx, const info_buf_t *bg, uint64_t bg_bits,
                          info_buf_t *sc, const uint8_t *slice, size_t len) {
    if (!ictx || len == 0U) {
        return 0U;
    }
    sc->len = 0U;
    if (bg->len > 0U && !info_buf_append(sc, bg->data, bg->len)) {
        return 0U;
    }
    if (!info_buf_append(sc, slice, len)) {
        return 0U;
    }
    uint64_t tot = 0U;
    (void)info_host_eval_fast(ictx, sc->data, sc->len, &tot);
    return (tot > bg_bits) ? (tot - bg_bits) : 0U;
}

static size_t span_bytes(const dline_t *lines, uint32_t n, size_t scrub_len, uint32_t a, uint32_t b,
                         size_t cap) {
    if (a >= n || b >= n || b < a) {
        return 0U;
    }
    size_t s = lines[a].off;
    size_t e = lines[b].off + lines[b].len;
    if (e < scrub_len) {
        e += 1U;
    }
    if (e <= s) {
        return 0U;
    }
    return ((e - s) > cap) ? cap : (e - s);
}

static bool ev_better(const info_mdl_event_t *a, const info_mdl_event_t *b) {
    if (a->regime != b->regime) {
        return a->regime > b->regime;
    }
    if (a->peak_aux_q16 != b->peak_aux_q16) {
        return a->peak_aux_q16 > b->peak_aux_q16;
    }
    return a->peak_signal_q16 > b->peak_signal_q16;
}

static uint8_t ascii_lower(uint8_t c) {
    return (c >= (uint8_t)'A' && c <= (uint8_t)'Z') ? (uint8_t)(c + 32U) : c;
}

static bool is_q_ws(uint8_t c) {
    return c == ' ' || c == '\t' || c == '\r' || c == '\n';
}

static bool is_q_tok_ch(uint8_t c) {
    return (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') || c == '_';
}

static bool contains_ci(const uint8_t *hay, size_t hlen, const char *needle_lc, size_t nlen) {
    if (!hay || !needle_lc || nlen == 0U || hlen < nlen) {
        return false;
    }
    uint8_t first = (uint8_t)needle_lc[0];
    size_t lim = hlen - nlen;
    for (size_t i = 0U; i <= lim; ++i) {
        if (ascii_lower(hay[i]) != first) {
            continue;
        }
        size_t j = 1U;
        while (j < nlen && ascii_lower(hay[i + j]) == (uint8_t)needle_lc[j]) {
            j += 1U;
        }
        if (j == nlen) {
            return true;
        }
    }
    return false;
}

static void add_qterm_uniq(qterms_t *qt, const char *src, size_t len) {
    if (!qt || qt->count >= DISTILL_Q_MAX_TERMS || len == 0U) {
        return;
    }
    if (len >= DISTILL_Q_TERM_CAP) {
        len = DISTILL_Q_TERM_CAP - 1U;
    }
    char tmp[DISTILL_Q_TERM_CAP];
    for (size_t i = 0U; i < len; ++i) {
        tmp[i] = (char)ascii_lower((uint8_t)src[i]);
    }
    tmp[len] = '\0';
    for (uint32_t k = 0U; k < qt->count; ++k) {
        if (qt->lens[k] == len && memcmp(qt->terms[k], tmp, len) == 0) {
            return;
        }
    }
    memcpy(qt->terms[qt->count], tmp, len + 1U);
    qt->lens[qt->count] = len;
    qt->count += 1U;
}

static const uint8_t *parse_query_terms(const char *q, qterms_t *qt, size_t *trim_len_out) {
    memset(qt, 0, sizeof(*qt));
    *trim_len_out = 0U;
    if (!q || q[0] == '\0') {
        return NULL;
    }
    size_t a = 0U;
    size_t b = strlen(q);
    while (a < b && is_q_ws((uint8_t)q[a])) {
        a += 1U;
    }
    while (b > a && is_q_ws((uint8_t)q[b - 1U])) {
        b -= 1U;
    }
    if (b <= a) {
        return NULL;
    }
    size_t tlen = b - a;
    *trim_len_out = (tlen > DISTILL_Q_RAW_CAP) ? DISTILL_Q_RAW_CAP : tlen;
    if (tlen >= 2U) {
        add_qterm_uniq(qt, q + a, tlen);
        qt->has_full = (qt->count > 0U);
    }
    size_t i = a;
    while (i < b && qt->count < DISTILL_Q_MAX_TERMS) {
        while (i < b && !is_q_tok_ch((uint8_t)q[i])) {
            i += 1U;
        }
        size_t s = i;
        while (i < b && is_q_tok_ch((uint8_t)q[i])) {
            i += 1U;
        }
        if (i > s) {
            add_qterm_uniq(qt, q + s, i - s);
        }
    }
    if (qt->count == 0U) {
        add_qterm_uniq(qt, q + a, tlen);
    }
    return (const uint8_t *)(q + a);
}

static uint32_t popcount_u32(uint32_t v) {
    uint32_t c = 0U;
    for (uint32_t b = 0U; b < 32U; ++b) {
        c += (v >> b) & 1U;
    }
    return c;
}

static bool is_diff_file_hdr(const uint8_t *ln, size_t len) {
    return len >= 10U && memcmp(ln, "diff --git", 10U) == 0;
}

static bool is_diff_hunk_hdr(const uint8_t *ln, size_t len) {
    return len >= 3U && memcmp(ln, "@@ ", 3U) == 0;
}

static bool is_hdr_line(const uint8_t *ln, size_t len) {
    if (len < 3U) {
        return false;
    }
    uint8_t c0 = ln[0];
    if (c0 == ' ' || c0 == '\t' || c0 == '+' || c0 == '-') {
        return false;
    }
    return (len >= 5U && memcmp(ln, "diff ", 5U) == 0) || (c0 == '@' && ln[1] == '@') ||
           (c0 == '=' && ln[1] == '=') || c0 == '#' || ln[len - 1U] == ':';
}

static uint64_t chunk_max_bpb_q16(info_host_ctx_t *ictx, const uint8_t *scrub, size_t scrub_len,
                                  const dline_t *lines, uint32_t n_lines, const dbg_pair_t *bgp,
                                  info_buf_t *sc, uint32_t la, uint32_t lb) {
    uint64_t bg_bits = 0U;
    const info_buf_t *bg = dbg_pick(bgp, la + ((lb - la) >> 1U), &bg_bits);
    size_t full_len = span_bytes(lines, n_lines, scrub_len, la, lb, SIZE_MAX);
    if (full_len == 0U) {
        return 0U;
    }
    size_t base = lines[la].off;
    if (full_len <= DISTILL_SLICE_CAP) {
        return bpb_q16(eval_cond(ictx, bg, bg_bits, sc, scrub + base, full_len), full_len);
    }
    size_t max_off = full_len - DISTILL_SLICE_CAP;
    size_t offs[3] = {0U, max_off >> 1U, max_off};
    uint64_t best = 0U;
    for (uint32_t p = 0U; p < 3U; ++p) {
        uint64_t v =
            bpb_q16(eval_cond(ictx, bg, bg_bits, sc, scrub + base + offs[p], DISTILL_SLICE_CAP),
                    DISTILL_SLICE_CAP);
        if (v > best) {
            best = v;
        }
    }
    return best;
}

static uint64_t eval_query_mi(info_host_ctx_t *ictx, const uint8_t *q, size_t q_len,
                              uint64_t q_bits, info_buf_t *sc, const uint8_t *slice, size_t slen,
                              uint64_t *blk_bits_out) {
    if (!ictx || q_len == 0U || slen == 0U) {
        if (blk_bits_out) {
            *blk_bits_out = 0U;
        }
        return 0U;
    }
    uint64_t b_bits = 0U;
    uint64_t qb_bits = 0U;
    (void)info_host_eval_fast(ictx, slice, slen, &b_bits);
    if (blk_bits_out) {
        *blk_bits_out = b_bits;
    }
    sc->len = 0U;
    if (!info_buf_append(sc, q, q_len) || !info_buf_append_ch(sc, '\n') ||
        !info_buf_append(sc, slice, slen)) {
        return 0U;
    }
    (void)info_host_eval_fast(ictx, sc->data, sc->len, &qb_bits);
    uint64_t cond = (qb_bits > q_bits) ? (qb_bits - q_bits) : 0U;
    return (b_bits > cond) ? (b_bits - cond) : 0U;
}

static bool zoom_event(info_host_ctx_t *ictx, const uint8_t *scrub, size_t scrub_len,
                       const dline_t *lines, uint32_t n_lines, const dbg_pair_t *bgp,
                       info_buf_t *sc, uint32_t la, uint32_t lb, dhot_t *hot) {
    if (la >= n_lines || lb >= n_lines || lb < la) {
        return false;
    }
    for (uint32_t it = 0U; it < 8U && (lb - la + 1U) > DISTILL_ZOOM_WIN; ++it) {
        uint32_t span = lb - la + 1U;
        uint32_t subs = (span < 8U) ? span : 8U;
        uint32_t ba = la;
        uint32_t bb = lb;
        uint64_t best_bpb = 0U;
        bool picked = false;
        for (uint32_t s = 0U; s < subs; ++s) {
            uint32_t sa = la + (uint32_t)(((uint64_t)s * (uint64_t)span) / (uint64_t)subs);
            uint32_t sbe = la + (uint32_t)(((uint64_t)(s + 1U) * (uint64_t)span) / (uint64_t)subs);
            if (sbe <= sa) {
                continue;
            }
            uint64_t bpb =
                chunk_max_bpb_q16(ictx, scrub, scrub_len, lines, n_lines, bgp, sc, sa, sbe - 1U);
            if (!picked || bpb > best_bpb) {
                picked = true;
                best_bpb = bpb;
                ba = sa;
                bb = sbe - 1U;
            }
        }
        if (!picked || (ba == la && bb == lb)) {
            break;
        }
        la = ba;
        lb = bb;
    }

    uint32_t cnt = lb - la + 1U;
    uint32_t n_ne = 0U;
    if (cnt > DISTILL_ZOOM_WIN) {
        cnt = DISTILL_ZOOM_WIN;
    }
    uint64_t lbits[DISTILL_ZOOM_WIN];
    uint64_t lbpbs[DISTILL_ZOOM_WIN];
    uint64_t exc[DISTILL_ZOOM_WIN];
    uint64_t srtd[DISTILL_ZOOM_WIN];
    uint32_t ord[DISTILL_ZOOM_WIN];
    for (uint32_t i = 0U; i < cnt; ++i) {
        uint32_t idx = la + i;
        uint64_t bg_bits = 0U;
        const info_buf_t *bg = dbg_pick(bgp, idx, &bg_bits);
        size_t slen = (lines[idx].len > DISTILL_SLICE_CAP) ? DISTILL_SLICE_CAP : lines[idx].len;
        lbits[i] = eval_cond(ictx, bg, bg_bits, sc, scrub + lines[idx].off, slen);
        lbpbs[i] = bpb_q16(lbits[i], slen);
        ord[i] = i;
        if (slen > 0U) {
            srtd[n_ne++] = lbpbs[i];
        }
    }
    if (n_ne == 0U) {
        return false;
    }
    sort_u64(srtd, n_ne);
    uint64_t med_bpb = srtd[n_ne >> 1U];
    for (uint32_t i = 0U; i < cnt; ++i) {
        uint64_t exp_q12 = (med_bpb >> 4U) * (uint64_t)lines[la + i].len;
        exc[i] = (lines[la + i].len > 0U && lbits[i] > exp_q12) ? (lbits[i] - exp_q12) : 0U;
    }
    for (uint32_t a = 0U; a < cnt; ++a) {
        uint32_t best = a;
        for (uint32_t b = a + 1U; b < cnt; ++b) {
            uint32_t ib = ord[b];
            uint32_t im = ord[best];
            if (exc[ib] > exc[im] || (exc[ib] == exc[im] && lbpbs[ib] > lbpbs[im])) {
                best = b;
            }
        }
        uint32_t tmp = ord[a];
        ord[a] = ord[best];
        ord[best] = tmp;
    }

    memset(hot, 0, sizeof(*hot));
    uint64_t top_exc = 0U;
    for (uint32_t a = 0U; a < cnt && hot->n_peaks < DISTILL_MAX_PEAKS; ++a) {
        uint32_t s = ord[a];
        if (lines[la + s].len == 0U) {
            continue;
        }
        if (hot->n_peaks == 0U) {
            top_exc = exc[s];
            hot->peak_cond_bits_q12 = lbits[s];
        } else if (exc[s] == 0U || exc[s] * 3U < top_exc) {
            break;
        }
        hot->peaks[hot->n_peaks++] = la + s;
    }
    if (hot->n_peaks == 0U) {
        return false;
    }
    uint32_t pk = hot->peaks[0];
    uint32_t back = (pk > DISTILL_HDR_LOOKBACK) ? (pk - DISTILL_HDR_LOOKBACK) : 0U;
    for (uint32_t h = pk; h > back;) {
        h -= 1U;
        if (is_hdr_line(scrub + lines[h].off, lines[h].len)) {
            hot->has_header = true;
            hot->header_line = h;
            break;
        }
    }
    return true;
}

static size_t render_sel(const uint8_t *scrub, const dline_t *lines, uint32_t n_lines, size_t max_b,
                         info_buf_t *out, uint32_t *kept_out, uint32_t *fold_out) {
    if (out) {
        out->len = 0U;
        if (out->data) {
            out->data[0] = '\0';
        }
    }
    uint32_t kept = 0U;
    uint32_t i = 0U;
    size_t total = 0U;
    while (i < n_lines) {
        if (!lines[i].selected) {
            uint32_t gs = i;
            while (i < n_lines && !lines[i].selected) {
                i += 1U;
            }
            char mk[96];
            int mn = snprintf(mk, sizeof(mk), "... [L%u..%u collapsed by INFO MDL: %u lines] ...\n",
                              lines[gs].line_no, lines[i - 1U].line_no, i - gs);
            if (mn > 0) {
                size_t ml = (size_t)mn;
                if (total <= max_b && ml <= max_b - total) {
                    if (out) {
                        (void)info_buf_append(out, mk, ml);
                    }
                    total += ml;
                }
            }
            continue;
        }
        size_t ll = lines[i].len;
        bool tr = (max_b > 4U && ll + 1U > max_b);
        if (tr) {
            ll = max_b - 4U;
        }
        size_t need = ll + (tr ? 4U : 1U);
        if (total <= max_b && need <= max_b - total) {
            if (out) {
                (void)info_buf_append(out, scrub + lines[i].off, ll);
                (void)info_buf_append_str(out, tr ? "...\n" : "\n");
            }
            total += need;
            kept += 1U;
        }
        i += 1U;
    }
    if (kept_out) {
        *kept_out = kept;
    }
    if (fold_out) {
        *fold_out = (n_lines >= kept) ? (n_lines - kept) : 0U;
    }
    return total;
}

static bool try_sel(const uint8_t *scrub, dline_t *lines, uint32_t n_lines, uint32_t idx,
                    size_t cap) {
    if (idx >= n_lines || lines[idx].selected) {
        return true;
    }
    lines[idx].selected = true;
    if (render_sel(scrub, lines, n_lines, SIZE_MAX, NULL, NULL, NULL) <= cap) {
        return true;
    }
    lines[idx].selected = false;
    return false;
}

static bool qblk_cov_better(const qblk_t *a, const qblk_t *b) {
    if (a->full_hit != b->full_hit) {
        return a->full_hit;
    }
    if (a->distinct_terms != b->distinct_terms) {
        return a->distinct_terms > b->distinct_terms;
    }
    if (a->hit_lines != b->hit_lines) {
        return a->hit_lines > b->hit_lines;
    }
    return a->start_line < b->start_line;
}

static bool qblk_rank_better(const qblk_t *a, const qblk_t *b) {
    if (a->full_hit != b->full_hit) {
        return a->full_hit;
    }
    if (a->distinct_terms != b->distinct_terms) {
        return a->distinct_terms > b->distinct_terms;
    }
    if (a->mi_q12 != b->mi_q12) {
        return a->mi_q12 > b->mi_q12;
    }
    return a->start_line < b->start_line;
}

typedef struct {
    uint32_t line_idx;
    bool full_hit;
    uint32_t term_hits;
    uint64_t mi_q12;
} qline_score_t;

static bool qline_better(const qline_score_t *a, const qline_score_t *b) {
    if (a->full_hit != b->full_hit) {
        return a->full_hit;
    }
    if (a->term_hits != b->term_hits) {
        return a->term_hits > b->term_hits;
    }
    if (a->mi_q12 != b->mi_q12) {
        return a->mi_q12 > b->mi_q12;
    }
    return a->line_idx < b->line_idx;
}

static bool distill_query_select(info_host_ctx_t *ictx, const uint8_t *scrub, size_t scrub_len,
                                 dline_t *lines, uint32_t n_lines, const uint8_t *q_raw,
                                 size_t q_len, const qterms_t *qt, uint32_t ctx_l, size_t eff_b,
                                 info_distill_stats_t *st) {
    bool is_diff = false;
    for (uint32_t i = 0U; i < n_lines; ++i) {
        const uint8_t *ln = scrub + lines[i].off;
        if (is_diff_file_hdr(ln, lines[i].len) || is_diff_hunk_hdr(ln, lines[i].len)) {
            is_diff = true;
            break;
        }
    }

    uint32_t n_blk = 0U;
    uint32_t blk_cap = 64U;
    qblk_t *blks = (qblk_t *)calloc(blk_cap, sizeof(qblk_t));
    if (!blks) {
        return false;
    }
    uint32_t cur = 0U;
    while (cur < n_lines) {
        uint32_t lim = is_diff ? DISTILL_Q_HUNK_MAX : DISTILL_Q_BLK_MAX;
        uint32_t end = cur;
        if (is_diff) {
            while (end + 1U < n_lines && (end - cur + 1U) < lim) {
                const uint8_t *nl = scrub + lines[end + 1U].off;
                if (is_diff_file_hdr(nl, lines[end + 1U].len) ||
                    is_diff_hunk_hdr(nl, lines[end + 1U].len)) {
                    break;
                }
                end += 1U;
            }
        } else {
            uint32_t rem = n_lines - cur;
            end = cur + ((rem < lim) ? (rem - 1U) : (lim - 1U));
        }
        if (n_blk == blk_cap) {
            if (blk_cap > (UINT32_MAX >> 1U)) {
                free(blks);
                return false;
            }
            uint32_t ncap = blk_cap * 2U;
            if (ncap > 16777216U) {
                free(blks);
                return false;
            }
            qblk_t *nb = (qblk_t *)realloc(blks, (size_t)ncap * sizeof(qblk_t));
            if (!nb) {
                free(blks);
                return false;
            }
            blks = nb;
            blk_cap = ncap;
        }
        qblk_t *bk = &blks[n_blk++];
        memset(bk, 0, sizeof(*bk));
        bk->start_line = cur;
        bk->end_line = end;
        bk->best_line = cur;
        for (uint32_t i = cur; i <= end; ++i) {
            const uint8_t *ln = scrub + lines[i].off;
            size_t ll = lines[i].len;
            uint32_t lmask = 0U;
            bool lfull = false;
            for (uint32_t t = 0U; t < qt->count; ++t) {
                if (contains_ci(ln, ll, qt->terms[t], qt->lens[t])) {
                    lmask |= (UINT32_C(1) << t);
                    if (t == 0U && qt->has_full) {
                        lfull = true;
                    }
                }
            }
            if (lmask != 0U) {
                bk->term_mask |= lmask;
                bk->hit_lines += 1U;
                if (lfull) {
                    bk->full_hit = true;
                }
                uint32_t lscore = (lfull ? 1000U : 0U) + popcount_u32(lmask);
                if (lscore > bk->best_line_score) {
                    bk->best_line_score = lscore;
                    bk->best_line = i;
                }
            }
        }
        bk->distinct_terms = popcount_u32(bk->term_mask);
        cur = end + 1U;
    }

    uint32_t cands[DISTILL_Q_MAX_CANDS];
    uint32_t n_cand = 0U;
    for (uint32_t i = 0U; i < n_blk; ++i) {
        if (blks[i].term_mask == 0U) {
            continue;
        }
        if (n_cand < DISTILL_Q_MAX_CANDS) {
            cands[n_cand++] = i;
        } else {
            uint32_t worst = 0U;
            for (uint32_t j = 1U; j < n_cand; ++j) {
                if (qblk_cov_better(&blks[cands[worst]], &blks[cands[j]])) {
                    worst = j;
                }
            }
            if (qblk_cov_better(&blks[i], &blks[cands[worst]])) {
                cands[worst] = i;
            }
        }
    }
    if (n_cand == 0U) {
        st->query_matched = false;
        free(blks);
        return false;
    }
    st->query_matched = true;

    for (uint32_t a = 0U; a < n_cand; ++a) {
        uint32_t best = a;
        for (uint32_t b = a + 1U; b < n_cand; ++b) {
            if (blks[cands[b]].start_line < blks[cands[best]].start_line) {
                best = b;
            }
        }
        uint32_t tmp = cands[a];
        cands[a] = cands[best];
        cands[best] = tmp;
    }

    uint64_t q_bits = 0U;
    if (ictx && q_len > 0U) {
        (void)info_host_eval_fast(ictx, q_raw, q_len, &q_bits);
    }
    info_buf_t sc = {0};
    uint64_t srtd_mi[DISTILL_Q_MAX_CANDS];
    uint64_t max_mi = 0U;
    for (uint32_t k = 0U; k < n_cand; ++k) {
        qblk_t *bk = &blks[cands[k]];
        size_t b_start = lines[bk->start_line].off;
        size_t b_end = lines[bk->end_line].off + lines[bk->end_line].len;
        if (b_end < scrub_len) {
            b_end += 1U;
        }
        size_t full_l = (b_end > b_start) ? (b_end - b_start) : 0U;
        size_t sl_off = b_start;
        size_t sl_len = full_l;
        if (full_l > DISTILL_SLICE_CAP) {
            size_t center = lines[bk->best_line].off + (lines[bk->best_line].len >> 1U);
            size_t half = DISTILL_SLICE_CAP >> 1U;
            if (center <= b_start + half) {
                sl_off = b_start;
            } else if (center + half >= b_end) {
                sl_off = b_end - DISTILL_SLICE_CAP;
            } else {
                sl_off = center - half;
            }
            sl_len = DISTILL_SLICE_CAP;
        }
        bk->mi_q12 = eval_query_mi(ictx, q_raw, q_len, q_bits, &sc, scrub + sl_off, sl_len,
                                   &bk->blk_bits_q12);
        srtd_mi[k] = bk->mi_q12;
        if (bk->mi_q12 > max_mi) {
            max_mi = bk->mi_q12;
        }
    }
    sort_u64(srtd_mi, n_cand);
    uint64_t med_mi = srtd_mi[n_cand >> 1U];

    info_mdl_sample_t samples[DISTILL_Q_MAX_CANDS];
    memset(samples, 0, sizeof(samples));
    for (uint32_t k = 0U; k < n_cand; ++k) {
        const qblk_t *bk = &blks[cands[k]];
        uint64_t exc = (bk->mi_q12 > med_mi) ? (bk->mi_q12 - med_mi) : 0U;
        uint64_t sig_q16 = (bk->mi_q12 > (UINT64_MAX >> 4U)) ? UINT64_MAX : (bk->mi_q12 << 4U);
        uint64_t aux_q16 = (exc > (UINT64_MAX >> 4U)) ? UINT64_MAX : (exc << 4U);
        samples[k].idx = k;
        samples[k].signal_q16 = (sig_q16 > (uint64_t)INT64_MAX) ? INT64_MAX : (int64_t)sig_q16;
        samples[k].aux_q16 = (aux_q16 > (uint64_t)INT64_MAX) ? INT64_MAX : (int64_t)aux_q16;
        samples[k].regime = (bk->full_hit || bk->distinct_terms >= qt->count) ? 2U : 1U;
    }
    info_mdl_spec_t spec;
    memset(&spec, 0, sizeof(spec));
    info_distill_mdl_spec(samples, n_cand, UINT64_C(12) << 12U, UINT64_C(0), &spec);
    st->mdl_events = spec.num_events;
    st->regime_switches = spec.regime_switches;
    st->mdl_gain_bits_q12 = spec.mdl_gain_bits_q12;
    st->spec_merkle = spec.spec_merkle;
    st->query_mi_bits_q12 = max_mi;

    for (uint32_t a = 0U; a < n_cand; ++a) {
        uint32_t best = a;
        for (uint32_t b = a + 1U; b < n_cand; ++b) {
            if (qblk_rank_better(&blks[cands[b]], &blks[cands[best]])) {
                best = b;
            }
        }
        uint32_t tmp = cands[a];
        cands[a] = cands[best];
        cands[best] = tmp;
    }
    uint32_t n_top = (n_cand < DISTILL_TOP_EVENTS) ? n_cand : DISTILL_TOP_EVENTS;
    size_t anom_cap = (eff_b * 80U) / 100U;
    if (anom_cap == 0U) {
        anom_cap = eff_b;
    }
    uint32_t top_pk = blks[cands[0]].best_line;
    uint64_t top_line_mi = blks[cands[0]].mi_q12;
    bool set_spike = false;

    qline_score_t top_lines[DISTILL_TOP_EVENTS][DISTILL_MAX_PEAKS];
    uint32_t n_top_lines[DISTILL_TOP_EVENTS];
    memset(n_top_lines, 0, sizeof(n_top_lines));
    for (uint32_t t = 0U; t < n_top; ++t) {
        const qblk_t *bk = &blks[cands[t]];
        uint32_t span = bk->end_line - bk->start_line + 1U;
        qline_score_t *ls = (qline_score_t *)calloc(span, sizeof(qline_score_t));
        if (!ls) {
            info_buf_free(&sc);
            free(blks);
            return false;
        }
        for (uint32_t i = 0U; i < span; ++i) {
            uint32_t li = bk->start_line + i;
            const uint8_t *ln = scrub + lines[li].off;
            size_t ll = lines[li].len;
            uint32_t lmask = 0U;
            bool lfull = false;
            for (uint32_t qi = 0U; qi < qt->count; ++qi) {
                if (contains_ci(ln, ll, qt->terms[qi], qt->lens[qi])) {
                    lmask |= (UINT32_C(1) << qi);
                    if (qi == 0U && qt->has_full) {
                        lfull = true;
                    }
                }
            }
            size_t sl = (ll > DISTILL_SLICE_CAP) ? DISTILL_SLICE_CAP : ll;
            ls[i].line_idx = li;
            ls[i].full_hit = lfull;
            ls[i].term_hits = popcount_u32(lmask);
            ls[i].mi_q12 = (lmask != 0U || sl > 0U)
                               ? eval_query_mi(ictx, q_raw, q_len, q_bits, &sc, ln, sl, NULL)
                               : 0U;
        }
        uint32_t keep = (span < DISTILL_MAX_PEAKS) ? span : DISTILL_MAX_PEAKS;
        for (uint32_t a = 0U; a < keep; ++a) {
            uint32_t best = a;
            for (uint32_t b = a + 1U; b < span; ++b) {
                if (qline_better(&ls[b], &ls[best])) {
                    best = b;
                }
            }
            qline_score_t tmp = ls[a];
            ls[a] = ls[best];
            ls[best] = tmp;
            top_lines[t][n_top_lines[t]++] = ls[a];
        }
        free(ls);
        if (!set_spike && n_top_lines[t] > 0U) {
            top_pk = top_lines[t][0].line_idx;
            top_line_mi = top_lines[t][0].mi_q12;
            set_spike = true;
        }
    }
    info_buf_free(&sc);
    free(blks);

    st->spike_line = lines[top_pk].line_no;
    st->max_surprise_q12 = (top_line_mi > 0U) ? top_line_mi : max_mi;

    for (uint32_t t = 0U; t < n_top; ++t) {
        if (n_top_lines[t] == 0U) {
            continue;
        }
        uint32_t pk = top_lines[t][0].line_idx;
        if (!try_sel(scrub, lines, n_lines, pk, (t == 0U) ? eff_b : anom_cap) && t == 0U &&
            eff_b > 4U) {
            lines[pk].selected = true;
        }
        uint32_t back = (pk > DISTILL_Q_HDR_BACK) ? (pk - DISTILL_Q_HDR_BACK) : 0U;
        if (is_diff) {
            bool got_hunk = false;
            bool got_file = false;
            for (uint32_t h = pk; h > back && (!got_hunk || !got_file);) {
                h -= 1U;
                const uint8_t *hl = scrub + lines[h].off;
                if (!got_hunk && is_diff_hunk_hdr(hl, lines[h].len)) {
                    (void)try_sel(scrub, lines, n_lines, h, (t == 0U) ? eff_b : anom_cap);
                    got_hunk = true;
                }
                if (!got_file && is_diff_file_hdr(hl, lines[h].len)) {
                    (void)try_sel(scrub, lines, n_lines, h, (t == 0U) ? eff_b : anom_cap);
                    got_file = true;
                }
            }
        } else {
            for (uint32_t h = pk; h > back;) {
                h -= 1U;
                if (is_hdr_line(scrub + lines[h].off, lines[h].len)) {
                    (void)try_sel(scrub, lines, n_lines, h, (t == 0U) ? eff_b : anom_cap);
                    break;
                }
            }
        }
        uint32_t lo = (pk > ctx_l) ? (pk - ctx_l) : 0U;
        uint32_t hi = (ctx_l < n_lines - pk) ? (pk + ctx_l) : (n_lines - 1U);
        for (uint32_t j = lo; j <= hi; ++j) {
            (void)try_sel(scrub, lines, n_lines, j, (t == 0U) ? eff_b : anom_cap);
        }
    }
    for (uint32_t t = 0U; t < n_top; ++t) {
        for (uint32_t p = 1U; p < n_top_lines[t]; ++p) {
            if (top_lines[t][p].term_hits == 0U) {
                continue;
            }
            (void)try_sel(scrub, lines, n_lines, top_lines[t][p].line_idx, eff_b);
        }
    }
    (void)try_sel(scrub, lines, n_lines, 0U, eff_b);
    if (n_lines >= 2U) {
        (void)try_sel(scrub, lines, n_lines, n_lines - 1U, eff_b);
    }
    return true;
}

void info_distill__finish_bpb(info_host_ctx_t *ictx, const info_buf_t *scrub,
                              const info_buf_t *text_out, info_distill_stats_t *st) {
    st->out_bytes = text_out->len;
    if (ictx) {
        size_t rlen = (scrub->len > DISTILL_BPB_CAP) ? DISTILL_BPB_CAP : scrub->len;
        uint64_t rbits = 0U;
        uint64_t obits = 0U;
        if (rlen > 0U) {
            (void)info_host_eval_window(ictx, NULL, 0U, scrub->data, rlen, &rbits, NULL, NULL);
            st->raw_bpb_q12 = rbits / (uint64_t)rlen;
        }
        if (text_out->len > 0U) {
            (void)info_host_eval_window(ictx, NULL, 0U, text_out->data, text_out->len, &obits, NULL,
                                        NULL);
            st->out_bpb_q12 = obits / (uint64_t)text_out->len;
        }
    }
}

bool info_distill__core(info_host_ctx_t *ictx, const uint8_t *raw, size_t raw_len,
                        const info_distill_cfg_t *cfg, bool defer_footer_if_distilled,
                        info_buf_t *text_out, info_buf_t *scrub_out, size_t *max_b_out,
                        info_distill_stats_t *stats_out) {
    if (!text_out) {
        return false;
    }
    text_out->len = 0U;
    if (text_out->data) {
        text_out->data[0] = '\0';
    }
    info_distill_stats_t st;
    memset(&st, 0, sizeof(st));
    st.raw_bytes = raw_len;

    size_t max_b = (cfg && cfg->max_out_bytes > 0U) ? cfg->max_out_bytes : DISTILL_DEF_BUDGET;
    if (max_b_out) {
        *max_b_out = max_b;
    }
    uint32_t ctx_l = (cfg && cfg->context_lines > 0U) ? cfg->context_lines : DISTILL_DEF_CTX;
    if (ctx_l > DISTILL_MAX_CTX) {
        ctx_l = DISTILL_MAX_CTX;
    }
    bool emit_ftr = cfg ? cfg->emit_footer : true;
    qterms_t qt;
    size_t q_raw_len = 0U;
    const uint8_t *q_raw = (cfg && cfg->query && cfg->query[0] != '\0')
                               ? parse_query_terms(cfg->query, &qt, &q_raw_len)
                               : NULL;
    if (q_raw && qt.count > 0U) {
        st.query_used = true;
    }

    if (raw == NULL && raw_len > 0U) {
        return false;
    }
    if (raw_len == 0U) {
        if (!info_buf_reserve(text_out, 0U)) {
            return false;
        }
        if (stats_out) {
            *stats_out = st;
        }
        return true;
    }

    info_buf_t scrub = {0};
    if (!scrub_ansi_cr(raw, raw_len, &scrub)) {
        info_buf_free(&scrub);
        return false;
    }
    st.scrubbed_bytes = scrub.len;
    dline_t *lines = NULL;
    uint32_t n_lines = 0U;
    if (!index_lines(scrub.data, scrub.len, &lines, &n_lines)) {
        info_buf_free(&scrub);
        return false;
    }
    st.raw_lines = n_lines;

    if (scrub.len <= max_b) {
        bool ok = info_buf_append(text_out, scrub.data, scrub.len);
        st.out_bytes = text_out->len;
        st.kept_lines = n_lines;
        if (st.query_used) {
            for (uint32_t t = 0U; t < qt.count; ++t) {
                if (contains_ci(scrub.data, scrub.len, qt.terms[t], qt.lens[t])) {
                    st.query_matched = true;
                    break;
                }
            }
        }
        if (ok && ictx && scrub.len > 0U) {
            uint64_t bq = 0U;
            uint64_t sq = 0U;
            uint64_t so = 0U;
            (void)info_host_eval_window(ictx, NULL, 0U, scrub.data, scrub.len, &bq, &sq, &so);
            st.raw_bpb_q12 = st.out_bpb_q12 = bq / (uint64_t)scrub.len;
            st.max_surprise_q12 = sq;
            if (lines && n_lines > 0U) {
                st.spike_line = lines[0].line_no;
            }
        }
        free(lines);
        info_buf_free(&scrub);
        if (stats_out) {
            *stats_out = st;
        }
        return ok;
    }
    if (!lines || n_lines == 0U) {
        free(lines);
        info_buf_free(&scrub);
        return false;
    }

    size_t ftr_res = (emit_ftr && max_b > DISTILL_FTR_RESERVE + 64U) ? DISTILL_FTR_RESERVE : 0U;
    size_t eff_b = (max_b > ftr_res) ? (max_b - ftr_res) : max_b;
    bool q_selected =
        st.query_used && distill_query_select(ictx, scrub.data, scrub.len, lines, n_lines, q_raw,
                                              q_raw_len, &qt, ctx_l, eff_b, &st);

    if (!q_selected) {
        dbg_pair_t bgp;
        memset(&bgp, 0, sizeof(bgp));
        bgp.mid = n_lines >> 1U;
        info_buf_t sc = {0};
        if (bgp.mid > 0U) {
            build_bg_range(scrub.data, lines, 0U, bgp.mid, &bgp.lo);
            build_bg_range(scrub.data, lines, bgp.mid, n_lines, &bgp.hi);
            if (ictx && bgp.lo.len > 0U) {
                (void)info_host_eval_fast(ictx, bgp.lo.data, bgp.lo.len, &bgp.lo_bits);
            }
            if (ictx && bgp.hi.len > 0U) {
                (void)info_host_eval_fast(ictx, bgp.hi.data, bgp.hi.len, &bgp.hi_bits);
            }
        }

        uint32_t m = (n_lines < DISTILL_CHUNK_MAX) ? n_lines : DISTILL_CHUNK_MAX;
        if (m < 1U) {
            m = 1U;
        }
        dchunk_t chunks[DISTILL_CHUNK_MAX];
        uint64_t srtd[DISTILL_CHUNK_MAX];
        memset(chunks, 0, sizeof(chunks));
        for (uint32_t k = 0U; k < m; ++k) {
            uint32_t ca = (uint32_t)(((uint64_t)k * (uint64_t)n_lines) / (uint64_t)m);
            uint32_t cbe = (uint32_t)(((uint64_t)(k + 1U) * (uint64_t)n_lines) / (uint64_t)m);
            if (cbe <= ca) {
                cbe = (ca < n_lines) ? (ca + 1U) : n_lines;
            }
            uint32_t cb = (cbe > ca) ? (cbe - 1U) : ca;
            chunks[k].start_line = ca;
            chunks[k].end_line = cb;
            uint64_t cbpb_q16 =
                chunk_max_bpb_q16(ictx, scrub.data, scrub.len, lines, n_lines, &bgp, &sc, ca, cb);
            uint64_t score_q16 = cbpb_q16;
            if (n_lines <= 512U) {
                uint64_t cbg_bits = 0U;
                const info_buf_t *cbg = dbg_pick(&bgp, ca + ((cb - ca) >> 1U), &cbg_bits);
                uint64_t cbg_bpb_q16 = bpb_q16(cbg_bits, cbg->len);
                uint64_t chunk_exc_q16 = (cbpb_q16 > cbg_bpb_q16) ? (cbpb_q16 - cbg_bpb_q16) : 0U;
                uint64_t max_line_exc_q16 = 0U;
                for (uint32_t li = ca; li <= cb; ++li) {
                    size_t ll = lines[li].len;
                    if (ll < 24U) {
                        continue;
                    }
                    size_t sl = (ll > DISTILL_SLICE_CAP) ? DISTILL_SLICE_CAP : ll;
                    uint64_t bg_bits = 0U;
                    const info_buf_t *bg = dbg_pick(&bgp, li, &bg_bits);
                    uint64_t bg_bpb_q16 = bpb_q16(bg_bits, bg->len);
                    uint64_t lbits =
                        eval_cond(ictx, bg, bg_bits, &sc, scrub.data + lines[li].off, sl);
                    uint64_t lbpb_q16 = bpb_q16(lbits, sl);
                    uint64_t line_exc_q16 = (lbpb_q16 > bg_bpb_q16) ? (lbpb_q16 - bg_bpb_q16) : 0U;
                    if (line_exc_q16 > max_line_exc_q16) {
                        max_line_exc_q16 = line_exc_q16;
                    }
                }
                score_q16 = (max_line_exc_q16 > chunk_exc_q16) ? max_line_exc_q16 : chunk_exc_q16;
            }
            chunks[k].cond_bpb_q16 = score_q16;
            srtd[k] = score_q16;
        }
        sort_u64(srtd, m);
        uint64_t med_q16 = srtd[m >> 1U];

        info_mdl_sample_t samples[DISTILL_CHUNK_MAX];
        memset(samples, 0, sizeof(samples));
        for (uint32_t k = 0U; k < m; ++k) {
            uint64_t exc =
                (chunks[k].cond_bpb_q16 > med_q16) ? (chunks[k].cond_bpb_q16 - med_q16) : 0U;
            samples[k].idx = k;
            samples[k].signal_q16 = (chunks[k].cond_bpb_q16 > (uint64_t)INT64_MAX)
                                        ? INT64_MAX
                                        : (int64_t)chunks[k].cond_bpb_q16;
            samples[k].aux_q16 = (exc > (uint64_t)INT64_MAX) ? INT64_MAX : (int64_t)exc;
            samples[k].regime = (exc > 24576U) ? 2U : ((exc > 8192U) ? 1U : 0U);
        }
        info_mdl_spec_t spec;
        memset(&spec, 0, sizeof(spec));
        info_distill_mdl_spec(samples, m, UINT64_C(12) << 12U, UINT64_C(0), &spec);
        st.mdl_events = spec.num_events;
        st.regime_switches = spec.regime_switches;
        st.mdl_gain_bits_q12 = spec.mdl_gain_bits_q12;
        st.spec_merkle = spec.spec_merkle;

        uint32_t ev_ord[INFO_MDL_SPEC_MAX_EVENTS];
        for (uint32_t e = 0U; e < spec.num_events; ++e) {
            ev_ord[e] = e;
        }
        for (uint32_t a = 0U; a < spec.num_events; ++a) {
            uint32_t best = a;
            for (uint32_t b = a + 1U; b < spec.num_events; ++b) {
                if (ev_better(&spec.events[ev_ord[b]], &spec.events[ev_ord[best]])) {
                    best = b;
                }
            }
            uint32_t tmp = ev_ord[a];
            ev_ord[a] = ev_ord[best];
            ev_ord[best] = tmp;
        }
        uint32_t n_take =
            (spec.num_events < DISTILL_TOP_EVENTS) ? spec.num_events : DISTILL_TOP_EVENTS;
        dhot_t hots[DISTILL_TOP_EVENTS];
        uint32_t n_hots = 0U;
        for (uint32_t t = 0U; t < n_take; ++t) {
            const info_mdl_event_t *ev = &spec.events[ev_ord[t]];
            if (ev->start_idx < m && ev->end_idx < m &&
                zoom_event(ictx, scrub.data, scrub.len, lines, n_lines, &bgp, &sc,
                           chunks[ev->start_idx].start_line, chunks[ev->end_idx].end_line,
                           &hots[n_hots])) {
                n_hots += 1U;
            }
        }
        dbg_pair_free(&bgp);
        info_buf_free(&sc);

        size_t anom_cap = (eff_b * 70U) / 100U;
        if (anom_cap == 0U) {
            anom_cap = eff_b;
        }

        if (n_hots > 0U && hots[0].n_peaks > 0U) {
            st.spike_line = lines[hots[0].peaks[0]].line_no;
            st.max_surprise_q12 = hots[0].peak_cond_bits_q12;
        }
        for (uint32_t h = 0U; h < n_hots; ++h) {
            uint32_t pk = hots[h].peaks[0];
            if (!try_sel(scrub.data, lines, n_lines, pk, (h == 0U) ? eff_b : anom_cap) && h == 0U &&
                eff_b > 4U) {
                lines[pk].selected = true;
            }
        }
        for (uint32_t h = 0U; h < n_hots; ++h) {
            for (uint32_t p = 1U; p < hots[h].n_peaks; ++p) {
                (void)try_sel(scrub.data, lines, n_lines, hots[h].peaks[p], anom_cap);
            }
            uint32_t pk = hots[h].peaks[0];
            uint32_t lo = (pk > ctx_l) ? (pk - ctx_l) : 0U;
            uint32_t hi = (ctx_l < n_lines - pk) ? (pk + ctx_l) : (n_lines - 1U);
            for (uint32_t j = lo; j <= hi; ++j) {
                (void)try_sel(scrub.data, lines, n_lines, j, anom_cap);
            }
            if (hots[h].has_header) {
                (void)try_sel(scrub.data, lines, n_lines, hots[h].header_line, anom_cap);
            }
        }
        (void)try_sel(scrub.data, lines, n_lines, 0U, eff_b);
        if (n_lines >= 2U) {
            (void)try_sel(scrub.data, lines, n_lines, n_lines - 1U, eff_b);
        }
        if (n_lines >= 3U) {
            (void)try_sel(scrub.data, lines, n_lines, n_lines - 2U, eff_b);
        }
        for (uint32_t h = 0U; h < n_hots; ++h) {
            for (uint32_t p = 1U; p < hots[h].n_peaks; ++p) {
                (void)try_sel(scrub.data, lines, n_lines, hots[h].peaks[p], eff_b);
            }
        }
    }

    for (uint32_t i = 1U; i + 1U < n_lines;) {
        if (!lines[i].selected && lines[i - 1U].selected) {
            uint32_t gs = i;
            while (i < n_lines && !lines[i].selected) {
                i += 1U;
            }
            if (i < n_lines && lines[i].selected && (i - gs) <= 3U) {
                for (uint32_t k = gs; k < i; ++k) {
                    (void)try_sel(scrub.data, lines, n_lines, k, eff_b);
                }
            }
            continue;
        }
        i += 1U;
    }

    (void)render_sel(scrub.data, lines, n_lines, eff_b, text_out, &st.kept_lines, &st.folded_lines);
    st.was_distilled = true;
    free(lines);

    if (!defer_footer_if_distilled) {
        if (emit_ftr) {
            char ftr[128];
            int fn = snprintf(ftr, sizeof(ftr), "[distilled %zu->%zuB | %u/%u lines]\n",
                              st.raw_bytes, text_out->len, st.kept_lines, st.raw_lines);
            if (fn > 0 && (size_t)fn <= max_b && text_out->len <= max_b - (size_t)fn) {
                (void)info_buf_append(text_out, ftr, (size_t)fn);
            }
        }
        info_distill__finish_bpb(ictx, &scrub, text_out, &st);
    }

    if (scrub_out) {
        *scrub_out = scrub;
    } else {
        info_buf_free(&scrub);
    }
    if (stats_out) {
        *stats_out = st;
    }
    return true;
}

bool info_distill_buffer(info_host_ctx_t *ictx, const uint8_t *raw, size_t raw_len,
                         const info_distill_cfg_t *cfg, info_buf_t *text_out,
                         info_distill_stats_t *stats_out) {
    return info_distill__core(ictx, raw, raw_len, cfg, false, text_out, NULL, NULL, stats_out);
}
