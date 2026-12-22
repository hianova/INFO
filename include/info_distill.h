/* SPDX-License-Identifier: MIT */
#ifndef INFO_DISTILL_H
#define INFO_DISTILL_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * INFO Context Distillation & Lossless INF1 Spill Engine (Hosted C17)
 * ============================================================================ */

/* Reusable dynamic byte buffer */
typedef struct {
    uint8_t *data;
    size_t len;
    size_t cap;
} info_buf_t;

bool info_buf_reserve(info_buf_t *b, size_t extra);
bool info_buf_append(info_buf_t *b, const void *src, size_t n);
bool info_buf_append_str(info_buf_t *b, const char *s);
bool info_buf_append_ch(info_buf_t *b, char c);
void info_buf_free(info_buf_t *b);

/* Hosted codec workspace wrapper over Ring-0 libinfo.a */
typedef struct info_host_ctx info_host_ctx_t;

info_host_ctx_t *info_host_create(void);
void info_host_free(info_host_ctx_t *ctx);
bool info_host_eval_cond(info_host_ctx_t *ctx, const uint8_t *prefix, size_t prefix_len,
                         const uint8_t *src, size_t src_len, uint64_t *cur_bits_q12,
                         uint64_t *cond_bits_q12, uint64_t *max_surprise_q12);
bool info_host_eval_window(info_host_ctx_t *ctx, const uint8_t *prefix, size_t prefix_len,
                           const uint8_t *src, size_t src_len, uint64_t *total_bits_q12,
                           uint64_t *max_surprise_q12, uint64_t *spike_offset);
bool info_host_eval_fast(info_host_ctx_t *ctx, const uint8_t *src, size_t src_len,
                         uint64_t *total_bits_q12);
bool info_host_compress_inf1(info_host_ctx_t *ctx, const uint8_t *src, size_t src_len,
                             uint8_t **out_buf, size_t *out_len);
bool info_host_decompress_inf1(info_host_ctx_t *ctx, const uint8_t *src, size_t src_len,
                               uint8_t **out_buf, size_t *out_len);

/* Distillation config, stats & gain ledger */
typedef struct {
    size_t max_out_bytes;   /* default 2048 when 0 */
    uint32_t context_lines; /* default 2 when 0 */
    const char *spill_dir;  /* optional spill directory (used by info_distill_buffer_with_spill) */
    bool emit_footer;
    const char *query; /* NULL = unconditional MDL mode */
} info_distill_cfg_t;

typedef struct {
    size_t raw_bytes;
    size_t scrubbed_bytes;
    size_t out_bytes;
    uint32_t raw_lines;
    uint32_t kept_lines;
    uint32_t folded_lines;
    uint32_t mdl_events;
    uint32_t regime_switches;
    int64_t mdl_gain_bits_q12;
    uint64_t spec_merkle;
    uint64_t raw_bpb_q12;
    uint64_t out_bpb_q12;
    uint64_t max_surprise_q12;
    uint32_t spike_line;
    bool was_distilled;
    bool spilled;
    char spill_id[17];
    size_t spill_inf1_bytes;
    bool query_used;
    bool query_matched;
    uint64_t query_mi_bits_q12;
} info_distill_stats_t;

typedef struct {
    uint64_t runs;
    uint64_t raw_bytes;
    uint64_t out_bytes;
    uint64_t raw_est_tokens;
    uint64_t out_est_tokens;
    uint64_t tokens_saved;
    uint64_t sum_raw_bpb_q12;
    uint64_t sum_out_bpb_q12;
    uint64_t sum_elapsed_us;
    uint64_t query_runs;
    uint64_t spill_runs;
    double token_saved_pct;
    double avg_raw_bpb;
    double avg_out_bpb;
    double avg_elapsed_us;
    double est_usd_saved;
} info_gain_summary_t;

/* Pure buffer distillation (zero POSIX FS / time calls; ignores spill_dir) */
bool info_distill_buffer(info_host_ctx_t *ictx, const uint8_t *raw, size_t raw_len,
                         const info_distill_cfg_t *cfg, info_buf_t *text_out,
                         info_distill_stats_t *stats_out);

/* POSIX distillation with INF1 spill persistence, drill-down, bench & gain ledger */
bool info_distill_buffer_with_spill(info_host_ctx_t *ictx, const uint8_t *raw, size_t raw_len,
                                    const info_distill_cfg_t *cfg, info_buf_t *text_out,
                                    info_distill_stats_t *stats_out);

bool info_spill_read_lines(info_host_ctx_t *ictx, const char *spill_dir, const char *spill_id,
                           uint32_t start_line, uint32_t end_line, info_buf_t *out);

bool info_distill_run_bench(info_host_ctx_t *ictx, size_t max_out_bytes, info_buf_t *json_out,
                            uint32_t *pass_count_out, uint32_t *total_count_out);

bool info_gain_record(const char *log_path, const info_distill_stats_t *st, uint64_t elapsed_us,
                      const char *label);

bool info_gain_read_summary(const char *log_path, double usd_per_mtok, info_buf_t *json_out,
                            info_gain_summary_t *out);

bool info_gain_reset(const char *log_path);

#ifdef __cplusplus
}
#endif

#endif /* INFO_DISTILL_H */
