/* SPDX-License-Identifier: MIT */
#ifndef INFO_DISTILL_INTERNAL_H
#define INFO_DISTILL_INTERNAL_H

#include "info_distill.h"

bool info_distill__core(info_host_ctx_t *ictx, const uint8_t *raw, size_t raw_len,
                        const info_distill_cfg_t *cfg, bool defer_footer_if_distilled,
                        info_buf_t *text_out, info_buf_t *scrub_out, size_t *max_b_out,
                        info_distill_stats_t *stats_out);

void info_distill__finish_bpb(info_host_ctx_t *ictx, const info_buf_t *scrub,
                              const info_buf_t *text_out, info_distill_stats_t *st);

#endif /* INFO_DISTILL_INTERNAL_H */
