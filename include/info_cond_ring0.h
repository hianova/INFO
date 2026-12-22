/* SPDX-License-Identifier: MIT */
#ifndef INFO_COND_RING0_H
#define INFO_COND_RING0_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * INFO Conditional Sheaf Context Hash & Causal Shortlist (Ring-0 Pure-GPR)
 * ============================================================================
 * Zero libc, zero heap, zero FPU/SIMD, zero hardware div, zero jump tables.
 * ============================================================================ */

#define INFO_COND_MAX_SYMS      UINT32_C(8192)
#define INFO_COND_TRI_SIZE      UINT32_C(4096)
#define INFO_COND_BI_SIZE       UINT32_C(4096)
#define INFO_COND_SKEL_LRU_SIZE UINT32_C(512)
#define INFO_COND_SHORTLIST_MAX UINT32_C(16)

typedef struct {
    uint32_t tri_last[INFO_COND_TRI_SIZE];
    uint32_t bi_last[INFO_COND_BI_SIZE];
    uint32_t skel_lru[INFO_COND_SKEL_LRU_SIZE][4];
    uint32_t bi_lru[INFO_COND_MAX_SYMS][4];
    uint32_t g_mtf[INFO_COND_MAX_SYMS];
    uint32_t seen_mark[INFO_COND_MAX_SYMS];
    uint32_t mark_gen;
} info_cond_ws_t;

uint32_t info_skel_ctx_hash(const uint8_t *skel, size_t skel_len, size_t pos);

void info_cond_ws_reset(info_cond_ws_t *cws);

void info_cond_build_shortlist(info_cond_ws_t *cws, uint32_t ctx, uint32_t prev2, uint32_t prev1,
                               uint32_t num_seen, uint32_t short_ids[INFO_COND_SHORTLIST_MAX],
                               uint32_t *out_n);

void info_cond_update_state(info_cond_ws_t *cws, uint32_t ctx, uint32_t prev2, uint32_t prev1,
                            uint32_t id, uint32_t num_seen_before, bool is_new);

#ifdef __cplusplus
}
#endif

#endif /* INFO_COND_RING0_H */
