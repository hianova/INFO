/* SPDX-License-Identifier: MIT */
#ifndef INFO_SUPERPOS_RING0_H
#define INFO_SUPERPOS_RING0_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "flow_unitary_ring0.h"

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * INFO_SUPERPOS_RING0 — Freestanding Information-Theoretic Superposition Storage
 * ============================================================================
 * Unifies:
 *   1. Superposed Interference Frame Store (`info_sframe_t` over Z[i] + Walsh)
 *   2. Dual-Basis Unitary MDL Lossless Codec (`"ISP1"` over Time/Walsh/Z[i]-V/Raw)
 *   3. Holographic `AME(4,6)` `[[3, 1, 2]]_6` Eisenstein Z[omega] Erasure Storage
 *
 * Zero libc, zero heap, zero floats, zero udiv/sdiv/blr/SIMD, zero NSW UB.
 * ============================================================================ */

/* --- 1. Superposed Interference Frame Store --- */

#define INFO_SFRAME_MAX_N 64U

typedef struct {
    uint32_t log2_n;
    uint32_t n;
    flow_gint_t slots[INFO_SFRAME_MAX_N];
} info_sframe_t;

bool info_sframe_init(info_sframe_t *sf, uint32_t log2_n);
bool info_sframe_superpose(info_sframe_t *sf, uint32_t key, flow_gint_t val);
bool info_sframe_project(const info_sframe_t *sf, uint32_t key, flow_gint_t *out_val);
bool info_sframe_project_nearest(const info_sframe_t *sf, uint32_t key, flow_gint_t *out_val,
                                 int64_t *out_max_rem);
bool info_sframe_erase_slot(info_sframe_t *sf, uint32_t slot_idx);
bool info_sframe_parseval_verify(const info_sframe_t *sf, uint64_t *out_time_e_lo,
                                 uint64_t *out_freq_e_lo);

/* Routable Superposed Interference Index (pointer next_hop + payload mux in Z[i]) */
typedef struct {
    uint32_t terminal_key;
    int64_t payload;
    uint32_t hops;
    bool terminated;
} info_sroute_res_t;

bool info_sroute_bind(info_sframe_t *sf, uint32_t key, uint32_t next_hop, int64_t payload);
bool info_sroute_hop(const info_sframe_t *sf, uint32_t start_key, uint32_t max_hops,
                     bool fault_tolerant, info_sroute_res_t *out);

/* --- 2. Dual-Basis Unitary MDL Lossless Codec ("ISP1") --- */

#define INFO_ISP1_MAGIC        UINT32_C(0x31505349) /* "ISP1" LE */
#define INFO_ISP1_HEADER_BYTES 12U
#define INFO_ISP1_BLOCK_N      64U

#define INFO_BASIS_TIME        0U
#define INFO_BASIS_WALSH       1U
#define INFO_BASIS_GINT_V      2U
#define INFO_BASIS_RAW         3U

typedef struct {
    uint32_t n_blocks;
    uint32_t raw_bytes;
    uint32_t time_bytes;
    uint32_t walsh_bytes;
    uint32_t gint_bytes;
    uint32_t encoded_bytes;
    uint32_t blocks_time;
    uint32_t blocks_walsh;
    uint32_t blocks_gint;
    uint32_t blocks_raw;
} info_dualbasis_stats_t;

size_t info_dualbasis_encode(const int16_t *samples, size_t n_samples, uint8_t *dst, size_t dst_cap,
                             info_dualbasis_stats_t *out_stats);
size_t info_dualbasis_decode(const uint8_t *src, size_t src_len, int16_t *dst,
                             size_t dst_cap_samples);

/* --- 3. Holographic AME(4,6) [[3, 1, 2]]_6 Perfect-Tensor Erasure Storage --- */

#define INFO_HOLO_SHARD_B 0U
#define INFO_HOLO_SHARD_G 1U
#define INFO_HOLO_SHARD_H 2U

typedef struct {
    flow_eint_t psi[216];
} info_holo_ame46_t;

bool info_holo_ame46_encode(const flow_eint_t logical[6], info_holo_ame46_t *out_store);
bool info_holo_ame46_check_zero_leakage(const info_holo_ame46_t *store, uint32_t shard_id,
                                        uint64_t *out_diag_norm);
bool info_holo_ame46_recover_2of3(const info_holo_ame46_t *store, uint32_t erased_shard,
                                  uint32_t env_slice, flow_eint_t out_logical[6]);
bool info_holo_ame46_partial_trace_2of3(const info_holo_ame46_t *store, uint32_t erased_shard,
                                        flow_eint_t out_rho_surv[1296]);
bool info_holo_ame46_recover_from_rho(const flow_eint_t rho_surv[1296], uint32_t erased_shard,
                                      flow_eint_t out_logical_rho[36]);

#ifdef __cplusplus
}
#endif

#endif /* INFO_SUPERPOS_RING0_H */
