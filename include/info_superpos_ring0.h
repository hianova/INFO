/* SPDX-License-Identifier: MIT */
#ifndef INFO_SUPERPOS_RING0_H
#define INFO_SUPERPOS_RING0_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "info_unitary_ring0.h"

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
#define INFO_BASIS_COMB_FLAG   UINT8_C(0x04)

/* Combinatorial rank bijection over N = 64 (zero heap, zero div) */
uint32_t info_comb64_rank_bytes(uint32_t m);
bool info_comb64_rank(uint64_t mask, uint32_t *out_m, uint64_t *out_rank, uint32_t *out_rank_bytes);
bool info_comb64_unrank(uint32_t m, uint64_t rank, uint64_t *out_mask);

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
    uint32_t blocks_comb;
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

/* --- 4. Seeded FWHT-OMP Signed-Superposition Residual Codebook ("ISC1") --- */

#define INFO_ISC1_MAGIC        UINT32_C(0x31435349) /* "ISC1" LE */
#define INFO_ISC1_HEADER_BYTES 20U
#define INFO_ISC1_BLOCK_N      64U
#define INFO_ISC1_MAX_STAGES   8U
#define INFO_ISC1_MAX_LOG2_M   4U

typedef struct {
    uint32_t n_blocks;
    uint32_t raw_bytes;
    uint32_t encoded_bytes;
    uint32_t active_stages; /* total non-zero-gain (block, stage) updates */
    uint64_t raw_energy_l2;
    uint64_t resid_energy_l2;
    bool energy_monotone_ok;
} info_codebook_stats_t;

size_t info_codebook_encode(const int16_t *samples, size_t n_samples, uint64_t seed,
                            uint32_t n_stages, uint32_t log2_m, uint8_t *dst, size_t dst_cap,
                            info_codebook_stats_t *out_stats);
size_t info_codebook_decode(const uint8_t *src, size_t src_len, int16_t *dst,
                            size_t dst_cap_samples);

/* --- 5. Zero-BLR Superposed Routed Execution Engine (info_sroute_vm_*) --- */

typedef struct {
    int64_t reg[8];
    uint32_t steps;
    uint32_t terminal_key;
    uint32_t patches_applied;
    bool halted;
} info_sroute_vm_state_t;

bool info_sroute_patch_add(info_sframe_t *sf, uint32_t key, int32_t delta_next_hop,
                           int64_t delta_payload);
bool info_sroute_vm_run(info_sframe_t *sf, uint32_t start_key, uint32_t max_steps,
                        bool fault_tolerant, info_sroute_vm_state_t *st);

/* --- 6. Exact-Invertible 3-Shear Integer Lifting Givens (info_lift_*) --- */

typedef struct {
    uint8_t i;
    uint8_t j;
    int16_t a_q12;
    int16_t b_q12;
} info_lift_op_t;

bool info_lift_apply_fwd(int32_t *vec, uint32_t n, const info_lift_op_t *ops, uint32_t n_ops);
bool info_lift_apply_inv(int32_t *vec, uint32_t n, const info_lift_op_t *ops, uint32_t n_ops);

#ifdef __cplusplus
}
#endif

#endif /* INFO_SUPERPOS_RING0_H */
