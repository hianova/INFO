/* SPDX-License-Identifier: MIT */
#ifndef INFO_SUPERPOS_ML_RING0_H
#define INFO_SUPERPOS_ML_RING0_H

#include "flow_unitary_ring0.h"

#ifdef __cplusplus
extern "C" {
#endif

#define INFO_SUPERPOS_MAX_LOG2_N  6U
#define INFO_SUPERPOS_MAX_N       64U
#define INFO_SUPERPOS_BUS_LOG2_N  4U
#define INFO_SUPERPOS_BUS_N       16U
#define INFO_SUPERPOS_MAX_EXPERTS 15U

typedef struct {
    uint32_t n;
    uint32_t k_budget;
    uint32_t k_active;
    uint32_t comb_bits_ceil;
    uint64_t e_in_l2;
    uint64_t e_spec_l2;
    uint64_t e_kept_l2;
    uint64_t e_dropped_l2;
    bool parseval_exact_ok;
} info_superpos_layer_stats_t;

typedef struct {
    uint32_t bus_n;
    uint32_t active_experts;
    uint32_t exact_matches;
    int64_t max_abs_crosstalk;
    uint64_t bus_l2;
    uint64_t payload_l2;
    bool parseval_ok;
} info_superpos_moe_stats_t;

/* Exact ceil(log2(C(n, k))) for n <= 64 via Pascal additions (zero division). */
bool info_superpos_comb_bits_ceil(uint32_t n, uint32_t k, uint32_t *out_bits);

/* Evaluate signed-diagonal + FWHT + Top-k spectral gate + inverse FWHT layer. */
bool info_superpos_layer_eval_ring0(const int64_t *x_in, const int8_t *diag1_sign,
                                    const int8_t *diag2_sign, uint32_t log2_n, uint32_t k_budget,
                                    int64_t *y_out, info_superpos_layer_stats_t *out_stats);

/* Multiplex up to 15 expert payloads onto a 16-lane Walsh orthogonal interference bus. */
bool info_superpos_moe_mux_ring0(const int64_t payloads[INFO_SUPERPOS_MAX_EXPERTS],
                                 uint32_t active_mask, int64_t bus_out[INFO_SUPERPOS_BUS_N],
                                 info_superpos_moe_stats_t *out_stats);

/* Orthogonal projection readout of one expert payload from the 16-lane Walsh bus. */
bool info_superpos_moe_demux_ring0(const int64_t bus_in[INFO_SUPERPOS_BUS_N], uint32_t expert_id,
                                   int64_t *out_payload);

/* --- Non-Clifford Magic-Bit & Neuralese Firewall Regime Probe --- */

#define INFO_MAGIC_B4_TRUE           UINT32_C(2)
#define INFO_MAGIC_B4_TOP            UINT32_C(3)

#define INFO_MAGIC_REGIME_CLIFFORD   UINT32_C(0)
#define INFO_MAGIC_REGIME_NONLINEAR  UINT32_C(1)
#define INFO_MAGIC_REGIME_STEGO_VETO UINT32_C(2)

typedef struct {
    uint32_t regime;
    uint32_t b4_state;
    uint32_t cause_mask;
    uint32_t stego_headroom_q16;
    uint64_t total_l2;
    uint64_t clifford_l2;
    uint64_t magic_resid_l2;
    bool non_clifford_active;
} info_magic_probe_verdict_t;

bool info_superpos_magic_probe_ring0(const int64_t *y_actual, const int64_t *y_clifford_lin,
                                     uint32_t n, uint32_t compressed_bits_q16,
                                     uint32_t task_bit_budget_q16, uint32_t orth_null_energy_q16,
                                     uint32_t tau_orth_q16, uint32_t magic_thresh_num,
                                     uint32_t magic_thresh_den,
                                     info_magic_probe_verdict_t *out_verdict);

/* Freestanding Ring-0 self-test suite (returns 0 on PASS). */
int info_superpos_ml_ring0_selftest(void);

#ifdef __cplusplus
}
#endif

#endif /* INFO_SUPERPOS_ML_RING0_H */
