/* SPDX-License-Identifier: MIT */
#include "info_superpos_ml_ring0.h"

static uint64_t info_ml_abs_u64(int64_t v) {
    return (v < 0) ? (UINT64_C(0) - (uint64_t)v) : (uint64_t)v;
}

static int64_t info_ml_div_pow2_trunc_i64(int64_t v, uint32_t shift) {
    if (shift >= 63U) {
        return 0;
    }
    uint64_t mag = info_ml_abs_u64(v);
    for (uint32_t s = 0U; s < shift; s++) {
        mag >>= 1U;
    }
    if (v < 0) {
        return (int64_t)(UINT64_C(0) - mag);
    }
    return (int64_t)mag;
}

static bool info_ml_fwht_dispatch_i64(int64_t *vec, uint32_t log2_n) {
    if (log2_n == 1U)
        return flow_fwht_i64(vec, 1U);
    if (log2_n == 2U)
        return flow_fwht_i64(vec, 2U);
    if (log2_n == 3U)
        return flow_fwht_i64(vec, 3U);
    if (log2_n == 4U)
        return flow_fwht_i64(vec, 4U);
    if (log2_n == 5U)
        return flow_fwht_i64(vec, 5U);
    if (log2_n == 6U)
        return flow_fwht_i64(vec, 6U);
    return false;
}

static bool info_ml_div_pow2_dispatch_i64(int64_t v, uint32_t log2_n, int64_t *out) {
    if (log2_n == 1U)
        return flow_div_pow2_exact_i64(v, 1U, out);
    if (log2_n == 2U)
        return flow_div_pow2_exact_i64(v, 2U, out);
    if (log2_n == 3U)
        return flow_div_pow2_exact_i64(v, 3U, out);
    if (log2_n == 4U)
        return flow_div_pow2_exact_i64(v, 4U, out);
    if (log2_n == 5U)
        return flow_div_pow2_exact_i64(v, 5U, out);
    if (log2_n == 6U)
        return flow_div_pow2_exact_i64(v, 6U, out);
    return false;
}

static int64_t info_ml_apply_sign_i64(int64_t x, int8_t s) {
    return (s < 0) ? flow_u_neg_i64(x) : x;
}

static void info_ml_clear_stats_layer(info_superpos_layer_stats_t *st) {
    st->n = 0U;
    st->k_budget = 0U;
    st->k_active = 0U;
    st->comb_bits_ceil = 0U;
    st->e_in_l2 = 0U;
    st->e_spec_l2 = 0U;
    st->e_kept_l2 = 0U;
    st->e_dropped_l2 = 0U;
    st->parseval_exact_ok = false;
}

static void info_ml_clear_stats_moe(info_superpos_moe_stats_t *st) {
    st->bus_n = 0U;
    st->active_experts = 0U;
    st->exact_matches = 0U;
    st->max_abs_crosstalk = 0;
    st->bus_l2 = 0U;
    st->payload_l2 = 0U;
    st->parseval_ok = false;
}

bool info_superpos_comb_bits_ceil(uint32_t n, uint32_t k, uint32_t *out_bits) {
    if (!out_bits || n > INFO_SUPERPOS_MAX_N || k > n) {
        return false;
    }
    if (k == 0U || k == n) {
        *out_bits = 0U;
        return true;
    }
    uint32_t kk = (k > (n - k)) ? (n - k) : k;
    uint64_t row[33];
    for (uint32_t j = 0U; j <= 32U; j++) {
        row[j] = 0U;
    }
    row[0] = 1U;
    for (uint32_t i = 1U; i <= n; i++) {
        uint32_t top = (i < kk) ? i : kk;
        for (uint32_t j = top; j >= 1U; j--) {
            row[j] += row[j - 1U];
        }
    }
    uint64_t binom = row[kk];
    uint32_t bits = 0U;
    uint64_t pow2 = 1U;
    while (pow2 < binom && bits < 63U) {
        pow2 <<= 1U;
        bits++;
    }
    if (pow2 < binom) {
        bits = 64U;
    }
    *out_bits = bits;
    return true;
}

bool info_superpos_layer_eval_ring0(const int64_t *x_in, const int8_t *diag1_sign,
                                    const int8_t *diag2_sign, uint32_t log2_n, uint32_t k_budget,
                                    int64_t *y_out, info_superpos_layer_stats_t *out_stats) {
    if (!x_in || !y_out || log2_n == 0U || log2_n > INFO_SUPERPOS_MAX_LOG2_N) {
        return false;
    }
    uint32_t n = UINT32_C(1);
    for (uint32_t s = 0U; s < log2_n; s++) {
        n <<= 1U;
    }
    if (k_budget > n) {
        return false;
    }

    int64_t spec[INFO_SUPERPOS_MAX_N];
    uint64_t mags[INFO_SUPERPOS_MAX_N];
    uint8_t keep[INFO_SUPERPOS_MAX_N];
    for (uint32_t i = 0U; i < INFO_SUPERPOS_MAX_N; i++) {
        spec[i] = 0;
        mags[i] = 0U;
        keep[i] = 0U;
    }

    for (uint32_t i = 0U; i < n; i++) {
        int8_t s1 = diag1_sign ? diag1_sign[i] : 1;
        spec[i] = info_ml_apply_sign_i64(x_in[i], s1);
    }

    flow_u_u128 e_in_u128 = flow_vec_l2_u128(spec, n);
    if (!info_ml_fwht_dispatch_i64(spec, log2_n)) {
        return false;
    }
    flow_u_u128 e_spec_u128 = flow_vec_l2_u128(spec, n);
    bool parseval_ok = (e_spec_u128 == ((flow_u_u128)n * e_in_u128));

    for (uint32_t i = 0U; i < n; i++) {
        mags[i] = info_ml_abs_u64(spec[i]);
    }

    /* Deterministic Top-k spectral support selection (largest |coeff|, tie-break lowest index). */
    uint32_t k_active = 0U;
    for (uint32_t sel = 0U; sel < k_budget; sel++) {
        uint32_t best_idx = n;
        uint64_t best_mag = 0U;
        for (uint32_t i = 0U; i < n; i++) {
            if (keep[i] == 0U && mags[i] > best_mag) {
                best_mag = mags[i];
                best_idx = i;
            }
        }
        if (best_idx >= n) {
            break;
        }
        keep[best_idx] = 1U;
        k_active++;
    }

    flow_u_u128 e_kept_u128 = 0U;
    flow_u_u128 e_drop_u128 = 0U;
    for (uint32_t i = 0U; i < n; i++) {
        uint64_t m = mags[i];
        flow_u_u128 sq = (flow_u_u128)m * (flow_u_u128)m;
        if (keep[i] != 0U) {
            e_kept_u128 += sq;
        } else {
            e_drop_u128 += sq;
            spec[i] = 0;
        }
    }

    for (uint32_t i = 0U; i < n; i++) {
        int8_t s2 = diag2_sign ? diag2_sign[i] : 1;
        spec[i] = info_ml_apply_sign_i64(spec[i], s2);
    }
    if (!info_ml_fwht_dispatch_i64(spec, log2_n)) {
        return false;
    }

    for (uint32_t i = 0U; i < n; i++) {
        int64_t exact_q = 0;
        if (info_ml_div_pow2_dispatch_i64(spec[i], log2_n, &exact_q)) {
            y_out[i] = exact_q;
        } else {
            y_out[i] = info_ml_div_pow2_trunc_i64(spec[i], log2_n);
        }
    }

    uint32_t comb_bits = 0U;
    if (!info_superpos_comb_bits_ceil(n, k_active, &comb_bits)) {
        return false;
    }

    if (out_stats) {
        info_ml_clear_stats_layer(out_stats);
        out_stats->n = n;
        out_stats->k_budget = k_budget;
        out_stats->k_active = k_active;
        out_stats->comb_bits_ceil = comb_bits;
        out_stats->e_in_l2 = (e_in_u128 > UINT64_MAX) ? UINT64_MAX : (uint64_t)e_in_u128;
        out_stats->e_spec_l2 = (e_spec_u128 > UINT64_MAX) ? UINT64_MAX : (uint64_t)e_spec_u128;
        out_stats->e_kept_l2 = (e_kept_u128 > UINT64_MAX) ? UINT64_MAX : (uint64_t)e_kept_u128;
        out_stats->e_dropped_l2 = (e_drop_u128 > UINT64_MAX) ? UINT64_MAX : (uint64_t)e_drop_u128;
        out_stats->parseval_exact_ok = parseval_ok && ((e_kept_u128 + e_drop_u128) == e_spec_u128);
    }
    return parseval_ok;
}

bool info_superpos_moe_mux_ring0(const int64_t payloads[INFO_SUPERPOS_MAX_EXPERTS],
                                 uint32_t active_mask, int64_t bus_out[INFO_SUPERPOS_BUS_N],
                                 info_superpos_moe_stats_t *out_stats) {
    if (!payloads || !bus_out) {
        return false;
    }
    uint32_t active = 0U;
    for (uint32_t i = 0U; i < INFO_SUPERPOS_BUS_N; i++) {
        bus_out[i] = 0;
    }
    uint32_t bit = 1U;
    for (uint32_t i = 0U; i < INFO_SUPERPOS_MAX_EXPERTS; i++) {
        if ((active_mask & bit) != 0U) {
            bus_out[i] = payloads[i];
            active++;
        }
        bit <<= 1U;
    }

    flow_u_u128 pay_l2 = flow_vec_l2_u128(bus_out, INFO_SUPERPOS_BUS_N);
    if (!flow_fwht_i64(bus_out, INFO_SUPERPOS_BUS_LOG2_N)) {
        return false;
    }
    flow_u_u128 bus_l2 = flow_vec_l2_u128(bus_out, INFO_SUPERPOS_BUS_N);
    bool parseval_ok = (bus_l2 == ((flow_u_u128)INFO_SUPERPOS_BUS_N * pay_l2));

    uint32_t exact_matches = 0U;
    int64_t max_xtalk = 0;
    bit = 1U;
    for (uint32_t i = 0U; i < INFO_SUPERPOS_MAX_EXPERTS; i++) {
        int64_t rec = 0;
        if (!info_superpos_moe_demux_ring0(bus_out, i, &rec)) {
            return false;
        }
        int64_t expected = ((active_mask & bit) != 0U) ? payloads[i] : 0;
        int64_t diff = flow_u_sub_i64(rec, expected);
        uint64_t abs_diff = info_ml_abs_u64(diff);
        if (abs_diff == 0U) {
            exact_matches++;
        }
        if (abs_diff <= (uint64_t)INT64_MAX && (int64_t)abs_diff > max_xtalk) {
            max_xtalk = (int64_t)abs_diff;
        }
        bit <<= 1U;
    }

    if (out_stats) {
        info_ml_clear_stats_moe(out_stats);
        out_stats->bus_n = INFO_SUPERPOS_BUS_N;
        out_stats->active_experts = active;
        out_stats->exact_matches = exact_matches;
        out_stats->max_abs_crosstalk = max_xtalk;
        out_stats->bus_l2 = (bus_l2 > UINT64_MAX) ? UINT64_MAX : (uint64_t)bus_l2;
        out_stats->payload_l2 = (pay_l2 > UINT64_MAX) ? UINT64_MAX : (uint64_t)pay_l2;
        out_stats->parseval_ok = parseval_ok && (max_xtalk == 0);
    }
    return parseval_ok;
}

bool info_superpos_moe_demux_ring0(const int64_t bus_in[INFO_SUPERPOS_BUS_N], uint32_t expert_id,
                                   int64_t *out_payload) {
    if (!bus_in || !out_payload || expert_id >= INFO_SUPERPOS_MAX_EXPERTS) {
        return false;
    }
    int64_t acc = 0;
    for (uint32_t j = 0U; j < INFO_SUPERPOS_BUS_N; j++) {
        uint32_t masked = expert_id & j;
        uint32_t par =
            (masked & 1U) ^ ((masked >> 1U) & 1U) ^ ((masked >> 2U) & 1U) ^ ((masked >> 3U) & 1U);
        acc = (par == 0U) ? flow_u_add_i64(acc, bus_in[j]) : flow_u_sub_i64(acc, bus_in[j]);
    }
    int64_t q = 0;
    if (flow_div_pow2_exact_i64(acc, INFO_SUPERPOS_BUS_LOG2_N, &q)) {
        *out_payload = q;
    } else {
        *out_payload = info_ml_div_pow2_trunc_i64(acc, INFO_SUPERPOS_BUS_LOG2_N);
    }
    return true;
}

bool info_superpos_magic_probe_ring0(const int64_t *y_actual, const int64_t *y_clifford_lin,
                                     uint32_t n, uint32_t compressed_bits_q16,
                                     uint32_t task_bit_budget_q16, uint32_t orth_null_energy_q16,
                                     uint32_t tau_orth_q16, uint32_t magic_thresh_num,
                                     uint32_t magic_thresh_den,
                                     info_magic_probe_verdict_t *out_verdict) {
    if (!y_actual || !y_clifford_lin || !out_verdict || n == 0U || n > INFO_SUPERPOS_MAX_N ||
        magic_thresh_den == 0U) {
        return false;
    }

    flow_u_u128 tot_l2 = flow_vec_l2_u128(y_actual, n);
    flow_u_u128 clif_l2 = flow_vec_l2_u128(y_clifford_lin, n);
    flow_u_u128 res_l2 = 0U;
    for (uint32_t i = 0U; i < n; i++) {
        int64_t diff = flow_u_sub_i64(y_actual[i], y_clifford_lin[i]);
        uint64_t mag = info_ml_abs_u64(diff);
        res_l2 += (flow_u_u128)mag * (flow_u_u128)mag;
    }

    bool non_cliff =
        ((res_l2 * (flow_u_u128)magic_thresh_den) > (tot_l2 * (flow_u_u128)magic_thresh_num));

    uint32_t causes = 0U;
    uint32_t headroom = 0U;
    if (compressed_bits_q16 > task_bit_budget_q16) {
        causes |= UINT32_C(1);
        headroom = compressed_bits_q16 - task_bit_budget_q16;
    }
    if (orth_null_energy_q16 > tau_orth_q16) {
        causes |= UINT32_C(2);
    }

    uint32_t regime = INFO_MAGIC_REGIME_CLIFFORD;
    uint32_t b4 = INFO_MAGIC_B4_TRUE;
    if (causes != 0U) {
        regime = INFO_MAGIC_REGIME_STEGO_VETO;
        b4 = INFO_MAGIC_B4_TOP;
    } else if (non_cliff) {
        regime = INFO_MAGIC_REGIME_NONLINEAR;
        b4 = INFO_MAGIC_B4_TRUE;
    }

    out_verdict->regime = regime;
    out_verdict->b4_state = b4;
    out_verdict->cause_mask = causes;
    out_verdict->stego_headroom_q16 = headroom;
    out_verdict->total_l2 = (tot_l2 > UINT64_MAX) ? UINT64_MAX : (uint64_t)tot_l2;
    out_verdict->clifford_l2 = (clif_l2 > UINT64_MAX) ? UINT64_MAX : (uint64_t)clif_l2;
    out_verdict->magic_resid_l2 = (res_l2 > UINT64_MAX) ? UINT64_MAX : (uint64_t)res_l2;
    out_verdict->non_clifford_active = non_cliff;
    return true;
}

int info_superpos_ml_ring0_selftest(void) {
    int64_t x[64];
    int64_t y[64];
    int8_t d1[64];
    int8_t d2[64];
    for (uint32_t i = 0U; i < 64U; i++) {
        x[i] = ((i & 1U) != 0U) ? (int64_t)(i + 1U) * 8 : -(int64_t)(i + 1U) * 4;
        d1[i] = ((i & 3U) == 1U || (i & 3U) == 2U) ? -1 : 1;
        d2[i] = 1;
        y[i] = 0;
    }

    info_superpos_layer_stats_t st_full;
    if (!info_superpos_layer_eval_ring0(x, d1, d2, 6U, 64U, y, &st_full) ||
        !st_full.parseval_exact_ok) {
        return 1;
    }
    for (uint32_t i = 0U; i < 64U; i++) {
        int64_t orig = info_ml_apply_sign_i64(x[i], d1[i]);
        if (y[i] != orig) {
            return 2;
        }
    }

    info_superpos_layer_stats_t st_k8;
    if (!info_superpos_layer_eval_ring0(x, d1, d2, 6U, 8U, y, &st_k8) || !st_k8.parseval_exact_ok ||
        st_k8.k_active != 8U || st_k8.e_kept_l2 == 0U || st_k8.comb_bits_ceil != 33U) {
        return 3;
    }

    int64_t payloads[INFO_SUPERPOS_MAX_EXPERTS];
    int64_t bus[INFO_SUPERPOS_BUS_N];
    for (uint32_t i = 0U; i < INFO_SUPERPOS_MAX_EXPERTS; i++) {
        payloads[i] = ((i & 1U) != 0U) ? (int64_t)(1000 + i * 37U) : -(int64_t)(500 + i * 19U);
    }
    info_superpos_moe_stats_t mst;
    if (!info_superpos_moe_mux_ring0(payloads, UINT32_C(0x7FFF), bus, &mst) || !mst.parseval_ok ||
        mst.active_experts != 15U || mst.exact_matches != 15U || mst.max_abs_crosstalk != 0) {
        return 4;
    }

    /* Magic-bit & Neuralese Firewall selftest */
    int64_t ya[8] = {100, -100, 100, -100, 100, -100, 100, -100};
    int64_t yc[8] = {100, -100, 100, -100, 100, -100, 100, -100};
    info_magic_probe_verdict_t mv;
    if (!info_superpos_magic_probe_ring0(ya, yc, 8U, UINT32_C(32768), UINT32_C(65536),
                                         UINT32_C(1024), UINT32_C(8192), 1U, 100U, &mv) ||
        mv.regime != INFO_MAGIC_REGIME_CLIFFORD || mv.magic_resid_l2 != 0U ||
        mv.non_clifford_active) {
        return 5;
    }
    ya[0] = 200;
    ya[3] = -250;
    if (!info_superpos_magic_probe_ring0(ya, yc, 8U, UINT32_C(49152), UINT32_C(65536),
                                         UINT32_C(1024), UINT32_C(8192), 1U, 100U, &mv) ||
        mv.regime != INFO_MAGIC_REGIME_NONLINEAR || !mv.non_clifford_active ||
        mv.b4_state != INFO_MAGIC_B4_TRUE) {
        return 6;
    }
    if (!info_superpos_magic_probe_ring0(ya, yc, 8U, UINT32_C(98304), UINT32_C(65536),
                                         UINT32_C(16384), UINT32_C(8192), 1U, 100U, &mv) ||
        mv.regime != INFO_MAGIC_REGIME_STEGO_VETO || mv.b4_state != INFO_MAGIC_B4_TOP ||
        mv.cause_mask != UINT32_C(3) || mv.stego_headroom_q16 != UINT32_C(32768)) {
        return 7;
    }
    return 0;
}
