/* SPDX-License-Identifier: MIT */
#ifndef INFO_UNITARY_RING0_H
#define INFO_UNITARY_RING0_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * INFO_UNITARY_RING0 — Freestanding Pure-GPR Unitary & Interference Algebra
 * ============================================================================
 * Domain-neutral exact algebraic primitives over Z[i] (Gaussian integers),
 * Z[omega] (Eisenstein integers, omega^2 + omega + 1 = 0), 2x2 unitary butterflies,
 * Hermitian inner products, and fast Walsh-Hadamard transforms (FWHT).
 *
 * Zero libc, zero heap, zero floats, zero hardware udiv/sdiv/blr/SIMD, zero NSW UB.
 * ============================================================================ */

__extension__ typedef __int128 flow_u_i128;
__extension__ typedef unsigned __int128 flow_u_u128;

#define FLOW_UNITARY_FWHT_MAX_LOG2 8U
#define FLOW_UNITARY_DIV9_INV_U64  UINT64_C(0x8E38E38E38E38E39)
#define FLOW_UNITARY_DIV9_MAX_Q    (UINT64_MAX / UINT64_C(9))

typedef struct {
    int64_t re;
    int64_t im;
} flow_gint_t;

typedef struct {
    int64_t re;
    int64_t om;
} flow_eint_t;

static inline int64_t flow_u_add_i64(int64_t a, int64_t b) {
    return (int64_t)((uint64_t)a + (uint64_t)b);
}

static inline int64_t flow_u_sub_i64(int64_t a, int64_t b) {
    return (int64_t)((uint64_t)a - (uint64_t)b);
}

static inline int64_t flow_u_neg_i64(int64_t a) {
    return (int64_t)(UINT64_C(0) - (uint64_t)a);
}

static inline flow_u_i128 flow_u_mul_i128(int64_t a, int64_t b) {
    return (flow_u_i128)((flow_u_u128)(flow_u_i128)a * (flow_u_u128)(flow_u_i128)b);
}

static inline flow_u_i128 flow_u_add_i128(flow_u_i128 a, flow_u_i128 b) {
    return (flow_u_i128)((flow_u_u128)a + (flow_u_u128)b);
}

static inline flow_u_i128 flow_u_sub_i128(flow_u_i128 a, flow_u_i128 b) {
    return (flow_u_i128)((flow_u_u128)a - (flow_u_u128)b);
}

/* Exact division by 2^shift without hardware division (zero sdiv/udiv). */
static inline bool flow_div_pow2_exact_i64(int64_t v, uint32_t shift, int64_t *out) {
    if (out == NULL || shift > 62U) {
        return false;
    }
    if (shift == 0U) {
        *out = v;
        return true;
    }
    uint64_t u = (v < 0) ? (UINT64_C(0) - (uint64_t)v) : (uint64_t)v;
    uint64_t mask = (UINT64_C(1) << shift) - UINT64_C(1);
    if ((u & mask) != UINT64_C(0)) {
        return false;
    }
    uint64_t q = u >> shift;
    if (v < 0) {
        uint64_t min_abs = UINT64_C(1) << 63U;
        if (q > min_abs) {
            return false;
        }
        *out = (q == min_abs) ? INT64_MIN : (int64_t)(UINT64_C(0) - q);
    } else {
        if (q > (uint64_t)INT64_MAX) {
            return false;
        }
        *out = (int64_t)q;
    }
    return true;
}

/* Exact division by 36 (= 4 * 9) via multiplicative inverse mod 2^64 (zero sdiv/udiv). */
static inline bool flow_div36_exact_i64(int64_t v, int64_t *out) {
    if (out == NULL) {
        return false;
    }
    uint64_t u = (v < 0) ? (UINT64_C(0) - (uint64_t)v) : (uint64_t)v;
    if ((u & UINT64_C(3)) != UINT64_C(0)) {
        return false;
    }
    uint64_t u4 = u >> 2U;
    uint64_t q = u4 * FLOW_UNITARY_DIV9_INV_U64;
    if (q > FLOW_UNITARY_DIV9_MAX_Q || (q * UINT64_C(9)) != u4) {
        return false;
    }
    if (v < 0) {
        uint64_t min_abs = UINT64_C(1) << 63U;
        if (q > min_abs) {
            return false;
        }
        *out = (q == min_abs) ? INT64_MIN : (int64_t)(UINT64_C(0) - q);
    } else {
        if (q > (uint64_t)INT64_MAX) {
            return false;
        }
        *out = (int64_t)q;
    }
    return true;
}

/* --- Gaussian Integer Z[i] Algebra --- */

static inline flow_gint_t flow_gint_add(flow_gint_t a, flow_gint_t b) {
    flow_gint_t r = {flow_u_add_i64(a.re, b.re), flow_u_add_i64(a.im, b.im)};
    return r;
}

static inline flow_gint_t flow_gint_sub(flow_gint_t a, flow_gint_t b) {
    flow_gint_t r = {flow_u_sub_i64(a.re, b.re), flow_u_sub_i64(a.im, b.im)};
    return r;
}

static inline flow_gint_t flow_gint_neg(flow_gint_t a) {
    flow_gint_t r = {flow_u_neg_i64(a.re), flow_u_neg_i64(a.im)};
    return r;
}

static inline flow_gint_t flow_gint_conj(flow_gint_t a) {
    flow_gint_t r = {a.re, flow_u_neg_i64(a.im)};
    return r;
}

static inline bool flow_gint_mul(flow_gint_t a, flow_gint_t b, flow_gint_t *out) {
    if (out == NULL) {
        return false;
    }
    flow_u_i128 re = flow_u_sub_i128(flow_u_mul_i128(a.re, b.re), flow_u_mul_i128(a.im, b.im));
    flow_u_i128 im = flow_u_add_i128(flow_u_mul_i128(a.re, b.im), flow_u_mul_i128(a.im, b.re));
    if (re < (flow_u_i128)INT64_MIN || re > (flow_u_i128)INT64_MAX ||
        im < (flow_u_i128)INT64_MIN || im > (flow_u_i128)INT64_MAX) {
        return false;
    }
    out->re = (int64_t)re;
    out->im = (int64_t)im;
    return true;
}

static inline flow_u_u128 flow_gint_norm_sq_u128(flow_gint_t a) {
    uint64_t ar = (a.re < 0) ? (UINT64_C(0) - (uint64_t)a.re) : (uint64_t)a.re;
    uint64_t ai = (a.im < 0) ? (UINT64_C(0) - (uint64_t)a.im) : (uint64_t)a.im;
    return ((flow_u_u128)ar * (flow_u_u128)ar) + ((flow_u_u128)ai * (flow_u_u128)ai);
}

static inline bool flow_gint_inner_i128(const flow_gint_t *u, const flow_gint_t *v, uint32_t n,
                                        flow_u_i128 *out_re, flow_u_i128 *out_im) {
    if (u == NULL || v == NULL || out_re == NULL || out_im == NULL) {
        return false;
    }
    flow_u_i128 acc_re = 0;
    flow_u_i128 acc_im = 0;
    for (uint32_t k = 0U; k < n; ++k) {
        flow_gint_t uc = flow_gint_conj(u[k]);
        flow_u_i128 p_re = flow_u_sub_i128(flow_u_mul_i128(uc.re, v[k].re),
                                           flow_u_mul_i128(uc.im, v[k].im));
        flow_u_i128 p_im = flow_u_add_i128(flow_u_mul_i128(uc.re, v[k].im),
                                           flow_u_mul_i128(uc.im, v[k].re));
        acc_re = flow_u_add_i128(acc_re, p_re);
        acc_im = flow_u_add_i128(acc_im, p_im);
    }
    *out_re = acc_re;
    *out_im = acc_im;
    return true;
}

/* Exact 2x2 unitary butterfly V = [[1+i, 1-i], [1-i, 1+i]], V^dag * V = 4 I_2, V^2 = 4 X. */
static inline bool flow_gint_butterfly2(flow_gint_t *x, flow_gint_t *y) {
    if (x == NULL || y == NULL) {
        return false;
    }
    flow_gint_t a = *x;
    flow_gint_t b = *y;
    flow_gint_t a_plus = {flow_u_sub_i64(a.re, a.im), flow_u_add_i64(a.re, a.im)};
    flow_gint_t a_minus = {flow_u_add_i64(a.re, a.im), flow_u_sub_i64(a.im, a.re)};
    flow_gint_t b_plus = {flow_u_sub_i64(b.re, b.im), flow_u_add_i64(b.re, b.im)};
    flow_gint_t b_minus = {flow_u_add_i64(b.re, b.im), flow_u_sub_i64(b.im, b.re)};
    *x = flow_gint_add(a_plus, b_minus);
    *y = flow_gint_add(a_minus, b_plus);
    return true;
}

/* Adjoint 2x2 butterfly V^dag = [[1-i, 1+i], [1+i, 1-i]] so V^dag(V(x, y)) = (4x, 4y). */
static inline bool flow_gint_butterfly2_adj(flow_gint_t *x, flow_gint_t *y) {
    if (x == NULL || y == NULL) {
        return false;
    }
    flow_gint_t a = *x;
    flow_gint_t b = *y;
    flow_gint_t a_plus = {flow_u_sub_i64(a.re, a.im), flow_u_add_i64(a.re, a.im)};
    flow_gint_t a_minus = {flow_u_add_i64(a.re, a.im), flow_u_sub_i64(a.im, a.re)};
    flow_gint_t b_plus = {flow_u_sub_i64(b.re, b.im), flow_u_add_i64(b.re, b.im)};
    flow_gint_t b_minus = {flow_u_add_i64(b.re, b.im), flow_u_sub_i64(b.im, b.re)};
    *x = flow_gint_add(a_minus, b_plus);
    *y = flow_gint_add(a_plus, b_minus);
    return true;
}

/* --- Eisenstein Integer Z[omega] Algebra (omega^2 + omega + 1 = 0) --- */

static inline flow_eint_t flow_eint_add(flow_eint_t a, flow_eint_t b) {
    flow_eint_t r = {flow_u_add_i64(a.re, b.re), flow_u_add_i64(a.om, b.om)};
    return r;
}

static inline flow_eint_t flow_eint_sub(flow_eint_t a, flow_eint_t b) {
    flow_eint_t r = {flow_u_sub_i64(a.re, b.re), flow_u_sub_i64(a.om, b.om)};
    return r;
}

static inline flow_eint_t flow_eint_neg(flow_eint_t a) {
    flow_eint_t r = {flow_u_neg_i64(a.re), flow_u_neg_i64(a.om)};
    return r;
}

static inline flow_eint_t flow_eint_conj(flow_eint_t a) {
    flow_eint_t r = {flow_u_sub_i64(a.re, a.om), flow_u_neg_i64(a.om)};
    return r;
}

static inline bool flow_eint_mul(flow_eint_t a, flow_eint_t b, flow_eint_t *out) {
    if (out == NULL) {
        return false;
    }
    flow_u_i128 rr = flow_u_mul_i128(a.re, b.re);
    flow_u_i128 oo = flow_u_mul_i128(a.om, b.om);
    flow_u_i128 ro = flow_u_mul_i128(a.re, b.om);
    flow_u_i128 o_r = flow_u_mul_i128(a.om, b.re);
    flow_u_i128 re = flow_u_sub_i128(rr, oo);
    flow_u_i128 om = flow_u_sub_i128(flow_u_add_i128(ro, o_r), oo);
    if (re < (flow_u_i128)INT64_MIN || re > (flow_u_i128)INT64_MAX ||
        om < (flow_u_i128)INT64_MIN || om > (flow_u_i128)INT64_MAX) {
        return false;
    }
    out->re = (int64_t)re;
    out->om = (int64_t)om;
    return true;
}

static inline flow_u_u128 flow_eint_norm_sq_u128(flow_eint_t a) {
    flow_u_i128 rr = flow_u_mul_i128(a.re, a.re);
    flow_u_i128 ro = flow_u_mul_i128(a.re, a.om);
    flow_u_i128 oo = flow_u_mul_i128(a.om, a.om);
    return (flow_u_u128)flow_u_add_i128(flow_u_sub_i128(rr, ro), oo);
}

static inline bool flow_eint_inner_i128(const flow_eint_t *u, const flow_eint_t *v, uint32_t n,
                                        flow_u_i128 *out_re, flow_u_i128 *out_om) {
    if (u == NULL || v == NULL || out_re == NULL || out_om == NULL) {
        return false;
    }
    flow_u_i128 acc_re = 0;
    flow_u_i128 acc_om = 0;
    for (uint32_t k = 0U; k < n; ++k) {
        flow_eint_t uc = flow_eint_conj(u[k]);
        flow_u_i128 rr = flow_u_mul_i128(uc.re, v[k].re);
        flow_u_i128 oo = flow_u_mul_i128(uc.om, v[k].om);
        flow_u_i128 ro = flow_u_mul_i128(uc.re, v[k].om);
        flow_u_i128 o_r = flow_u_mul_i128(uc.om, v[k].re);
        acc_re = flow_u_add_i128(acc_re, flow_u_sub_i128(rr, oo));
        acc_om = flow_u_add_i128(acc_om, flow_u_sub_i128(flow_u_add_i128(ro, o_r), oo));
    }
    *out_re = acc_re;
    *out_om = acc_om;
    return true;
}

/* --- Exact In-Place Fast Walsh-Hadamard Transform (H_N * H_N = N I_N) --- */

static inline bool flow_fwht_i64(int64_t *vec, uint32_t log2_n) {
    if (vec == NULL || log2_n == 0U || log2_n > FLOW_UNITARY_FWHT_MAX_LOG2) {
        return false;
    }
    uint32_t n = UINT32_C(1) << log2_n;
    for (uint32_t step = 1U; step < n; step <<= 1U) {
        uint32_t stride = step << 1U;
        for (uint32_t i = 0U; i < n; i += stride) {
            for (uint32_t j = 0U; j < step; ++j) {
                int64_t u = vec[i + j];
                int64_t v = vec[i + j + step];
                vec[i + j] = flow_u_add_i64(u, v);
                vec[i + j + step] = flow_u_sub_i64(u, v);
            }
        }
    }
    return true;
}

static inline bool flow_fwht_gint(flow_gint_t *vec, uint32_t log2_n) {
    if (vec == NULL || log2_n == 0U || log2_n > FLOW_UNITARY_FWHT_MAX_LOG2) {
        return false;
    }
    uint32_t n = UINT32_C(1) << log2_n;
    for (uint32_t step = 1U; step < n; step <<= 1U) {
        uint32_t stride = step << 1U;
        for (uint32_t i = 0U; i < n; i += stride) {
            for (uint32_t j = 0U; j < step; ++j) {
                flow_gint_t u = vec[i + j];
                flow_gint_t v = vec[i + j + step];
                vec[i + j] = flow_gint_add(u, v);
                vec[i + j + step] = flow_gint_sub(u, v);
            }
        }
    }
    return true;
}

static inline flow_u_u128 flow_vec_l2_u128(const int64_t *vec, uint32_t n) {
    if (vec == NULL) {
        return (flow_u_u128)0;
    }
    flow_u_u128 acc = 0;
    for (uint32_t k = 0U; k < n; ++k) {
        uint64_t au = (vec[k] < 0) ? (UINT64_C(0) - (uint64_t)vec[k]) : (uint64_t)vec[k];
        acc += (flow_u_u128)au * (flow_u_u128)au;
    }
    return acc;
}

#ifdef __cplusplus
}
#endif

#endif /* INFO_UNITARY_RING0_H */
