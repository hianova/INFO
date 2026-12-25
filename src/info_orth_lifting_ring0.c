/* SPDX-License-Identifier: MIT */
#include "info_orth_lifting_ring0.h"

/* ============================================================================
 * Pure-GPR Overflow-Free Integer Primitives (Zero FP, Zero Div, Zero NSW UB)
 * ============================================================================ */

__extension__ typedef __int128 ol_i128;
__extension__ typedef unsigned __int128 ol_u128;

static inline bool ol_checked_add_i64(int64_t a, int64_t b, int64_t *out) {
    uint64_t ua = (uint64_t)a;
    uint64_t ub = (uint64_t)b;
    uint64_t sum = ua + ub;
    /* Signed overflow iff a and b have same sign and sum has opposite sign. */
    uint64_t ovf = (~(ua ^ ub) & (ua ^ sum)) >> 63U;
    if (ovf != UINT64_C(0)) {
        return false;
    }
    *out = (int64_t)sum;
    return true;
}

static inline bool ol_checked_sub_i64(int64_t a, int64_t b, int64_t *out) {
    uint64_t ua = (uint64_t)a;
    uint64_t ub = (uint64_t)b;
    uint64_t diff = ua - ub;
    /* Signed overflow iff a and b have opposite signs and diff opposes a. */
    uint64_t ovf = ((ua ^ ub) & (ua ^ diff)) >> 63U;
    if (ovf != UINT64_C(0)) {
        return false;
    }
    *out = (int64_t)diff;
    return true;
}

static inline uint64_t ol_abs_u64(int64_t v) {
    uint64_t u = (uint64_t)v;
    uint64_t mask = (uint64_t)(0) - (u >> 63U);
    return (u ^ mask) - mask;
}

static inline bool ol_is_pow2_n(uint32_t n) {
    return n >= 2U && n <= INFO_ORTH_LIFT_MAX_N && (n & (n - 1U)) == 0U;
}

/* Exact pure-GPR floor((coeff_q16 * x + 32768) / 2^16).
 * Matches Lean `roundQ16 (v) := Int.ediv (v + 32768) 65536` bit-for-bit.
 * Returns false if the result does not fit in int64_t. */
static inline bool ol_mul_q16_round(int32_t coeff_q16, int64_t x, int64_t *out) {
    ol_u128 prod = (ol_u128)(ol_i128)coeff_q16 * (ol_u128)(ol_i128)x;
    ol_u128 biased = prod + (ol_u128)UINT64_C(32768);
    uint64_t lo = (uint64_t)biased;
    uint64_t hi = (uint64_t)(biased >> 64U);
    uint64_t shifted = (lo >> INFO_ORTH_LIFT_Q_SHIFT) | (hi << (64U - INFO_ORTH_LIFT_Q_SHIFT));
    /* Sign-extension check: shifted_hi must be 0 (if positive) or ~0 (if negative). */
    uint64_t sign_hi = (uint64_t)(0) - (hi >> 63U);
    uint64_t shifted_hi =
        (hi >> INFO_ORTH_LIFT_Q_SHIFT) | (sign_hi << (64U - INFO_ORTH_LIFT_Q_SHIFT));
    uint64_t expected_hi = (uint64_t)(0) - (shifted >> 63U);
    if (shifted_hi != expected_hi) {
        return false;
    }
    *out = (int64_t)shifted;
    return true;
}

/* Pure-GPR bit-by-bit integer square root: floor(sqrt(n)), zero div/FP. */
static uint64_t ol_isqrt_u64(uint64_t n) {
    uint64_t res = UINT64_C(0);
    uint64_t bit = UINT64_C(1) << 62U;
    while (bit > n) {
        bit >>= 2U;
    }
    while (bit != UINT64_C(0)) {
        uint64_t rb = res + bit;
        if (n >= rb) {
            n -= rb;
            res = (res >> 1U) + bit;
        } else {
            res >>= 1U;
        }
        bit >>= 2U;
    }
    return res;
}

/* Pure-GPR shift-and-subtract rounded ratio round((num * 65536) / den).
 * Requires den > 0 and num <= den. Zero hardware division. */
static uint32_t ol_div_q16_round(uint64_t num, uint64_t den) {
    if (den == UINT64_C(0) || num == UINT64_C(0)) {
        return 0U;
    }
    if (num >= den) {
        return (uint32_t)INFO_ORTH_LIFT_Q_ONE;
    }
    /* Scale down if den >= 2^62 so (rem << 1) never overflows uint64_t. */
    while (den >= (UINT64_C(1) << 62U)) {
        num >>= 1U;
        den >>= 1U;
    }
    uint64_t rem = num;
    uint32_t q = 0U;
    for (uint32_t b = 0U; b < INFO_ORTH_LIFT_Q_SHIFT; ++b) {
        rem <<= 1U;
        q <<= 1U;
        if (rem >= den) {
            rem -= den;
            q |= 1U;
        }
    }
    /* Nearest rounding: add 1 iff 2 * rem >= den. */
    if ((rem << 1U) >= den && q < (uint32_t)INFO_ORTH_LIFT_Q_ONE) {
        q += 1U;
    }
    return q;
}

/* Exact saturating/checked add for uint128 pairs. */
static inline bool ol_u128_add_checked(ol_u128 a, ol_u128 b, ol_u128 *out) {
    ol_u128 sum = a + b;
    if (sum < a) {
        return false;
    }
    *out = sum;
    return true;
}

/* Pure-GPR magnitude comparison of signed 128-bit integer. */
static inline ol_u128 ol_abs_u128(ol_i128 v) {
    ol_u128 u = (ol_u128)v;
    ol_u128 mask = (ol_u128)0 - (u >> 127U);
    return (u ^ mask) - mask;
}

/* Pure-GPR right-shift normalization of 3 signed-magnitude u128 Gram values
 * (dx_mag, dy_mag) to fit comfortably below 2^30 for isqrt(h +- dx). */
static void ol_scale_pair_u128_to_u64(ol_u128 a, ol_u128 b, uint64_t *oa, uint64_t *ob) {
    ol_u128 m = (a > b) ? a : b;
    uint32_t shift = 0U;
    while (m >= ((ol_u128)UINT64_C(1) << 30U)) {
        m >>= 1U;
        shift++;
    }
    *oa = (uint64_t)(a >> shift);
    *ob = (uint64_t)(b >> shift);
}

/* ============================================================================
 * Public Ring-0 API
 * ============================================================================ */

bool info_orth_lift_step_fwd_ring0(int64_t *x, int64_t *y, int32_t p_q16, int32_t u_q16) {
    if (x == NULL || y == NULL) {
        return false;
    }
    if (p_q16 < -INFO_ORTH_LIFT_Q_ONE || p_q16 > INFO_ORTH_LIFT_Q_ONE ||
        u_q16 < -INFO_ORTH_LIFT_Q_ONE || u_q16 > INFO_ORTH_LIFT_Q_ONE) {
        return false;
    }
    int64_t vx = *x;
    int64_t vy = *y;
    int64_t d = 0;

    if (!ol_mul_q16_round(p_q16, vy, &d) || !ol_checked_add_i64(vx, d, &vx)) {
        return false;
    }
    if (!ol_mul_q16_round(u_q16, vx, &d) || !ol_checked_add_i64(vy, d, &vy)) {
        return false;
    }
    if (!ol_mul_q16_round(p_q16, vy, &d) || !ol_checked_add_i64(vx, d, &vx)) {
        return false;
    }
    *x = vx;
    *y = vy;
    return true;
}

bool info_orth_lift_step_inv_ring0(int64_t *x, int64_t *y, int32_t p_q16, int32_t u_q16) {
    if (x == NULL || y == NULL) {
        return false;
    }
    if (p_q16 < -INFO_ORTH_LIFT_Q_ONE || p_q16 > INFO_ORTH_LIFT_Q_ONE ||
        u_q16 < -INFO_ORTH_LIFT_Q_ONE || u_q16 > INFO_ORTH_LIFT_Q_ONE) {
        return false;
    }
    int64_t vx = *x;
    int64_t vy = *y;
    int64_t d = 0;

    if (!ol_mul_q16_round(p_q16, vy, &d) || !ol_checked_sub_i64(vx, d, &vx)) {
        return false;
    }
    if (!ol_mul_q16_round(u_q16, vx, &d) || !ol_checked_sub_i64(vy, d, &vy)) {
        return false;
    }
    if (!ol_mul_q16_round(p_q16, vy, &d) || !ol_checked_sub_i64(vx, d, &vx)) {
        return false;
    }
    *x = vx;
    *y = vy;
    return true;
}

bool info_orth_lift_fit_pair_ring0(int64_t a, int64_t b, int32_t *out_p_q16, int32_t *out_u_q16) {
    if (out_p_q16 == NULL || out_u_q16 == NULL) {
        return false;
    }
    if (b == 0) {
        *out_p_q16 = 0;
        *out_u_q16 = 0;
        return true;
    }
    if (a == 0) {
        /* 90-degree lift: (0, b) -> (b, 0) using p=+1, u=-1. */
        *out_p_q16 = INFO_ORTH_LIFT_Q_ONE;
        *out_u_q16 = -INFO_ORTH_LIFT_Q_ONE;
        return true;
    }

    uint64_t ua = ol_abs_u64(a);
    uint64_t ub = ol_abs_u64(b);
    /* Sign of (a * b): +1 if same sign, -1 if opposite signs. */
    uint64_t same_sign = (((uint64_t)a ^ (uint64_t)b) >> 63U) ^ UINT64_C(1);

    /* Normalize into < 2^30 so ua^2 + ub^2 fits cleanly in uint64_t with high precision. */
    uint64_t m = (ua > ub) ? ua : ub;
    while (m >= (UINT64_C(1) << 30U)) {
        ua >>= 1U;
        ub >>= 1U;
        m >>= 1U;
    }
    if (ub == UINT64_C(0)) {
        *out_p_q16 = 0;
        *out_u_q16 = 0;
        return true;
    }

    uint64_t r = ol_isqrt_u64(ua * ua + ub * ub);
    if (r == UINT64_C(0)) {
        *out_p_q16 = 0;
        *out_u_q16 = 0;
        return true;
    }

    /* Cancellation-free half-angle tangent: |p| = (r - ua) / ub = ub / (r + ua) <= 1.
     * |u| = |sin(theta)| = ub / r <= 1. */
    uint32_t p_mag = ol_div_q16_round(ub, r + ua);
    uint32_t u_mag = ol_div_q16_round(ub, r);

    if (same_sign != UINT64_C(0)) {
        *out_p_q16 = (int32_t)p_mag;
        *out_u_q16 = -(int32_t)u_mag;
    } else {
        *out_p_q16 = -(int32_t)p_mag;
        *out_u_q16 = (int32_t)u_mag;
    }
    return true;
}

/* Compute exact 2x2 Gram matrix over work[0..n_vecs-1] lanes (i, j) with scaling
 * shift if needed so every inner product stays inside int128/uint128 without overflow.
 * Fits a Jacobi lifting rotation that zeros the off-diagonal covariance g_ij. */
static bool ol_fit_jacobi_pair(const int64_t *work, uint32_t n_vecs, uint32_t n, uint32_t i,
                               uint32_t j, int32_t *out_p_q16, int32_t *out_u_q16,
                               ol_u128 *out_gij_abs) {
    /* Determine safe per-sample right-shift so sum of products fits in signed i128. */
    uint64_t max_abs = UINT64_C(0);
    for (uint32_t r = 0U; r < n_vecs; ++r) {
        const int64_t *row = work + (size_t)r * (size_t)n;
        uint64_t ax = ol_abs_u64(row[i]);
        uint64_t ay = ol_abs_u64(row[j]);
        if (ax > max_abs) {
            max_abs = ax;
        }
        if (ay > max_abs) {
            max_abs = ay;
        }
    }
    /* Reserve 8 bits for accumulation across n_vecs <= 256 (or more for large n_vecs). */
    uint32_t shift = 0U;
    uint64_t cap = UINT64_C(1) << 54U;
    while (max_abs >= cap) {
        max_abs >>= 1U;
        shift++;
    }

    ol_u128 g_ii = (ol_u128)0;
    ol_u128 g_jj = (ol_u128)0;
    ol_i128 g_ij = (ol_i128)0;

    for (uint32_t r = 0U; r < n_vecs; ++r) {
        const int64_t *row = work + (size_t)r * (size_t)n;
        int64_t xi = row[i];
        int64_t yj = row[j];
        if (shift > 0U) {
            /* Arithmetic right shift via unsigned ops (zero signed-shift UB). */
            uint64_t ux = (uint64_t)xi;
            uint64_t uy = (uint64_t)yj;
            uint64_t sx = (uint64_t)(0) - (ux >> 63U);
            uint64_t sy = (uint64_t)(0) - (uy >> 63U);
            xi = (int64_t)((ux >> shift) | (sx << (64U - shift)));
            yj = (int64_t)((uy >> shift) | (sy << (64U - shift)));
        }
        uint64_t ax = ol_abs_u64(xi);
        uint64_t ay = ol_abs_u64(yj);
        g_ii += (ol_u128)ax * (ol_u128)ax;
        g_jj += (ol_u128)ay * (ol_u128)ay;
        /* Wrapping signed accumulate inside safe bounded range (shift ensures no ovf). */
        ol_u128 prod_u = (ol_u128)(ol_i128)xi * (ol_u128)(ol_i128)yj;
        g_ij = (ol_i128)((ol_u128)g_ij + prod_u);
    }

    ol_u128 gij_abs = ol_abs_u128(g_ij);
    if (out_gij_abs != NULL) {
        *out_gij_abs = gij_abs;
    }

    if (gij_abs == (ol_u128)0 && g_ii >= g_jj) {
        *out_p_q16 = 0;
        *out_u_q16 = 0;
        return true;
    }
    if (gij_abs == (ol_u128)0 && g_ii < g_jj) {
        /* Pure 90-degree swap to place larger variance in lane i. */
        *out_p_q16 = INFO_ORTH_LIFT_Q_ONE;
        *out_u_q16 = -INFO_ORTH_LIFT_Q_ONE;
        return true;
    }

    /* Double-angle vector: dx = g_ii - g_jj, dy = 2 * g_ij. */
    bool dx_neg = (g_ii < g_jj);
    ol_u128 dx_abs = dx_neg ? (g_jj - g_ii) : (g_ii - g_jj);
    ol_u128 dy_abs = gij_abs << 1U;
    bool dy_neg = (g_ij < (ol_i128)0);

    /* Scale down so dx_s^2 + dy_s^2 fits safely in uint64_t (max component < 2^30). */
    uint64_t dx_s = UINT64_C(0);
    uint64_t dy_s = UINT64_C(0);
    ol_scale_pair_u128_to_u64(dx_abs, dy_abs, &dx_s, &dy_s);
    if (dy_s == UINT64_C(0)) {
        if (dx_neg) {
            *out_p_q16 = INFO_ORTH_LIFT_Q_ONE;
            *out_u_q16 = -INFO_ORTH_LIFT_Q_ONE;
        } else {
            *out_p_q16 = 0;
            *out_u_q16 = 0;
        }
        return true;
    }

    uint64_t h = ol_isqrt_u64(dx_s * dx_s + dy_s * dy_s);
    if (h == UINT64_C(0)) {
        *out_p_q16 = 0;
        *out_u_q16 = 0;
        return true;
    }

    /* Half-angle eigenvector direction (a, b) with a = sqrt((h + dx)*2^k),
     * b = sign(dy) * sqrt((h - dx)*2^k). Upshift by 28 bits before isqrt for high precision. */
    uint64_t h_plus = dx_neg ? (h - dx_s) : (h + dx_s);
    uint64_t h_minus = dx_neg ? (h + dx_s) : (h - dx_s);
    while (h_plus >= (UINT64_C(1) << 36U) || h_minus >= (UINT64_C(1) << 36U)) {
        h_plus >>= 1U;
        h_minus >>= 1U;
    }
    int64_t a_dir = (int64_t)ol_isqrt_u64(h_plus << 26U);
    int64_t b_dir = (int64_t)ol_isqrt_u64(h_minus << 26U);
    if (dy_neg) {
        b_dir = (int64_t)(UINT64_C(0) - (uint64_t)b_dir);
    }

    return info_orth_lift_fit_pair_ring0(a_dir, b_dir, out_p_q16, out_u_q16);
}

static bool ol_apply_op_batch(int64_t *work, uint32_t n_vecs, uint32_t n, uint32_t i, uint32_t j,
                              int32_t p_q16, int32_t u_q16) {
    /* First verify every row succeeds before mutating to stay consistent on overflow. */
    for (uint32_t r = 0U; r < n_vecs; ++r) {
        const int64_t *row = work + (size_t)r * (size_t)n;
        int64_t tx = row[i];
        int64_t ty = row[j];
        if (!info_orth_lift_step_fwd_ring0(&tx, &ty, p_q16, u_q16)) {
            return false;
        }
    }
    for (uint32_t r = 0U; r < n_vecs; ++r) {
        int64_t *row = work + (size_t)r * (size_t)n;
        (void)info_orth_lift_step_fwd_ring0(&row[i], &row[j], p_q16, u_q16);
    }
    return true;
}

bool info_orth_lifting_fit_ring0(const int64_t *vec, uint32_t n, info_orth_lift_plan_t *out_plan) {
    if (vec == NULL || out_plan == NULL || !ol_is_pow2_n(n)) {
        return false;
    }
    int64_t work[INFO_ORTH_LIFT_MAX_N];
    for (uint32_t idx = 0U; idx < n; ++idx) {
        work[idx] = vec[idx];
    }

    out_plan->n = n;
    out_plan->n_ops = 0U;

    /* Binary-tree butterfly reduction: O(log n) stages, at most (n - 1) ops. */
    for (uint32_t step = 1U; step < n; step <<= 1U) {
        uint32_t stride = step << 1U;
        for (uint32_t base = 0U; base < n; base += stride) {
            uint32_t i = base;
            uint32_t j = base + step;
            int32_t p_q16 = 0;
            int32_t u_q16 = 0;
            if (!info_orth_lift_fit_pair_ring0(work[i], work[j], &p_q16, &u_q16)) {
                return false;
            }
            if (p_q16 == 0 && u_q16 == 0) {
                continue;
            }
            int64_t tx = work[i];
            int64_t ty = work[j];
            if (!info_orth_lift_step_fwd_ring0(&tx, &ty, p_q16, u_q16)) {
                return false;
            }
            if (out_plan->n_ops >= INFO_ORTH_LIFT_MAX_OPS) {
                return false;
            }
            work[i] = tx;
            work[j] = ty;
            out_plan->ops[out_plan->n_ops].i = (uint8_t)i;
            out_plan->ops[out_plan->n_ops].j = (uint8_t)j;
            out_plan->ops[out_plan->n_ops].p_q16 = p_q16;
            out_plan->ops[out_plan->n_ops].u_q16 = u_q16;
            out_plan->n_ops++;
        }
    }
    return true;
}

bool info_orth_lifting_fit_batch_ring0(const int64_t *vecs, uint32_t n_vecs, uint32_t n,
                                       uint32_t max_ops, int64_t *work,
                                       info_orth_lift_plan_t *out_plan) {
    if (vecs == NULL || out_plan == NULL || work == NULL || n_vecs == 0U || !ol_is_pow2_n(n)) {
        return false;
    }
    if (max_ops > INFO_ORTH_LIFT_MAX_OPS) {
        max_ops = INFO_ORTH_LIFT_MAX_OPS;
    }
    if (n_vecs == 1U) {
        return info_orth_lifting_fit_ring0(vecs, n, out_plan);
    }

    size_t total_elems = (size_t)n_vecs * (size_t)n;
    for (size_t idx = 0U; idx < total_elems; ++idx) {
        work[idx] = vecs[idx];
    }

    out_plan->n = n;
    out_plan->n_ops = 0U;

    /* Pass 1: O(log n)-depth butterfly Jacobi stages aligning dominant mode into lane 0. */
    for (uint32_t step = 1U; step < n && out_plan->n_ops < max_ops; step <<= 1U) {
        uint32_t stride = step << 1U;
        for (uint32_t base = 0U; base < n && out_plan->n_ops < max_ops; base += stride) {
            uint32_t i = base;
            uint32_t j = base + step;
            int32_t p_q16 = 0;
            int32_t u_q16 = 0;
            if (!ol_fit_jacobi_pair(work, n_vecs, n, i, j, &p_q16, &u_q16, NULL)) {
                return false;
            }
            if (p_q16 == 0 && u_q16 == 0) {
                continue;
            }
            if (!ol_apply_op_batch(work, n_vecs, n, i, j, p_q16, u_q16)) {
                continue;
            }
            out_plan->ops[out_plan->n_ops].i = (uint8_t)i;
            out_plan->ops[out_plan->n_ops].j = (uint8_t)j;
            out_plan->ops[out_plan->n_ops].p_q16 = p_q16;
            out_plan->ops[out_plan->n_ops].u_q16 = u_q16;
            out_plan->n_ops++;
        }
    }

    /* Pass 2: Greedy Jacobi covariance-annihilation sweeps up to max_ops
     * to compact remaining secondary/low-rank modes into leading coordinates. */
    while (out_plan->n_ops < max_ops) {
        ol_u128 best_gij = (ol_u128)0;
        uint32_t best_i = 0U;
        uint32_t best_j = 0U;
        int32_t best_p = 0;
        int32_t best_u = 0;
        bool found = false;

        for (uint32_t i = 0U; i < n; ++i) {
            for (uint32_t j = i + 1U; j < n; ++j) {
                int32_t p_q16 = 0;
                int32_t u_q16 = 0;
                ol_u128 gij_abs = (ol_u128)0;
                if (!ol_fit_jacobi_pair(work, n_vecs, n, i, j, &p_q16, &u_q16, &gij_abs)) {
                    return false;
                }
                if (p_q16 == 0 && u_q16 == 0) {
                    continue;
                }
                if (!found || gij_abs > best_gij) {
                    best_gij = gij_abs;
                    best_i = i;
                    best_j = j;
                    best_p = p_q16;
                    best_u = u_q16;
                    found = true;
                }
            }
        }
        if (!found || best_gij == (ol_u128)0) {
            break;
        }
        if (!ol_apply_op_batch(work, n_vecs, n, best_i, best_j, best_p, best_u)) {
            break;
        }
        out_plan->ops[out_plan->n_ops].i = (uint8_t)best_i;
        out_plan->ops[out_plan->n_ops].j = (uint8_t)best_j;
        out_plan->ops[out_plan->n_ops].p_q16 = best_p;
        out_plan->ops[out_plan->n_ops].u_q16 = best_u;
        out_plan->n_ops++;
    }

    return true;
}

bool info_orth_lifting_fwd_ring0(int64_t *vec, uint32_t n, const info_orth_lift_plan_t *plan) {
    if (vec == NULL || plan == NULL || !ol_is_pow2_n(n) || plan->n != n ||
        plan->n_ops > INFO_ORTH_LIFT_MAX_OPS) {
        return false;
    }
    for (uint32_t s = 0U; s < plan->n_ops; ++s) {
        uint32_t i = (uint32_t)plan->ops[s].i;
        uint32_t j = (uint32_t)plan->ops[s].j;
        if (i >= n || j >= n || i == j) {
            return false;
        }
        if (!info_orth_lift_step_fwd_ring0(&vec[i], &vec[j], plan->ops[s].p_q16,
                                           plan->ops[s].u_q16)) {
            return false;
        }
    }
    return true;
}

bool info_orth_lifting_inv_ring0(int64_t *vec, uint32_t n, const info_orth_lift_plan_t *plan) {
    if (vec == NULL || plan == NULL || !ol_is_pow2_n(n) || plan->n != n ||
        plan->n_ops > INFO_ORTH_LIFT_MAX_OPS) {
        return false;
    }
    for (uint32_t step = 0U; step < plan->n_ops; ++step) {
        uint32_t s = plan->n_ops - 1U - step;
        uint32_t i = (uint32_t)plan->ops[s].i;
        uint32_t j = (uint32_t)plan->ops[s].j;
        if (i >= n || j >= n || i == j) {
            return false;
        }
        if (!info_orth_lift_step_inv_ring0(&vec[i], &vec[j], plan->ops[s].p_q16,
                                           plan->ops[s].u_q16)) {
            return false;
        }
    }
    return true;
}

bool info_orth_lifting_topk_energy_ring0(const int64_t *vec, uint32_t n, uint32_t k,
                                         info_orth_lift_u128_t *out_topk,
                                         info_orth_lift_u128_t *out_total) {
    if (vec == NULL || out_topk == NULL || out_total == NULL || n == 0U ||
        n > INFO_ORTH_LIFT_MAX_N) {
        return false;
    }
    if (k > n) {
        k = n;
    }
    ol_u128 sq[INFO_ORTH_LIFT_MAX_N];
    ol_u128 total = (ol_u128)0;
    for (uint32_t i = 0U; i < n; ++i) {
        uint64_t a = ol_abs_u64(vec[i]);
        ol_u128 s = (ol_u128)a * (ol_u128)a;
        sq[i] = s;
        if (!ol_u128_add_checked(total, s, &total)) {
            return false;
        }
    }
    /* Selection sort top-k largest energies (n <= 64, branch-light, zero heap). */
    ol_u128 topk = (ol_u128)0;
    for (uint32_t i = 0U; i < k; ++i) {
        uint32_t best = i;
        for (uint32_t j = i + 1U; j < n; ++j) {
            if (sq[j] > sq[best]) {
                best = j;
            }
        }
        ol_u128 tmp = sq[i];
        sq[i] = sq[best];
        sq[best] = tmp;
        topk += sq[i];
    }
    out_topk->lo = (uint64_t)topk;
    out_topk->hi = (uint64_t)(topk >> 64U);
    out_total->lo = (uint64_t)total;
    out_total->hi = (uint64_t)(total >> 64U);
    return true;
}

uint32_t info_orth_lifting_selftest_ring0(void) {
    /* 1. Verify exact match with Lean witness (300, 400, 150, 200) -> (559, 0, 0, 0). */
    const int64_t witness[4] = {300, 400, 150, 200};
    int64_t buf[4] = {300, 400, 150, 200};
    info_orth_lift_plan_t plan;
    plan.n = 4U;
    plan.n_ops = 3U;
    plan.ops[0].i = 0U;
    plan.ops[0].j = 1U;
    plan.ops[0].p_q16 = 32768;
    plan.ops[0].u_q16 = -52429;
    plan.ops[1].i = 2U;
    plan.ops[1].j = 3U;
    plan.ops[1].p_q16 = 32768;
    plan.ops[1].u_q16 = -52429;
    plan.ops[2].i = 0U;
    plan.ops[2].j = 2U;
    plan.ops[2].p_q16 = 15471;
    plan.ops[2].u_q16 = -29309;

    if (!info_orth_lifting_fwd_ring0(buf, 4U, &plan)) {
        return 1U;
    }
    if (buf[0] != 559 || buf[1] != 0 || buf[2] != 0 || buf[3] != 0) {
        return 2U;
    }
    if (!info_orth_lifting_inv_ring0(buf, 4U, &plan)) {
        return 3U;
    }
    for (uint32_t i = 0U; i < 4U; ++i) {
        if (buf[i] != witness[i]) {
            return 4U;
        }
    }

    /* 2. Verify automatic fitting achieves 100% Top-1 compaction on witness and exact inverse. */
    info_orth_lift_plan_t auto_plan;
    if (!info_orth_lifting_fit_ring0(witness, 4U, &auto_plan)) {
        return 5U;
    }
    if (!info_orth_lifting_fwd_ring0(buf, 4U, &auto_plan)) {
        return 6U;
    }
    info_orth_lift_u128_t top1;
    info_orth_lift_u128_t total;
    if (!info_orth_lifting_topk_energy_ring0(buf, 4U, 1U, &top1, &total)) {
        return 7U;
    }
    if (top1.hi != total.hi || top1.lo != total.lo) {
        return 8U;
    }
    if (!info_orth_lifting_inv_ring0(buf, 4U, &auto_plan)) {
        return 9U;
    }
    for (uint32_t i = 0U; i < 4U; ++i) {
        if (buf[i] != witness[i]) {
            return 10U;
        }
    }

    /* 3. Verify 16-lane correlated vector fit & lossless roundtrip. */
    int64_t v16[16];
    int64_t orig16[16];
    for (uint32_t i = 0U; i < 16U; ++i) {
        int64_t val = (int64_t)((i + 1U) * 1000U) - 8500;
        v16[i] = val;
        orig16[i] = val;
    }
    if (!info_orth_lifting_fit_ring0(v16, 16U, &auto_plan)) {
        return 11U;
    }
    if (!info_orth_lifting_fwd_ring0(v16, 16U, &auto_plan)) {
        return 12U;
    }
    if (!info_orth_lifting_inv_ring0(v16, 16U, &auto_plan)) {
        return 13U;
    }
    for (uint32_t i = 0U; i < 16U; ++i) {
        if (v16[i] != orig16[i]) {
            return 14U;
        }
    }
    return 0U;
}
