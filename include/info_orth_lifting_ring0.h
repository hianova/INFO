/* SPDX-License-Identifier: MIT */
#ifndef INFO_ORTH_LIFTING_RING0_H
#define INFO_ORTH_LIFTING_RING0_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * INFO_ORTH_LIFTING_RING0 — Reversible Integer Orthogonal Lifting Rotations
 * ============================================================================
 * Freestanding Pure-GPR C17 implementation of exact-invertible 3-step integer
 * Givens lifting rotations with Q16 shift-only rounding, O(log n)-depth
 * butterfly schedules (n <= 64), and pure-GPR integer angle / Jacobi covariance
 * fitting for correlated and low-rank integer weight blocks.
 *
 * Guarantees:
 *   - 100% lossless bit-for-bit forward/inverse roundtrip (zero rounding drift)
 *   - Zero floating point, zero SIMD, zero hardware division (udiv/sdiv)
 *   - Zero libc, zero heap allocation, strict NSW-clean arithmetic
 * ============================================================================ */

#define INFO_ORTH_LIFT_MAX_N    64U
#define INFO_ORTH_LIFT_MAX_LOG2 6U
#define INFO_ORTH_LIFT_Q_SHIFT  16U
#define INFO_ORTH_LIFT_Q_ONE    INT32_C(65536)
#define INFO_ORTH_LIFT_MAX_OPS  192U

typedef struct {
    uint64_t lo;
    uint64_t hi;
} info_orth_lift_u128_t;

typedef struct {
    uint8_t i;
    uint8_t j;
    int32_t p_q16;
    int32_t u_q16;
} info_orth_lift_op_t;

typedef struct {
    uint32_t n;
    uint32_t n_ops;
    info_orth_lift_op_t ops[INFO_ORTH_LIFT_MAX_OPS];
} info_orth_lift_plan_t;

/* Single 3-step integer lifting Givens rotation with Q16 shift-only rounding. */
bool info_orth_lift_step_fwd_ring0(int64_t *x, int64_t *y, int32_t p_q16, int32_t u_q16);
bool info_orth_lift_step_inv_ring0(int64_t *x, int64_t *y, int32_t p_q16, int32_t u_q16);

/* Fit one Q16 3-step lifting rotation aligning (a, b) onto the first axis
 * with |p_q16| <= 65536 and |u_q16| <= 65536 (zero FP, zero hardware div). */
bool info_orth_lift_fit_pair_ring0(int64_t a, int64_t b, int32_t *out_p_q16, int32_t *out_u_q16);

/* Fit an O(log n)-depth butterfly lifting plan for a single vector.
 * n must be a power of 2 in [2, INFO_ORTH_LIFT_MAX_N]. */
bool info_orth_lifting_fit_ring0(const int64_t *vec, uint32_t n, info_orth_lift_plan_t *out_plan);

/* Fit a shared lifting plan across a batch of n_vecs correlated vectors of length n
 * using pure-GPR 2x2 Jacobi covariance diagonalization (binary-tree butterfly pass
 * followed by optional greedy max-|g_ij| passes up to max_ops).
 * Caller supplies work[n_vecs * n] scratch buffer (zero heap allocation). */
bool info_orth_lifting_fit_batch_ring0(const int64_t *vecs, uint32_t n_vecs, uint32_t n,
                                       uint32_t max_ops, int64_t *work,
                                       info_orth_lift_plan_t *out_plan);

/* Exact bit-for-bit forward and inverse lifting transforms. */
bool info_orth_lifting_fwd_ring0(int64_t *vec, uint32_t n, const info_orth_lift_plan_t *plan);
bool info_orth_lifting_inv_ring0(int64_t *vec, uint32_t n, const info_orth_lift_plan_t *plan);

/* Pure-GPR exact top-k and total squared energy (returns false on u128 overflow). */
bool info_orth_lifting_topk_energy_ring0(const int64_t *vec, uint32_t n, uint32_t k,
                                         info_orth_lift_u128_t *out_topk,
                                         info_orth_lift_u128_t *out_total);

/* Built-in Ring-0 self-test (returns 0 on PASS, nonzero failure code otherwise). */
uint32_t info_orth_lifting_selftest_ring0(void);

#ifdef __cplusplus
}
#endif

#endif /* INFO_ORTH_LIFTING_RING0_H */
