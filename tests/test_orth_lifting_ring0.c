/* SPDX-License-Identifier: MIT */
#include "info.h"
#include "info_orth_lifting_ring0.h"
#include "info_superpos_ring0.h"
#include "info_unitary_ring0.h"

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

__extension__ typedef unsigned __int128 test_u128;

static int g_failures = 0;

#define CHECK(cond, msg)                                                      \
    do {                                                                      \
        if (!(cond)) {                                                        \
            fprintf(stderr, "FAIL [%s:%d]: %s\n", __FILE__, __LINE__, (msg)); \
            g_failures++;                                                     \
        }                                                                     \
    } while (0)

static uint64_t lcg_next(uint64_t *state) {
    *state = (*state * UINT64_C(6364136223846793005)) + UINT64_C(1442695040888963407);
    return *state;
}

static test_u128 u128_from_pair(info_orth_lift_u128_t v) {
    return ((test_u128)v.hi << 64U) | (test_u128)v.lo;
}

/* Exact cross-multiplied comparison: a_num/a_den > b_num/b_den without FP/division.
 * Scales down both fractions by right shift if products could exceed u128. */
static bool frac_strictly_greater(test_u128 a_num, test_u128 a_den, test_u128 b_num,
                                  test_u128 b_den) {
    if (a_den == (test_u128)0 || b_den == (test_u128)0) {
        return false;
    }
    test_u128 limit = ((test_u128)1) << 63U;
    while (a_den >= limit || b_den >= limit || a_num >= limit || b_num >= limit) {
        a_num >>= 1U;
        a_den >>= 1U;
        b_num >>= 1U;
        b_den >>= 1U;
    }
    return (a_num * b_den) > (b_num * a_den);
}

/* Compute basis points (0..10000) using shift-and-subtract (zero FP, zero div). */
static uint32_t ratio_bp(test_u128 num, test_u128 den) {
    if (den == (test_u128)0) {
        return 0U;
    }
    while (den >= ((test_u128)1 << 110U)) {
        num >>= 1U;
        den >>= 1U;
    }
    test_u128 scaled = num * (test_u128)10000U;
    test_u128 q = (test_u128)0;
    test_u128 bit = (test_u128)1;
    while ((den << 1U) > den && (den << 1U) <= scaled) {
        den <<= 1U;
        bit <<= 1U;
    }
    while (bit != (test_u128)0) {
        if (scaled >= den) {
            scaled -= den;
            q |= bit;
        }
        den >>= 1U;
        bit >>= 1U;
    }
    return (uint32_t)q;
}

static uint32_t log2_exact(uint32_t n) {
    uint32_t l = 0U;
    while ((UINT32_C(1) << l) < n) {
        l++;
    }
    return l;
}

static void test_builtin_and_lean_witness(void) {
    CHECK(info_orth_lifting_selftest_ring0() == 0U, "built-in selftest must return 0");

    /* Exact match against Lean theorem `witness_transforms_exact` &
     * `adaptive_lifting_beats_walsh_topk`. */
    const int64_t witness[4] = {300, 400, 150, 200};
    int64_t w_buf[4] = {300, 400, 150, 200};
    int64_t l_buf[4] = {300, 400, 150, 200};

    info_orth_lift_plan_t plan;
    memset(&plan, 0, sizeof(plan));
    plan.n = 4U;
    plan.n_ops = 3U;
    plan.ops[0] = (info_orth_lift_op_t){0U, 1U, 32768, -52429};
    plan.ops[1] = (info_orth_lift_op_t){2U, 3U, 32768, -52429};
    plan.ops[2] = (info_orth_lift_op_t){0U, 2U, 15471, -29309};

    CHECK(info_orth_lifting_fwd_ring0(l_buf, 4U, &plan), "witness fwd succeeds");
    CHECK(l_buf[0] == 559 && l_buf[1] == 0 && l_buf[2] == 0 && l_buf[3] == 0,
          "witness lifted coefficients match Lean (559, 0, 0, 0)");

    CHECK(flow_fwht_i64(w_buf, 2U), "witness FWHT succeeds");
    CHECK(w_buf[0] == 1050 && w_buf[1] == -150 && w_buf[2] == 350 && w_buf[3] == -50,
          "witness FWHT coefficients match Lean (1050, -150, 350, -50)");

    info_orth_lift_u128_t l_top1, l_tot, w_top1, w_tot, l_top2, w_top2;
    CHECK(info_orth_lifting_topk_energy_ring0(l_buf, 4U, 1U, &l_top1, &l_tot), "l_top1");
    CHECK(info_orth_lifting_topk_energy_ring0(w_buf, 4U, 1U, &w_top1, &w_tot), "w_top1");
    CHECK(info_orth_lifting_topk_energy_ring0(l_buf, 4U, 2U, &l_top2, &l_tot), "l_top2");
    CHECK(info_orth_lifting_topk_energy_ring0(w_buf, 4U, 2U, &w_top2, &w_tot), "w_top2");

    CHECK(u128_from_pair(l_top1) == u128_from_pair(l_tot), "lifted witness top-1 is 100%");
    CHECK(frac_strictly_greater(u128_from_pair(l_top1), u128_from_pair(l_tot),
                                u128_from_pair(w_top1), u128_from_pair(w_tot)),
          "lifted witness strictly beats FWHT on Top-1");
    CHECK(frac_strictly_greater(u128_from_pair(l_top2), u128_from_pair(l_tot),
                                u128_from_pair(w_top2), u128_from_pair(w_tot)),
          "lifted witness strictly beats FWHT on Top-2");

    CHECK(info_orth_lifting_inv_ring0(l_buf, 4U, &plan), "witness inv succeeds");
    for (uint32_t i = 0U; i < 4U; ++i) {
        CHECK(l_buf[i] == witness[i], "witness exact roundtrip");
    }
}

static void test_roundtrip_stress_and_edges(void) {
    /* 1. Validation & overflow safety */
    int64_t x = INT64_MAX;
    int64_t y = INT64_MAX;
    CHECK(!info_orth_lift_step_fwd_ring0(&x, &y, INFO_ORTH_LIFT_Q_ONE, -INFO_ORTH_LIFT_Q_ONE),
          "INT64_MAX overflow rejected cleanly");
    CHECK(!info_orth_lift_step_fwd_ring0(NULL, &y, 0, 0), "NULL x rejected");
    CHECK(!info_orth_lift_step_fwd_ring0(&x, &y, INFO_ORTH_LIFT_Q_ONE + 1, 0),
          "out-of-range p_q16 rejected");
    CHECK(!info_orth_lift_step_inv_ring0(&x, &y, 0, -INFO_ORTH_LIFT_Q_ONE - 1),
          "out-of-range u_q16 rejected");

    info_orth_lift_plan_t bad_plan;
    memset(&bad_plan, 0, sizeof(bad_plan));
    int64_t tmp4[4] = {1, 2, 3, 4};
    CHECK(!info_orth_lifting_fit_ring0(tmp4, 3U, &bad_plan), "non-pow2 n=3 rejected");
    CHECK(!info_orth_lifting_fit_ring0(tmp4, 1U, &bad_plan), "n=1 rejected");
    CHECK(!info_orth_lifting_fit_ring0(tmp4, 128U, &bad_plan), "n=128 rejected");
    bad_plan.n = 4U;
    bad_plan.n_ops = 1U;
    bad_plan.ops[0] = (info_orth_lift_op_t){2U, 2U, 1000, -1000};
    CHECK(!info_orth_lifting_fwd_ring0(tmp4, 4U, &bad_plan), "self-pair i==j rejected");

    /* 2. Boundary coefficient pair roundtrips including +/-65536 and negative/large values */
    const int64_t vals[] = {0,
                            1,
                            -1,
                            300,
                            -400,
                            INT32_MAX,
                            INT32_MIN,
                            INT64_C(1000000000000),
                            -INT64_C(1000000000000),
                            INT64_C(1) << 45,
                            -(INT64_C(1) << 45)};
    const int32_t coeffs[] = {-INFO_ORTH_LIFT_Q_ONE, -52429, -32768, -1, 0, 1, 15471, 32768,
                              INFO_ORTH_LIFT_Q_ONE};
    size_t n_vals = sizeof(vals) / sizeof(vals[0]);
    size_t n_coeffs = sizeof(coeffs) / sizeof(coeffs[0]);

    for (size_t a = 0U; a < n_vals; ++a) {
        for (size_t b = 0U; b < n_vals; ++b) {
            for (size_t ci = 0U; ci < n_coeffs; ++ci) {
                int32_t p = coeffs[ci];
                int32_t u = coeffs[n_coeffs - 1U - ci];
                int64_t px = vals[a];
                int64_t py = vals[b];
                if (info_orth_lift_step_fwd_ring0(&px, &py, p, u)) {
                    CHECK(info_orth_lift_step_inv_ring0(&px, &py, p, u), "step inv succeeds");
                    CHECK(px == vals[a] && py == vals[b], "step bit-exact roundtrip");
                }
            }
        }
    }

    /* 3. Random & stress vectors across n = 2, 4, 8, 16, 32, 64 */
    const uint32_t dims[] = {2U, 4U, 8U, 16U, 32U, 64U};
    uint64_t rng = UINT64_C(0x9E3779B97F4A7C15);

    for (size_t di = 0U; di < sizeof(dims) / sizeof(dims[0]); ++di) {
        uint32_t n = dims[di];
        int64_t orig[INFO_ORTH_LIFT_MAX_N];
        int64_t work[INFO_ORTH_LIFT_MAX_N];
        info_orth_lift_plan_t plan;

        /* Case A: all zeros */
        memset(orig, 0, sizeof(orig));
        memset(work, 0, sizeof(work));
        CHECK(info_orth_lifting_fit_ring0(orig, n, &plan), "zero vector fit");
        CHECK(plan.n_ops == 0U, "zero vector produces 0 ops");
        CHECK(info_orth_lifting_fwd_ring0(work, n, &plan), "zero vector fwd");
        CHECK(info_orth_lifting_inv_ring0(work, n, &plan), "zero vector inv");
        CHECK(memcmp(work, orig, (size_t)n * sizeof(int64_t)) == 0, "zero vector exact");

        /* Case B: 20 pseudo-random stress vectors (mixed small, negative, large int32/int48) */
        for (uint32_t trial = 0U; trial < 20U; ++trial) {
            for (uint32_t i = 0U; i < n; ++i) {
                uint64_t r = lcg_next(&rng);
                if (trial < 10U) {
                    /* Signed 32-bit full magnitude */
                    orig[i] = (int64_t)(int32_t)(r >> 32U);
                } else {
                    /* Signed 46-bit large magnitude */
                    int64_t mag = (int64_t)(r >> 18U);
                    orig[i] = ((r & 1U) != 0U) ? -mag : mag;
                }
                work[i] = orig[i];
            }
            CHECK(info_orth_lifting_fit_ring0(orig, n, &plan), "stress fit");
            CHECK(plan.n_ops <= n - 1U, "single-vector butterfly uses <= n-1 ops");
            CHECK(info_orth_lifting_fwd_ring0(work, n, &plan), "stress fwd");

            /* Verify single-vector butterfly concentrates nearly all energy in lane 0 */
            info_orth_lift_u128_t top1, total;
            CHECK(info_orth_lifting_topk_energy_ring0(work, n, 1U, &top1, &total), "stress top1");
            uint32_t bp = ratio_bp(u128_from_pair(top1), u128_from_pair(total));
            CHECK(bp >= 9990U, "single-vector butterfly compacts >= 99.90% energy into Top-1");

            CHECK(info_orth_lifting_inv_ring0(work, n, &plan), "stress inv");
            for (uint32_t i = 0U; i < n; ++i) {
                CHECK(work[i] == orig[i], "stress bit-exact roundtrip");
            }
        }
    }
}

static void run_compaction_bench(const char *name, const int64_t *block, uint32_t n_vecs,
                                 uint32_t n, uint32_t k_check, uint32_t max_ops) {
    int64_t scratch[64U * 64U];
    info_orth_lift_plan_t plan;

    CHECK((size_t)n_vecs * (size_t)n <= sizeof(scratch) / sizeof(scratch[0]), "scratch fits");
    CHECK(info_orth_lifting_fit_batch_ring0(block, n_vecs, n, max_ops, scratch, &plan),
          "batch fit succeeds");

    test_u128 fwht_topk_sum = (test_u128)0;
    test_u128 fwht_tot_sum = (test_u128)0;
    test_u128 lift_topk_sum = (test_u128)0;
    test_u128 lift_tot_sum = (test_u128)0;

    uint32_t log2_n = log2_exact(n);

    for (uint32_t r = 0U; r < n_vecs; ++r) {
        const int64_t *src = block + (size_t)r * (size_t)n;
        int64_t w_vec[INFO_ORTH_LIFT_MAX_N];
        int64_t l_vec[INFO_ORTH_LIFT_MAX_N];
        for (uint32_t c = 0U; c < n; ++c) {
            w_vec[c] = src[c];
            l_vec[c] = src[c];
        }

        CHECK(flow_fwht_i64(w_vec, log2_n), "bench FWHT fwd");
        CHECK(info_orth_lifting_fwd_ring0(l_vec, n, &plan), "bench lift fwd");

        info_orth_lift_u128_t wt, wtot, lt, ltot;
        CHECK(info_orth_lifting_topk_energy_ring0(w_vec, n, k_check, &wt, &wtot), "fwht topk");
        CHECK(info_orth_lifting_topk_energy_ring0(l_vec, n, k_check, &lt, &ltot), "lift topk");
        fwht_topk_sum += u128_from_pair(wt);
        fwht_tot_sum += u128_from_pair(wtot);
        lift_topk_sum += u128_from_pair(lt);
        lift_tot_sum += u128_from_pair(ltot);

        /* Verify 100% lossless bit-exact inversion on every row. */
        CHECK(info_orth_lifting_inv_ring0(l_vec, n, &plan), "bench lift inv");
        for (uint32_t c = 0U; c < n; ++c) {
            CHECK(l_vec[c] == src[c], "bench bit-exact roundtrip");
        }
    }

    uint32_t fwht_bp = ratio_bp(fwht_topk_sum, fwht_tot_sum);
    uint32_t lift_bp = ratio_bp(lift_topk_sum, lift_tot_sum);
    printf(
        "[bench] %-22s (m=%2u n=%2u k=%u ops=%3u): FWHT=%2u.%02u%%  Lift=%2u.%02u%%  (+%u.%02u%%)\n",
        name, n_vecs, n, k_check, plan.n_ops, fwht_bp / 100U, fwht_bp % 100U, lift_bp / 100U,
        lift_bp % 100U, (lift_bp > fwht_bp ? (lift_bp - fwht_bp) : 0U) / 100U,
        (lift_bp > fwht_bp ? (lift_bp - fwht_bp) : 0U) % 100U);

    CHECK(frac_strictly_greater(lift_topk_sum, lift_tot_sum, fwht_topk_sum, fwht_tot_sum),
          "adaptive integer lifting must strictly beat fixed FWHT on Top-k energy compaction");
}

static void test_energy_compaction_benchmarks(void) {
    uint64_t rng = UINT64_C(0xD1B54A32D192ED03);

    /* Block A: Rank-1 correlated 16x16 weight block with non-Walsh principal direction. */
    {
        const uint32_t m = 16U, n = 16U;
        int64_t u[16] = {17, 43, -29, 61, 13, -53, 37, 19, -41, 23, 59, -11, 31, -47, 7, 29};
        int64_t block[16U * 16U];
        for (uint32_t r = 0U; r < m; ++r) {
            int64_t gain = (int64_t)(r + 1U) * 100 - 850;
            for (uint32_t c = 0U; c < n; ++c) {
                block[r * n + c] = gain * u[c];
            }
        }
        run_compaction_bench("rank1_16x16", block, m, n, 1U, 32U);
    }

    /* Block B: Rank-2 correlated 16x16 weight block with small integer noise. */
    {
        const uint32_t m = 16U, n = 16U;
        int64_t u1[16] = {30, 45, 55, 40, 20, -10, -35, -50, -45, -25, 5, 30, 50, 40, 15, -20};
        int64_t u2[16] = {-40, -15, 25, 50, 35, -5, -45, -30, 15, 50, 25, -20, -45, -10, 30, 40};
        int64_t block[16U * 16U];
        for (uint32_t r = 0U; r < m; ++r) {
            int64_t a1 = (int64_t)((lcg_next(&rng) >> 48U) % 200U) - 100;
            int64_t a2 = (int64_t)((lcg_next(&rng) >> 48U) % 120U) - 60;
            for (uint32_t c = 0U; c < n; ++c) {
                int64_t noise = (int64_t)((lcg_next(&rng) >> 56U) % 7U) - 3;
                block[r * n + c] = a1 * u1[c] + a2 * u2[c] + noise;
            }
        }
        run_compaction_bench("rank2_noisy_16x16", block, m, n, 2U, 96U);
    }

    /* Block C: Rank-2 correlated 8x64 block matching ISP1 block width (N=64). */
    {
        const uint32_t m = 8U, n = 64U;
        int64_t u1[64];
        int64_t u2[64];
        for (uint32_t c = 0U; c < n; ++c) {
            /* Smooth asymmetric linear + quadratic basis shapes (non-Walsh). */
            int64_t t = (int64_t)c - 32;
            u1[c] = 3 * t + (t * t) / 16 - 40;
            u2[c] = ((c % 5U) < 3U ? 1 : -1) * (40 - (int64_t)c);
        }
        int64_t block[8U * 64U];
        for (uint32_t r = 0U; r < m; ++r) {
            int64_t a1 = (int64_t)(r * 30U) + 40;
            int64_t a2 = ((r & 1U) != 0U) ? -25 : 35;
            for (uint32_t c = 0U; c < n; ++c) {
                block[r * n + c] = a1 * u1[c] + a2 * u2[c];
            }
        }
        run_compaction_bench("rank2_isp1_8x64", block, m, n, 2U, 192U);
    }

    /* Block D: Ramp / tilted correlated 32x16 block (Top-1 check). */
    {
        const uint32_t m = 32U, n = 16U;
        int64_t block[32U * 16U];
        for (uint32_t r = 0U; r < m; ++r) {
            int64_t slope = (int64_t)((lcg_next(&rng) >> 48U) % 160U) + 40;
            int64_t phase = (int64_t)((lcg_next(&rng) >> 52U) % 9U) - 4;
            for (uint32_t c = 0U; c < n; ++c) {
                int64_t x = (int64_t)c - 5;
                block[r * n + c] = slope * (x * x + 4 * x) + phase * (int64_t)c;
            }
        }
        run_compaction_bench("tilted_ramp_32x16", block, m, n, 1U, 48U);
    }
}

static uint64_t zigzag_enc_i64(int64_t v) {
    uint64_t u = (uint64_t)v;
    uint64_t mask = (uint64_t)0 - (u >> 63U);
    return (u << 1U) ^ mask;
}

static int64_t zigzag_dec_i64(uint64_t z) {
    uint64_t mask = (uint64_t)0 - (z & UINT64_C(1));
    return (int64_t)((z >> 1U) ^ mask);
}

static size_t put_varint(uint8_t *dst, size_t pos, size_t cap, uint64_t v) {
    while (pos < cap) {
        uint8_t b = (uint8_t)(v & UINT64_C(0x7F));
        v >>= 7U;
        if (v != UINT64_C(0)) {
            dst[pos++] = (uint8_t)(b | UINT8_C(0x80));
        } else {
            dst[pos++] = b;
            return pos;
        }
    }
    return 0U;
}

static size_t get_varint(const uint8_t *src, size_t len, size_t pos, uint64_t *out_v) {
    uint64_t v = UINT64_C(0);
    uint32_t shift = 0U;
    while (pos < len && shift < 70U) {
        uint8_t b = src[pos++];
        v |= ((uint64_t)(b & UINT8_C(0x7F))) << shift;
        if ((b & UINT8_C(0x80)) == UINT8_C(0)) {
            *out_v = v;
            return pos;
        }
        shift += 7U;
    }
    return 0U;
}

static info_codec_ws_t g_e2e_ws;
static uint8_t g_e2e_raw[16384];
static uint8_t g_e2e_var[65536];
static uint8_t g_e2e_cmp[65536];
static uint8_t g_e2e_dec[65536];
static uint8_t g_e2e_isp[32768];
static int16_t g_e2e_isp_dec[8192];

/* End-to-end lossless compression benchmark comparing:
 *   1. Raw INF1 (info_compress on raw int16_t LE bytes)
 *   2. ISP1 (info_dualbasis_encode Time/Walsh/Z[i]-V MDL)
 *   3. OrthLifting + Column-Major ZigZag Varint + INF1 (including full serialized plan bytes)
 * Verifies 100% bit-exact lossless roundtrip for all three codecs. */
static void run_e2e_codec_bench(const char *label, const int16_t *samples, uint32_t m, uint32_t n,
                                uint32_t max_ops, bool require_win) {
    const size_t total_elems = (size_t)m * (size_t)n;
    const size_t raw_bytes = total_elems * 2U;
    CHECK(total_elems <= 8192U && raw_bytes <= sizeof(g_e2e_raw), "e2e buffer bounds");

    for (size_t i = 0U; i < total_elems; ++i) {
        uint16_t u = (uint16_t)samples[i];
        g_e2e_raw[i * 2U] = (uint8_t)(u & UINT16_C(0xFF));
        g_e2e_raw[i * 2U + 1U] = (uint8_t)(u >> 8U);
    }

    /* 1. Raw INF1 */
    size_t inf1_bytes =
        info_compress(&g_e2e_ws, g_e2e_raw, raw_bytes, g_e2e_cmp, sizeof(g_e2e_cmp), 0U);
    CHECK(inf1_bytes > 0U, "e2e raw INF1 compress");
    size_t inf1_dec = info_decompress(&g_e2e_ws, g_e2e_cmp, inf1_bytes, g_e2e_dec, raw_bytes);
    CHECK(inf1_dec == raw_bytes && memcmp(g_e2e_dec, g_e2e_raw, raw_bytes) == 0,
          "e2e raw INF1 roundtrip exact");

    /* 2. ISP1 Dual-Basis MDL */
    info_dualbasis_stats_t isp_st;
    size_t isp1_bytes =
        info_dualbasis_encode(samples, total_elems, g_e2e_isp, sizeof(g_e2e_isp), &isp_st);
    CHECK(isp1_bytes > 0U, "e2e ISP1 compress");
    size_t isp1_dec = info_dualbasis_decode(g_e2e_isp, isp1_bytes, g_e2e_isp_dec, total_elems);
    CHECK(isp1_dec == total_elems && memcmp(g_e2e_isp_dec, samples, raw_bytes) == 0,
          "e2e ISP1 roundtrip exact");

    /* 3. OrthLifting + Column-Major ZigZag Varint + INF1 */
    static int64_t x64[8192];
    static int64_t work[8192];
    static int64_t y64[8192];
    for (size_t i = 0U; i < total_elems; ++i) {
        x64[i] = (int64_t)samples[i];
    }

    info_orth_lift_plan_t plan;
    bool fit_ok = info_orth_lifting_fit_batch_ring0(x64, m, n, max_ops, work, &plan);
    CHECK(fit_ok, "e2e OrthLifting fit_batch");
    if (!fit_ok) {
        return;
    }

    for (uint32_t r = 0U; r < m; ++r) {
        memcpy(y64 + (size_t)r * (size_t)n, x64 + (size_t)r * (size_t)n,
               (size_t)n * sizeof(int64_t));
        CHECK(info_orth_lifting_fwd_ring0(y64 + (size_t)r * (size_t)n, n, &plan),
              "e2e OrthLifting fwd");
    }

    /* Serialize compact lossless payload: [plan header + ops] + [col-major zigzag varints] */
    size_t pos = 0U;
    g_e2e_var[pos++] = (uint8_t)n;
    g_e2e_var[pos++] = (uint8_t)plan.n_ops;
    for (uint32_t k = 0U; k < plan.n_ops; ++k) {
        g_e2e_var[pos++] = plan.ops[k].i;
        g_e2e_var[pos++] = plan.ops[k].j;
        pos = put_varint(g_e2e_var, pos, sizeof(g_e2e_var),
                         zigzag_enc_i64((int64_t)plan.ops[k].p_q16));
        pos = put_varint(g_e2e_var, pos, sizeof(g_e2e_var),
                         zigzag_enc_i64((int64_t)plan.ops[k].u_q16));
        CHECK(pos > 0U, "e2e varint plan pack");
    }
    const size_t plan_raw_bytes = pos;

    for (uint32_t c = 0U; c < n; ++c) {
        for (uint32_t r = 0U; r < m; ++r) {
            uint64_t zz = zigzag_enc_i64(y64[(size_t)r * (size_t)n + (size_t)c]);
            pos = put_varint(g_e2e_var, pos, sizeof(g_e2e_var), zz);
            CHECK(pos > 0U, "e2e varint coeff pack");
        }
    }
    const size_t var_total = pos;
    size_t lift_inf1_bytes =
        info_compress(&g_e2e_ws, g_e2e_var, var_total, g_e2e_cmp, sizeof(g_e2e_cmp), 0U);
    CHECK(lift_inf1_bytes > 0U, "e2e Lift+INF1 compress");

    /* Full lossless decode & bit-exact check */
    size_t lift_dec_bytes =
        info_decompress(&g_e2e_ws, g_e2e_cmp, lift_inf1_bytes, g_e2e_dec, sizeof(g_e2e_dec));
    CHECK(lift_dec_bytes == var_total, "e2e Lift+INF1 decompress length");

    size_t dpos = 0U;
    info_orth_lift_plan_t dplan;
    info_zero_bytes(&dplan, sizeof(dplan));
    dplan.n = (uint32_t)g_e2e_dec[dpos++];
    dplan.n_ops = (uint32_t)g_e2e_dec[dpos++];
    CHECK(dplan.n == n && dplan.n_ops == plan.n_ops, "e2e decoded plan header");
    for (uint32_t k = 0U; k < dplan.n_ops; ++k) {
        dplan.ops[k].i = g_e2e_dec[dpos++];
        dplan.ops[k].j = g_e2e_dec[dpos++];
        uint64_t zp = UINT64_C(0), zu = UINT64_C(0);
        dpos = get_varint(g_e2e_dec, lift_dec_bytes, dpos, &zp);
        dpos = get_varint(g_e2e_dec, lift_dec_bytes, dpos, &zu);
        CHECK(dpos > 0U, "e2e varint plan unpack");
        dplan.ops[k].p_q16 = (int32_t)zigzag_dec_i64(zp);
        dplan.ops[k].u_q16 = (int32_t)zigzag_dec_i64(zu);
    }

    static int64_t rec64[8192];
    for (uint32_t c = 0U; c < n; ++c) {
        for (uint32_t r = 0U; r < m; ++r) {
            uint64_t zz = UINT64_C(0);
            dpos = get_varint(g_e2e_dec, lift_dec_bytes, dpos, &zz);
            CHECK(dpos > 0U, "e2e varint coeff unpack");
            rec64[(size_t)r * (size_t)n + (size_t)c] = zigzag_dec_i64(zz);
        }
    }
    CHECK(dpos == lift_dec_bytes, "e2e consumed all bytes");

    bool exact = true;
    for (uint32_t r = 0U; r < m; ++r) {
        if (!info_orth_lifting_inv_ring0(rec64 + (size_t)r * (size_t)n, n, &dplan)) {
            exact = false;
            break;
        }
        for (uint32_t c = 0U; c < n; ++c) {
            if (rec64[(size_t)r * (size_t)n + (size_t)c] !=
                (int64_t)samples[(size_t)r * (size_t)n + (size_t)c]) {
                exact = false;
                break;
            }
        }
    }
    CHECK(exact, "e2e Lift+INF1 bit-exact lossless roundtrip");

    uint32_t inf_bp = ratio_bp((test_u128)inf1_bytes, (test_u128)raw_bytes);
    uint32_t isp_bp = ratio_bp((test_u128)isp1_bytes, (test_u128)raw_bytes);
    uint32_t lift_bp = ratio_bp((test_u128)lift_inf1_bytes, (test_u128)raw_bytes);
    printf("  [e2e %s] raw=%zuB  INF1=%zuB (%u.%02u%%)  ISP1=%zuB (%u.%02u%%)  "
           "Lift+INF1=%zuB (%u.%02u%%, ops=%u, plan_raw=%zuB)  exact=%d\n",
           label, raw_bytes, inf1_bytes, inf_bp / 100U, inf_bp % 100U, isp1_bytes, isp_bp / 100U,
           isp_bp % 100U, lift_inf1_bytes, lift_bp / 100U, lift_bp % 100U, plan.n_ops,
           plan_raw_bytes, exact ? 1 : 0);

    if (require_win) {
        CHECK(lift_inf1_bytes < inf1_bytes, "Lift+INF1 must beat raw INF1");
        CHECK(lift_inf1_bytes < isp1_bytes, "Lift+INF1 must beat ISP1");
    }
}

static void test_e2e_lossless_compression(void) {
    uint64_t rng = UINT64_C(0xA5A55A5AF0F00F0F);
    static int16_t buf[64U * 64U];

    /* E2E A: Rank-2 rotated 64x64 int16_t weight block (8192 B raw, non-Walsh basis). */
    {
        int32_t b1[64];
        int32_t b2[64];
        for (uint32_t c = 0U; c < 64U; ++c) {
            int32_t t = (int32_t)c - 32;
            b1[c] = (t * 3 + (t * t) / 16 - 40);
            b2[c] = ((c % 7U) < 4U ? 1 : -1) * (35 - (int32_t)c);
        }
        for (uint32_t r = 0U; r < 64U; ++r) {
            int32_t a1 = (int32_t)((lcg_next(&rng) >> 48U) % 161U) - 80;
            int32_t a2 = (int32_t)((lcg_next(&rng) >> 48U) % 121U) - 60;
            for (uint32_t c = 0U; c < 64U; ++c) {
                int32_t noise = (int32_t)((lcg_next(&rng) >> 56U) % 5U) - 2;
                int32_t v = a1 * b1[c] + a2 * b2[c] + noise;
                if (v > 32767) {
                    v = 32767;
                }
                if (v < -32768) {
                    v = -32768;
                }
                buf[r * 64U + c] = (int16_t)v;
            }
        }
        run_e2e_codec_bench("rank2_64x64_noisy", buf, 64U, 64U, 128U, true);
    }

    /* E2E B: Rank-4 rotated 64x64 KV-cache-like block (8192 B raw, dense mixing + noise). */
    {
        int32_t basis[4][64];
        for (uint32_t k = 0U; k < 4U; ++k) {
            for (uint32_t c = 0U; c < 64U; ++c) {
                int32_t w = (int32_t)((lcg_next(&rng) >> 48U) % 81U) - 40;
                basis[k][c] = w;
            }
        }
        for (uint32_t r = 0U; r < 64U; ++r) {
            int32_t c0 = (int32_t)((lcg_next(&rng) >> 48U) % 161U) - 80;
            int32_t c1 = (int32_t)((lcg_next(&rng) >> 48U) % 121U) - 60;
            int32_t c2 = (int32_t)((lcg_next(&rng) >> 48U) % 81U) - 40;
            int32_t c3 = (int32_t)((lcg_next(&rng) >> 48U) % 61U) - 30;
            for (uint32_t c = 0U; c < 64U; ++c) {
                int32_t noise = (int32_t)((lcg_next(&rng) >> 56U) % 3U) - 1;
                int32_t v = c0 * basis[0][c] + c1 * basis[1][c] + c2 * basis[2][c] +
                            c3 * basis[3][c] + noise;
                if (v > 32767) {
                    v = 32767;
                }
                if (v < -32768) {
                    v = -32768;
                }
                buf[r * 64U + c] = (int16_t)v;
            }
        }
        run_e2e_codec_bench("rank4_64x64_kv", buf, 64U, 64U, 192U, true);
    }

    /* E2E C: Smaller 32x64 rank-2 block (4096 B raw, checks plan overhead amortization). */
    {
        int32_t b1[64];
        int32_t b2[64];
        for (uint32_t c = 0U; c < 64U; ++c) {
            b1[c] = (int32_t)((lcg_next(&rng) >> 48U) % 61U) - 30;
            b2[c] = (int32_t)((lcg_next(&rng) >> 48U) % 61U) - 30;
        }
        for (uint32_t r = 0U; r < 32U; ++r) {
            int32_t a1 = (int32_t)((lcg_next(&rng) >> 48U) % 201U) - 100;
            int32_t a2 = (int32_t)((lcg_next(&rng) >> 48U) % 141U) - 70;
            for (uint32_t c = 0U; c < 64U; ++c) {
                int32_t v = a1 * b1[c] + a2 * b2[c];
                if (v > 32767) {
                    v = 32767;
                }
                if (v < -32768) {
                    v = -32768;
                }
                buf[r * 64U + c] = (int16_t)v;
            }
        }
        run_e2e_codec_bench("rank2_32x64_clean", buf, 32U, 64U, 128U, true);
    }
}

int main(void) {
    test_builtin_and_lean_witness();
    test_roundtrip_stress_and_edges();
    test_energy_compaction_benchmarks();
    test_e2e_lossless_compression();

    if (g_failures != 0) {
        fprintf(stderr, "test_orth_lifting_ring0: %d FAILURES\n", g_failures);
        return 1;
    }
    printf("test_orth_lifting_ring0: PASS (0 failures, 100%% bit-exact lossless)\n");
    return 0;
}
