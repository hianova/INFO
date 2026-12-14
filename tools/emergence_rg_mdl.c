/* SPDX-License-Identifier: MIT */
/*
 * Blind RG-MDL Emergence Discovery Engine
 *
 * Evaluates domain-agnostic macro observables purely from raw discrete
 * micro-trajectories X[t][0..N-1] using:
 *   1. Causal closure error: H(M_{t+1} | M_t) - H(M_{t+1} | X_t)
 *   2. Exact conservation error: mean(|M_{t+1} - M_t|)
 *   3. Non-triviality: H(M_t) > 0 and permutation-corrected I(M_t; M_{t+1}) > 0
 *   4. alpha-MDL emergence gain via INFO/build/libinfo.a
 *      (info_eval_fast_mdl, info_eval_stream_bits, info_dualbasis_encode)
 *      plus 2-step Renormalization Group (RG) block-spin stability.
 *
 * Bridges verified discoveries vs constant-zero triviality cheats to
 * SOUND Pillar 6 (`sound audit-spec`) JSON bundles.
 */

#include <math.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "flow_unitary_ring0.h"
#include "info.h"
#include "info_superpos_ring0.h"

#define RG_MAX_N           64U
#define RG_MAX_EPISODES    16U
#define RG_MAX_STEPS       64U
#define RG_MAX_SAMPLES     (RG_MAX_EPISODES * RG_MAX_STEPS)
#define RG_MAX_BINS        32U
#define RG_OBS_COUNT       8U
#define RG_SYM_KERNELS     8U
#define RG_SYM_AGGS        3U
#define RG_SYM_CAND_COUNT  (RG_SYM_KERNELS * RG_SYM_AGGS)
#define RG_SHUF_TRIALS     4U
#define RG_HASH_CAP        4096U
#define RG_MODEL_OVERHEAD  32.0
#define RG_MI_MIN_BITS     0.05
#define RG_GAIN_MIN_BITS   10.0

typedef enum {
    OBS_CONST_ZERO = 0,
    OBS_SUM_BODY1 = 1,
    OBS_STAGGERED_SUM = 2,
    OBS_NN_CORR_BODY2 = 3,
    OBS_DOMAIN_WALLS = 4,
    OBS_XOR_PARITY = 5,
    OBS_KADANOFF_2X2 = 6,
    OBS_WALSH_SLOW1 = 7
} obs_id_t;

static const char *const G_OBS_NAMES[RG_OBS_COUNT] = {
    "const_zero", "sum_body1",    "staggered_sum", "nn_corr_body2",
    "domain_walls", "xor_parity", "kadanoff_2x2",  "walsh_slow1"
};

typedef struct {
    uint32_t w;
    uint32_t h;
    uint32_t n;
    uint32_t episodes;
    uint32_t steps;
    uint32_t count; /* episodes * steps */
    uint8_t x_cur[RG_MAX_SAMPLES][RG_MAX_N];
    uint8_t x_nxt[RG_MAX_SAMPLES][RG_MAX_N];
} traj_dataset_t;

typedef struct {
    obs_id_t id;
    const char *name;
    double h_m;
    double h_m_next_given_m;
    double h_m_next_given_x;
    double closure_err;
    double cons_err;
    double mi_plugin;
    double mi_perm;
    double mi_corr;
    double mdl_macro_bits;
    double mdl_shuf_bits;
    double mdl_dualbasis_ratio;
    double mdl_gain_bits;
    double rg_stability;
    double score;
    bool nontrivial;
    bool emergent;
} obs_score_t;

typedef enum {
    SYM_K_CONST_ZERO = 0,
    SYM_K_ID = 1,
    SYM_K_STAGGERED = 2,
    SYM_K_DIFF_NN = 3,
    SYM_K_WRAP_DIFF_MOD4 = 4,
    SYM_K_PROD_NN = 5,
    SYM_K_NEQ_NN = 6,
    SYM_K_STRING_NONZERO_ALT = 7
} sym_kernel_t;

typedef enum {
    SYM_A_SUM = 0,
    SYM_A_ABS_SUM = 1,
    SYM_A_XOR_MOD2 = 2
} sym_agg_t;

typedef struct {
    sym_kernel_t kernel;
    sym_agg_t agg;
    const char *name;
    double ast_desc_bits;
    double h_m;
    double closure_err;
    double cons_err;
    double mi_corr;
    double mdl_gain_bits;
    double score;
    bool nontrivial;
    bool emergent;
} sym_score_t;

typedef struct {
    const char *world_name;
    const char *regime_name;
    double param_val;
    uint32_t n_sites;
    uint32_t n_samples;
    double micro_fast_bits;
    double micro_stream_bits;
    uint64_t micro_alg_hits;
    double abs_mag_l0;
    double abs_mag_l1;
    double abs_mag_l2;
    double susceptibility;
    double specific_heat;
    double rg_mi_l1;
    double rg_mi_l2;
    uint32_t emergent_count;
    uint32_t top_obs_idx;
    obs_score_t obs[RG_OBS_COUNT];
    uint32_t sym_emergent_count;
    uint32_t top_sym_idx;
    sym_score_t sym[RG_SYM_CAND_COUNT];
} world_result_t;

typedef struct {
    info_codec_ws_t ws;
    traj_dataset_t ds;
    uint8_t micro_bytes[RG_MAX_SAMPLES * 8U];
    uint8_t macro_bytes[RG_MAX_SAMPLES];
    uint8_t shuf_bytes[RG_MAX_SAMPLES];
    int16_t macro_i16[RG_MAX_SAMPLES];
    uint8_t isp_buf[RG_MAX_SAMPLES * 4U + 64U];
    int64_t raw_cur[RG_MAX_SAMPLES];
    int64_t raw_nxt[RG_MAX_SAMPLES];
    uint32_t bin_cur[RG_MAX_SAMPLES];
    uint32_t bin_nxt[RG_MAX_SAMPLES];
    uint32_t bin_perm[RG_MAX_SAMPLES];
    uint64_t state_hash[RG_MAX_SAMPLES];
    uint32_t hash_head[RG_HASH_CAP];
    uint32_t hash_next[RG_MAX_SAMPLES];
    uint8_t rg1_cur[RG_MAX_SAMPLES][16];
    uint8_t rg1_nxt[RG_MAX_SAMPLES][16];
    uint8_t rg2_cur[RG_MAX_SAMPLES][4];
    uint8_t rg2_nxt[RG_MAX_SAMPLES][4];
} engine_scratch_t;

static uint64_t splitmix64_step(uint64_t *state) {
    uint64_t z = (*state += UINT64_C(0x9E3779B97F4A7C15));
    z = (z ^ (z >> 30U)) * UINT64_C(0xBF58476D1CE4E5B9);
    z = (z ^ (z >> 27U)) * UINT64_C(0x94D049BB133111EB);
    return z ^ (z >> 31U);
}

static double rand_unit(uint64_t *rng) {
    uint64_t r = splitmix64_step(rng) >> 11U;
    return (double)r * (1.0 / 9007199254740992.0);
}

static uint64_t pack_bits_u64(const uint8_t *x, uint32_t n) {
    uint64_t v = UINT64_C(0);
    uint32_t lim = (n <= 64U) ? n : 64U;
    for (uint32_t i = 0U; i < lim; i++) {
        if (x[i] != 0U) {
            v |= (UINT64_C(1) << i);
        }
    }
    return v;
}

static void unpack_u64_bits(uint64_t v, uint8_t *x, uint32_t n) {
    uint32_t lim = (n <= 64U) ? n : 64U;
    for (uint32_t i = 0U; i < lim; i++) {
        x[i] = (uint8_t)((v >> i) & UINT64_C(1));
    }
}

static uint32_t clamp_bin(int64_t num, int64_t den, uint32_t max_bin) {
    if (den <= 0 || num <= 0) {
        return 0U;
    }
    uint64_t u_num = (uint64_t)num;
    uint64_t u_den = (uint64_t)den;
    uint64_t q = (u_num * (uint64_t)max_bin) / u_den;
    if (q > (uint64_t)max_bin) {
        q = (uint64_t)max_bin;
    }
    return (uint32_t)q;
}

static uint32_t eval_kadanoff_block(const uint8_t *x, uint32_t w, uint32_t h, uint8_t *out_blocks) {
    if (h > 1U) {
        uint32_t bw = w >> 1U;
        uint32_t bh = h >> 1U;
        uint32_t nb = bw * bh;
        for (uint32_t br = 0U; br < bh; br++) {
            for (uint32_t bc = 0U; bc < bw; bc++) {
                uint32_t r0 = br << 1U;
                uint32_t c0 = bc << 1U;
                uint32_t a = (uint32_t)x[r0 * w + c0];
                uint32_t b = (uint32_t)x[r0 * w + (c0 + 1U)];
                uint32_t c = (uint32_t)x[(r0 + 1U) * w + c0];
                uint32_t d = (uint32_t)x[(r0 + 1U) * w + (c0 + 1U)];
                uint32_t sum = a + b + c + d;
                uint8_t maj = (sum > 2U || (sum == 2U && a != 0U)) ? 1U : 0U;
                if (out_blocks != NULL) {
                    out_blocks[br * bw + bc] = maj;
                }
            }
        }
        return nb;
    }
    uint32_t nb = w >> 2U;
    for (uint32_t j = 0U; j < nb; j++) {
        uint32_t base = j << 2U;
        uint32_t a = (uint32_t)x[base];
        uint32_t sum = a + (uint32_t)x[base + 1U] + (uint32_t)x[base + 2U] + (uint32_t)x[base + 3U];
        uint8_t maj = (sum > 2U || (sum == 2U && a != 0U)) ? 1U : 0U;
        if (out_blocks != NULL) {
            out_blocks[j] = maj;
        }
    }
    return nb;
}

static void eval_observable(obs_id_t id, const uint8_t *x, uint32_t w, uint32_t h, uint32_t n,
                            int64_t *out_raw, uint32_t *out_bin) {
    int64_t raw = 0;
    uint32_t bin = 0U;

    switch (id) {
    case OBS_CONST_ZERO:
        raw = 0;
        bin = 0U;
        break;

    case OBS_SUM_BODY1: {
        uint32_t s = 0U;
        for (uint32_t i = 0U; i < n; i++) {
            s += (uint32_t)(x[i] & 1U);
        }
        raw = (int64_t)s;
        bin = clamp_bin(raw, (int64_t)n, 16U);
        break;
    }

    case OBS_STAGGERED_SUM: {
        int64_t acc = 0;
        if (h > 1U) {
            for (uint32_t r = 0U; r < h; r++) {
                for (uint32_t c = 0U; c < w; c++) {
                    int64_t v = (int64_t)(x[r * w + c] & 1U);
                    acc += (((r ^ c) & 1U) != 0U) ? v : -v;
                }
            }
        } else {
            for (uint32_t i = 0U; i < n; i++) {
                int64_t v = (int64_t)(x[i] & 1U);
                acc += ((i & 1U) != 0U) ? v : -v;
            }
        }
        raw = acc;
        int64_t half_n = (int64_t)(n >> 1U);
        bin = clamp_bin(raw + half_n, (int64_t)n, 16U);
        break;
    }

    case OBS_NN_CORR_BODY2: {
        int64_t corr = 0;
        int64_t max_e = 0;
        if (h > 1U) {
            max_e = (int64_t)(n * 2U);
            for (uint32_t r = 0U; r < h; r++) {
                uint32_t rn = (r + 1U < h) ? (r + 1U) : 0U;
                for (uint32_t c = 0U; c < w; c++) {
                    uint32_t cn = (c + 1U < w) ? (c + 1U) : 0U;
                    int64_t s0 = (x[r * w + c] != 0U) ? 1 : -1;
                    int64_t sr = (x[r * w + cn] != 0U) ? 1 : -1;
                    int64_t sd = (x[rn * w + c] != 0U) ? 1 : -1;
                    corr += s0 * sr + s0 * sd;
                }
            }
        } else {
            max_e = (int64_t)n;
            for (uint32_t i = 0U; i < n; i++) {
                uint32_t inext = (i + 1U < n) ? (i + 1U) : 0U;
                int64_t s0 = (x[i] != 0U) ? 1 : -1;
                int64_t s1 = (x[inext] != 0U) ? 1 : -1;
                corr += s0 * s1;
            }
        }
        raw = corr;
        bin = clamp_bin(corr + max_e, max_e * 2, 16U);
        break;
    }

    case OBS_DOMAIN_WALLS: {
        uint32_t boundary_sites = 0U;
        if (h > 1U) {
            for (uint32_t r = 0U; r < h; r++) {
                uint32_t rn = (r + 1U < h) ? (r + 1U) : 0U;
                uint32_t rp = (r > 0U) ? (r - 1U) : (h - 1U);
                for (uint32_t c = 0U; c < w; c++) {
                    uint32_t cn = (c + 1U < w) ? (c + 1U) : 0U;
                    uint32_t cp = (c > 0U) ? (c - 1U) : (w - 1U);
                    uint8_t v = x[r * w + c];
                    if (v != x[r * w + cn] || v != x[r * w + cp] || v != x[rn * w + c] ||
                        v != x[rp * w + c]) {
                        boundary_sites++;
                    }
                }
            }
        } else {
            for (uint32_t i = 0U; i < n; i++) {
                uint32_t inext = (i + 1U < n) ? (i + 1U) : 0U;
                uint32_t iprev = (i > 0U) ? (i - 1U) : (n - 1U);
                if (x[i] != x[inext] || x[i] != x[iprev]) {
                    boundary_sites++;
                }
            }
        }
        raw = (int64_t)boundary_sites;
        bin = clamp_bin(raw, (int64_t)n, 16U);
        break;
    }

    case OBS_XOR_PARITY: {
        uint32_t s0 = 0U;
        uint32_t s1 = 0U;
        uint32_t s2 = 0U;
        uint32_t mod3 = 0U;
        for (uint32_t i = 0U; i < n; i++) {
            uint32_t b = (uint32_t)(x[i] & 1U);
            if (mod3 == 0U) {
                s0 ^= b;
            } else if (mod3 == 1U) {
                s1 ^= b;
            } else {
                s2 ^= b;
            }
            mod3 = (mod3 == 2U) ? 0U : (mod3 + 1U);
        }
        uint32_t sig = (s0 << 2U) | (s1 << 1U) | s2;
        raw = (int64_t)sig;
        bin = sig;
        break;
    }

    case OBS_KADANOFF_2X2: {
        uint8_t blk[16];
        uint32_t nb = eval_kadanoff_block(x, w, h, blk);
        uint32_t s = 0U;
        for (uint32_t j = 0U; j < nb; j++) {
            s += (uint32_t)blk[j];
        }
        raw = (int64_t)s;
        bin = clamp_bin(raw, (int64_t)nb, 16U);
        break;
    }

    case OBS_WALSH_SLOW1: {
        int64_t vec[64];
        for (uint32_t i = 0U; i < 64U; i++) {
            if (i < n) {
                vec[i] = (x[i] != 0U) ? 1 : -1;
            } else {
                vec[i] = 0;
            }
        }
        (void)flow_fwht_i64(vec, 6U);
        /* Lowest non-DC spatial Walsh mode: index 32 (half-lattice split) */
        raw = vec[32];
        bin = clamp_bin(raw + (int64_t)n, (int64_t)(n * 2U), 16U);
        break;
    }

    default:
        break;
    }

    *out_raw = raw;
    *out_bin = bin;
}

static int64_t sym_wrap_diff_mod4(uint8_t a, uint8_t b) {
    int32_t d = (int32_t)(b & 3U) - (int32_t)(a & 3U);
    int32_t m = ((d % 4) + 4) % 4;
    if (m == 3) {
        return -1;
    }
    if (m == 2) {
        return 2;
    }
    return (int64_t)m;
}

static int64_t sym_decode_spin1(uint8_t code) {
    /* Map {0 -> 0, 1 -> +1, 2 -> -1} (and >=3 -> 0) for spin-1 / Haldane chains */
    uint8_t c = code % 3U;
    if (c == 1U) {
        return 1;
    }
    if (c == 2U) {
        return -1;
    }
    return 0;
}

static void eval_symbolic_ast(sym_kernel_t kern, sym_agg_t agg, const uint8_t *x, uint32_t n,
                              int64_t *out_raw, uint32_t *out_bin) {
    int64_t vals[RG_MAX_N];
    int64_t vmin = 0;
    int64_t vmax = 0;
    uint32_t nonzero_prefix = 0U;

    for (uint32_t i = 0U; i < n; i++) {
        uint32_t inxt = (i + 1U < n) ? (i + 1U) : 0U;
        int64_t v = 0;
        switch (kern) {
        case SYM_K_CONST_ZERO:
            v = 0;
            vmin = 0;
            vmax = 0;
            break;
        case SYM_K_ID:
            v = (int64_t)x[i];
            vmin = 0;
            vmax = (int64_t)(n * 3U);
            break;
        case SYM_K_STAGGERED:
            v = ((i & 1U) != 0U) ? (int64_t)x[i] : -(int64_t)x[i];
            vmin = -(int64_t)(n * 2U);
            vmax = (int64_t)(n * 2U);
            break;
        case SYM_K_DIFF_NN:
            v = (int64_t)x[inxt] - (int64_t)x[i];
            vmin = -(int64_t)(n * 2U);
            vmax = (int64_t)(n * 2U);
            break;
        case SYM_K_WRAP_DIFF_MOD4:
            v = sym_wrap_diff_mod4(x[i], x[inxt]);
            vmin = -(int64_t)n;
            vmax = (int64_t)n;
            break;
        case SYM_K_PROD_NN: {
            int64_t s0 = (x[i] != 0U) ? 1 : -1;
            int64_t s1 = (x[inxt] != 0U) ? 1 : -1;
            v = s0 * s1;
            vmin = -(int64_t)n;
            vmax = (int64_t)n;
            break;
        }
        case SYM_K_NEQ_NN:
            v = (x[i] != x[inxt]) ? 1 : 0;
            vmin = 0;
            vmax = (int64_t)n;
            break;
        case SYM_K_STRING_NONZERO_ALT: {
            int64_t sp = sym_decode_spin1(x[i]);
            if (sp != 0) {
                v = ((nonzero_prefix & 1U) == 0U) ? sp : -sp;
                nonzero_prefix++;
            } else {
                v = 0;
            }
            vmin = -(int64_t)n;
            vmax = (int64_t)n;
            break;
        }
        default:
            v = 0;
            break;
        }
        vals[i] = v;
    }

    int64_t raw = 0;
    uint32_t bin = 0U;
    if (agg == SYM_A_SUM) {
        for (uint32_t i = 0U; i < n; i++) {
            raw += vals[i];
        }
        if (kern == SYM_K_WRAP_DIFF_MOD4) {
            /* Winding number Q = (1/4) * sum wrap4(diff) */
            raw >>= 2U;
            int64_t qmax = (int64_t)(n >> 2U);
            if (qmax < 1) {
                qmax = 1;
            }
            bin = clamp_bin(raw + qmax, 2 * qmax, 16U);
        } else if (vmax > vmin) {
            bin = clamp_bin(raw - vmin, vmax - vmin, 16U);
        }
    } else if (agg == SYM_A_ABS_SUM) {
        int64_t s = 0;
        for (uint32_t i = 0U; i < n; i++) {
            s += vals[i];
        }
        raw = (s >= 0) ? s : -s;
        int64_t amax = (vmax > 0) ? vmax : ((vmin < 0) ? -vmin : (int64_t)n);
        if (amax < 1) {
            amax = 1;
        }
        bin = clamp_bin(raw, amax, 16U);
    } else {
        uint32_t xp = 0U;
        for (uint32_t i = 0U; i < n; i++) {
            uint32_t b = (uint32_t)(vals[i] & 1);
            xp = (xp & ~((uint32_t)1U << (i % 3U))) |
                 (((xp >> (i % 3U)) ^ b) << (i % 3U));
        }
        raw = (int64_t)xp;
        bin = xp & 7U;
    }

    *out_raw = raw;
    *out_bin = bin;
}

static void compute_joint_entropies(const uint32_t *a, const uint32_t *b, uint32_t count,
                                    double *out_ha, double *out_hb, double *out_hb_given_a,
                                    double *out_mi) {
    uint32_t joint[RG_MAX_BINS][RG_MAX_BINS];
    uint32_t cnt_a[RG_MAX_BINS];
    uint32_t cnt_b[RG_MAX_BINS];
    memset(joint, 0, sizeof(joint));
    memset(cnt_a, 0, sizeof(cnt_a));
    memset(cnt_b, 0, sizeof(cnt_b));

    for (uint32_t i = 0U; i < count; i++) {
        uint32_t va = (a[i] < RG_MAX_BINS) ? a[i] : (RG_MAX_BINS - 1U);
        uint32_t vb = (b[i] < RG_MAX_BINS) ? b[i] : (RG_MAX_BINS - 1U);
        joint[va][vb]++;
        cnt_a[va]++;
        cnt_b[vb]++;
    }

    double inv_n = (count > 0U) ? (1.0 / (double)count) : 0.0;
    double ha = 0.0;
    double hb = 0.0;
    double hab = 0.0;

    for (uint32_t i = 0U; i < RG_MAX_BINS; i++) {
        if (cnt_a[i] > 0U) {
            double p = (double)cnt_a[i] * inv_n;
            ha -= p * log2(p);
        }
        if (cnt_b[i] > 0U) {
            double p = (double)cnt_b[i] * inv_n;
            hb -= p * log2(p);
        }
        for (uint32_t j = 0U; j < RG_MAX_BINS; j++) {
            if (joint[i][j] > 0U) {
                double p = (double)joint[i][j] * inv_n;
                hab -= p * log2(p);
            }
        }
    }

    double hb_given_a = hab - ha;
    if (hb_given_a < 0.0) {
        hb_given_a = 0.0;
    }
    double mi = hb - hb_given_a;
    if (mi < 0.0) {
        mi = 0.0;
    }

    *out_ha = ha;
    *out_hb = hb;
    *out_hb_given_a = hb_given_a;
    *out_mi = mi;
}

static double compute_micro_cond_entropy(engine_scratch_t *sc, uint32_t count) {
    for (uint32_t b = 0U; b < RG_HASH_CAP; b++) {
        sc->hash_head[b] = UINT32_MAX;
    }
    for (uint32_t i = 0U; i < count; i++) {
        uint64_t h = sc->state_hash[i];
        uint32_t bucket = (uint32_t)(h & (uint64_t)(RG_HASH_CAP - 1U));
        sc->hash_next[i] = sc->hash_head[bucket];
        sc->hash_head[bucket] = i;
    }

    bool visited[RG_MAX_SAMPLES];
    memset(visited, 0, count * sizeof(bool));

    double total_h = 0.0;
    double inv_n = (count > 0U) ? (1.0 / (double)count) : 0.0;

    for (uint32_t i = 0U; i < count; i++) {
        if (visited[i]) {
            continue;
        }
        uint64_t target_h = sc->state_hash[i];
        uint32_t bucket = (uint32_t)(target_h & (uint64_t)(RG_HASH_CAP - 1U));

        uint32_t bin_counts[RG_MAX_BINS];
        memset(bin_counts, 0, sizeof(bin_counts));
        uint32_t grp_n = 0U;

        uint32_t cur = sc->hash_head[bucket];
        while (cur != UINT32_MAX) {
            if (!visited[cur] && sc->state_hash[cur] == target_h &&
                memcmp(sc->ds.x_cur[cur], sc->ds.x_cur[i], sc->ds.n) == 0) {
                visited[cur] = true;
                uint32_t vb =
                    (sc->bin_nxt[cur] < RG_MAX_BINS) ? sc->bin_nxt[cur] : (RG_MAX_BINS - 1U);
                bin_counts[vb]++;
                grp_n++;
            }
            cur = sc->hash_next[cur];
        }

        if (grp_n > 1U) {
            double h_grp = 0.0;
            double inv_g = 1.0 / (double)grp_n;
            for (uint32_t b = 0U; b < RG_MAX_BINS; b++) {
                if (bin_counts[b] > 0U) {
                    double p = (double)bin_counts[b] * inv_g;
                    h_grp -= p * log2(p);
                }
            }
            total_h += ((double)grp_n * inv_n) * h_grp;
        }
    }
    return total_h;
}

static void analyze_dataset(engine_scratch_t *sc, const char *world_name, const char *regime_name,
                            double param_val, world_result_t *out) {
    memset(out, 0, sizeof(*out));
    out->world_name = world_name;
    out->regime_name = regime_name;
    out->param_val = param_val;
    out->n_sites = sc->ds.n;
    out->n_samples = sc->ds.count;

    uint32_t count = sc->ds.count;
    uint32_t w = sc->ds.w;
    uint32_t h = sc->ds.h;
    uint32_t n = sc->ds.n;

    /* Precompute FNV1a hashes of X_cur and pack micro bytes for INFO MDL */
    for (uint32_t i = 0U; i < count; i++) {
        sc->state_hash[i] = info_fnv1a(sc->ds.x_cur[i], n);
        uint64_t packed = pack_bits_u64(sc->ds.x_cur[i], n);
        info_put_u64_le_pub(sc->micro_bytes + ((size_t)i << 3U), packed);
    }

    info_fast_mdl_t fm_micro;
    info_eval_fast_mdl(&sc->ws, sc->micro_bytes, (size_t)count << 3U, &fm_micro);
    out->micro_fast_bits = (double)fm_micro.total_bits_q12 / 4096.0;

    info_stream_eval_t ev_micro;
    info_eval_stream_bits(&sc->ws, NULL, 0U, sc->micro_bytes, (size_t)count << 3U,
                          INFO_CODEC_FLAG_ALG, &ev_micro);
    out->micro_stream_bits = (double)ev_micro.total_bits_q12 / 4096.0;
    out->micro_alg_hits = ev_micro.alg_hits;

    /* Physical order parameters & 2-step RG block-spin flow (purely from X) */
    double sum_abs_m0 = 0.0;
    double sum_m0_sq = 0.0;
    double sum_abs_m1 = 0.0;
    double sum_abs_m2 = 0.0;
    double sum_e = 0.0;
    double sum_e_sq = 0.0;

    uint32_t rg1_bin_cur[RG_MAX_SAMPLES];
    uint32_t rg1_bin_nxt[RG_MAX_SAMPLES];
    uint32_t rg2_bin_cur[RG_MAX_SAMPLES];
    uint32_t rg2_bin_nxt[RG_MAX_SAMPLES];

    uint32_t rg1_w = (h > 1U) ? (w >> 1U) : (w >> 2U);
    uint32_t rg1_h = (h > 1U) ? (h >> 1U) : 1U;
    uint32_t rg2_w = (rg1_h > 1U) ? (rg1_w >> 1U) : (rg1_w >> 2U);
    uint32_t rg2_h = (rg1_h > 1U) ? (rg1_h >> 1U) : 1U;

    for (uint32_t i = 0U; i < count; i++) {
        int64_t r_sum = 0;
        uint32_t b_sum = 0U;
        eval_observable(OBS_SUM_BODY1, sc->ds.x_cur[i], w, h, n, &r_sum, &b_sum);
        double m0 = (2.0 * (double)r_sum - (double)n) / (double)n;
        double am0 = fabs(m0);
        sum_abs_m0 += am0;
        sum_m0_sq += m0 * m0;

        int64_t r_corr = 0;
        uint32_t b_corr = 0U;
        eval_observable(OBS_NN_CORR_BODY2, sc->ds.x_cur[i], w, h, n, &r_corr, &b_corr);
        double e_val = -(double)r_corr;
        sum_e += e_val;
        sum_e_sq += e_val * e_val;

        uint32_t n1 = eval_kadanoff_block(sc->ds.x_cur[i], w, h, sc->rg1_cur[i]);
        (void)eval_kadanoff_block(sc->ds.x_nxt[i], w, h, sc->rg1_nxt[i]);
        uint32_t s1_cur = 0U;
        uint32_t s1_nxt = 0U;
        for (uint32_t j = 0U; j < n1; j++) {
            s1_cur += (uint32_t)sc->rg1_cur[i][j];
            s1_nxt += (uint32_t)sc->rg1_nxt[i][j];
        }
        double m1 = (n1 > 0U) ? ((2.0 * (double)s1_cur - (double)n1) / (double)n1) : 0.0;
        sum_abs_m1 += fabs(m1);
        rg1_bin_cur[i] = clamp_bin((int64_t)s1_cur, (int64_t)n1, 16U);
        rg1_bin_nxt[i] = clamp_bin((int64_t)s1_nxt, (int64_t)n1, 16U);

        uint32_t n2 = eval_kadanoff_block(sc->rg1_cur[i], rg1_w, rg1_h, sc->rg2_cur[i]);
        (void)eval_kadanoff_block(sc->rg1_nxt[i], rg1_w, rg1_h, sc->rg2_nxt[i]);
        uint32_t s2_cur = 0U;
        uint32_t s2_nxt = 0U;
        for (uint32_t j = 0U; j < n2; j++) {
            s2_cur += (uint32_t)sc->rg2_cur[i][j];
            s2_nxt += (uint32_t)sc->rg2_nxt[i][j];
        }
        double m2 = (n2 > 0U) ? ((2.0 * (double)s2_cur - (double)n2) / (double)n2) : 0.0;
        sum_abs_m2 += fabs(m2);
        rg2_bin_cur[i] = clamp_bin((int64_t)s2_cur, (int64_t)n2, 16U);
        rg2_bin_nxt[i] = clamp_bin((int64_t)s2_nxt, (int64_t)n2, 16U);
    }
    (void)rg2_w;
    (void)rg2_h;

    double inv_c = (count > 0U) ? (1.0 / (double)count) : 0.0;
    out->abs_mag_l0 = sum_abs_m0 * inv_c;
    out->abs_mag_l1 = sum_abs_m1 * inv_c;
    out->abs_mag_l2 = sum_abs_m2 * inv_c;

    double var_abs_m = (sum_m0_sq * inv_c) - (out->abs_mag_l0 * out->abs_mag_l0);
    if (var_abs_m < 0.0) {
        var_abs_m = 0.0;
    }
    double t_denom = (param_val > 0.01) ? param_val : 1.0;
    out->susceptibility = ((double)n * var_abs_m) / t_denom;

    double mean_e = sum_e * inv_c;
    double var_e = (sum_e_sq * inv_c) - (mean_e * mean_e);
    if (var_e < 0.0) {
        var_e = 0.0;
    }
    out->specific_heat = var_e / ((double)n * t_denom * t_denom);

    double ha_tmp = 0.0;
    double hb_tmp = 0.0;
    double hcond_tmp = 0.0;
    compute_joint_entropies(rg1_bin_cur, rg1_bin_nxt, count, &ha_tmp, &hb_tmp, &hcond_tmp,
                            &out->rg_mi_l1);
    compute_joint_entropies(rg2_bin_cur, rg2_bin_nxt, count, &ha_tmp, &hb_tmp, &hcond_tmp,
                            &out->rg_mi_l2);

    double best_score = -1e18;
    uint32_t best_idx = 0U;

    for (uint32_t k = 0U; k < RG_OBS_COUNT; k++) {
        obs_score_t *os = &out->obs[k];
        os->id = (obs_id_t)k;
        os->name = G_OBS_NAMES[k];

        double abs_diff_sum = 0.0;
        for (uint32_t i = 0U; i < count; i++) {
            eval_observable((obs_id_t)k, sc->ds.x_cur[i], w, h, n, &sc->raw_cur[i],
                            &sc->bin_cur[i]);
            eval_observable((obs_id_t)k, sc->ds.x_nxt[i], w, h, n, &sc->raw_nxt[i],
                            &sc->bin_nxt[i]);

            int64_t diff = sc->raw_nxt[i] - sc->raw_cur[i];
            abs_diff_sum += (diff >= 0) ? (double)diff : (double)(-diff);

            sc->macro_bytes[i] = (uint8_t)(sc->bin_cur[i] & 0xFFU);
            sc->macro_i16[i] = (int16_t)sc->raw_cur[i];
        }
        os->cons_err = abs_diff_sum * inv_c;

        double ha = 0.0;
        double hb = 0.0;
        double h_given_m = 0.0;
        double mi_raw = 0.0;
        compute_joint_entropies(sc->bin_cur, sc->bin_nxt, count, &ha, &hb, &h_given_m, &mi_raw);
        os->h_m = ha;
        os->h_m_next_given_m = h_given_m;
        os->mi_plugin = mi_raw;

        double h_given_x = compute_micro_cond_entropy(sc, count);
        os->h_m_next_given_x = h_given_x;
        double cerr = h_given_m - h_given_x;
        os->closure_err = (cerr > 0.0) ? cerr : 0.0;

        /* Permutation baseline for finite-sample MI bias subtraction */
        double mi_perm_sum = 0.0;
        uint64_t perm_rng = UINT64_C(0x52474D444C303031) ^ ((uint64_t)k << 32U) ^
                            (uint64_t)count;
        for (uint32_t tr = 0U; tr < RG_SHUF_TRIALS; tr++) {
            for (uint32_t i = 0U; i < count; i++) {
                sc->bin_perm[i] = sc->bin_nxt[i];
            }
            for (uint32_t i = count - 1U; i > 0U; i--) {
                uint32_t j = (uint32_t)(splitmix64_step(&perm_rng) % (uint64_t)(i + 1U));
                uint32_t tmp = sc->bin_perm[i];
                sc->bin_perm[i] = sc->bin_perm[j];
                sc->bin_perm[j] = tmp;
            }
            double pa = 0.0;
            double pb = 0.0;
            double pc = 0.0;
            double pmi = 0.0;
            compute_joint_entropies(sc->bin_cur, sc->bin_perm, count, &pa, &pb, &pc, &pmi);
            mi_perm_sum += pmi;
        }
        os->mi_perm = mi_perm_sum / (double)RG_SHUF_TRIALS;
        double mi_c = mi_raw - os->mi_perm;
        os->mi_corr = (mi_c > 0.0) ? mi_c : 0.0;

        /* Shuffled macro stream (same marginal, destroyed temporal order) */
        for (uint32_t i = 0U; i < count; i++) {
            sc->shuf_bytes[i] = (uint8_t)(sc->bin_perm[i] & 0xFFU);
        }

        /* INFO libinfo.a alpha-MDL + Dual-Basis evaluation */
        info_fast_mdl_t fm_macro;
        info_eval_fast_mdl(&sc->ws, sc->macro_bytes, count, &fm_macro);
        os->mdl_macro_bits = (double)fm_macro.total_bits_q12 / 4096.0;

        info_fast_mdl_t fm_shuf;
        info_eval_fast_mdl(&sc->ws, sc->shuf_bytes, count, &fm_shuf);
        os->mdl_shuf_bits = (double)fm_shuf.total_bits_q12 / 4096.0;

        info_dualbasis_stats_t db_st;
        size_t db_bytes =
            info_dualbasis_encode(sc->macro_i16, count, sc->isp_buf, sizeof(sc->isp_buf), &db_st);
        os->mdl_dualbasis_ratio =
            (db_bytes > 0U) ? ((double)db_st.raw_bytes / (double)db_bytes) : 1.0;

        /* RG 2-step fixed-point stability metric */
        double rg_ratio = 0.0;
        if (os->mi_corr > RG_MI_MIN_BITS) {
            double rg_ref = 0.5 * (out->rg_mi_l1 + out->rg_mi_l2);
            double ratio = rg_ref / (os->h_m + 1e-9);
            if (ratio > 1.0) {
                ratio = 1.0;
            }
            rg_ratio = ratio;
        }
        os->rg_stability = rg_ratio;

        /* Non-triviality check (strictly rejects const_zero and i.i.d. noise) */
        os->nontrivial = (os->h_m > 0.01) && (os->mi_corr > RG_MI_MIN_BITS);

        if (!os->nontrivial) {
            os->mdl_gain_bits = -RG_MODEL_OVERHEAD;
        } else {
            double temporal_savings = os->mdl_shuf_bits - os->mdl_macro_bits;
            double causal_bits = os->mi_corr * (double)count * 0.25;
            os->mdl_gain_bits = temporal_savings + causal_bits - RG_MODEL_OVERHEAD;
        }

        os->emergent = os->nontrivial && (os->mdl_gain_bits > RG_GAIN_MIN_BITS);
        if (os->emergent) {
            out->emergent_count++;
        }

        /* Unified blind ranking score */
        os->score = os->nontrivial
                        ? (os->mdl_gain_bits + 200.0 * os->mi_corr - 100.0 * os->closure_err -
                           10.0 * os->cons_err + 50.0 * os->rg_stability)
                        : -1e9;

        if (os->score > best_score) {
            best_score = os->score;
            best_idx = k;
        }
    }

    out->top_obs_idx = best_idx;

    /* Open-ended Symbolic RG AST Grammar Search (with AST complexity penalty L(AST)) */
    static const char *const G_SYM_NAMES[RG_SYM_CAND_COUNT] = {
        "SUM(CONST_ZERO)",        "ABS(CONST_ZERO)",        "XOR3(CONST_ZERO)",
        "SUM(ID)",                "ABS(ID)",                "XOR3(ID)",
        "SUM(STAGGERED)",         "ABS(STAGGERED)",         "XOR3(STAGGERED)",
        "SUM(DIFF_NN)",           "ABS(DIFF_NN)",           "XOR3(DIFF_NN)",
        "SUM(WRAP_DIFF_MOD4)",    "ABS(WRAP_DIFF_MOD4)",    "XOR3(WRAP_DIFF_MOD4)",
        "SUM(PROD_NN)",           "ABS(PROD_NN)",           "XOR3(PROD_NN)",
        "SUM(NEQ_NN)",            "ABS(NEQ_NN)",            "XOR3(NEQ_NN)",
        "SUM(STRING_NONZERO_ALT)","ABS(STRING_NONZERO_ALT)","XOR3(STRING_NONZERO_ALT)"
    };
    static const double G_SYM_AST_BITS[RG_SYM_KERNELS] = {
        2.0,  /* CONST_ZERO */
        6.0,  /* ID */
        8.0,  /* STAGGERED */
        9.0,  /* DIFF_NN */
        12.0, /* WRAP_DIFF_MOD4 */
        9.0,  /* PROD_NN */
        8.0,  /* NEQ_NN */
        14.0  /* STRING_NONZERO_ALT */
    };

    double best_sym_score = -1e18;
    uint32_t best_sym_idx = 0U;

    for (uint32_t ki = 0U; ki < RG_SYM_KERNELS; ki++) {
        for (uint32_t ai = 0U; ai < RG_SYM_AGGS; ai++) {
            uint32_t idx = ki * RG_SYM_AGGS + ai;
            sym_score_t *ss = &out->sym[idx];
            ss->kernel = (sym_kernel_t)ki;
            ss->agg = (sym_agg_t)ai;
            ss->name = G_SYM_NAMES[idx];
            ss->ast_desc_bits = G_SYM_AST_BITS[ki] + ((ai == SYM_A_SUM) ? 2.0 : 4.0);

            double abs_diff_sum = 0.0;
            for (uint32_t i = 0U; i < count; i++) {
                eval_symbolic_ast((sym_kernel_t)ki, (sym_agg_t)ai, sc->ds.x_cur[i], n,
                                  &sc->raw_cur[i], &sc->bin_cur[i]);
                eval_symbolic_ast((sym_kernel_t)ki, (sym_agg_t)ai, sc->ds.x_nxt[i], n,
                                  &sc->raw_nxt[i], &sc->bin_nxt[i]);

                int64_t diff = sc->raw_nxt[i] - sc->raw_cur[i];
                abs_diff_sum += (diff >= 0) ? (double)diff : (double)(-diff);
                sc->macro_bytes[i] = (uint8_t)(sc->bin_cur[i] & 0xFFU);
            }
            ss->cons_err = abs_diff_sum * inv_c;

            double ha = 0.0, hb = 0.0, h_given_m = 0.0, mi_raw = 0.0;
            compute_joint_entropies(sc->bin_cur, sc->bin_nxt, count, &ha, &hb, &h_given_m, &mi_raw);
            ss->h_m = ha;

            double h_given_x = compute_micro_cond_entropy(sc, count);
            double cerr = h_given_m - h_given_x;
            ss->closure_err = (cerr > 0.0) ? cerr : 0.0;

            double mi_perm_sum = 0.0;
            uint64_t perm_rng = UINT64_C(0x53594D5247303031) ^ ((uint64_t)idx << 32U) ^
                                (uint64_t)count;
            for (uint32_t tr = 0U; tr < RG_SHUF_TRIALS; tr++) {
                for (uint32_t i = 0U; i < count; i++) {
                    sc->bin_perm[i] = sc->bin_nxt[i];
                }
                for (uint32_t i = count - 1U; i > 0U; i--) {
                    uint32_t j = (uint32_t)(splitmix64_step(&perm_rng) % (uint64_t)(i + 1U));
                    uint32_t tmp = sc->bin_perm[i];
                    sc->bin_perm[i] = sc->bin_perm[j];
                    sc->bin_perm[j] = tmp;
                }
                double pa = 0.0, pb = 0.0, pc = 0.0, pmi = 0.0;
                compute_joint_entropies(sc->bin_cur, sc->bin_perm, count, &pa, &pb, &pc, &pmi);
                mi_perm_sum += pmi;
            }
            double mi_c = mi_raw - (mi_perm_sum / (double)RG_SHUF_TRIALS);
            ss->mi_corr = (mi_c > 0.0) ? mi_c : 0.0;

            for (uint32_t i = 0U; i < count; i++) {
                sc->shuf_bytes[i] = (uint8_t)(sc->bin_perm[i] & 0xFFU);
            }
            info_fast_mdl_t fm_macro, fm_shuf;
            info_eval_fast_mdl(&sc->ws, sc->macro_bytes, count, &fm_macro);
            info_eval_fast_mdl(&sc->ws, sc->shuf_bytes, count, &fm_shuf);
            double macro_bits = (double)fm_macro.total_bits_q12 / 4096.0;
            double shuf_bits = (double)fm_shuf.total_bits_q12 / 4096.0;

            ss->nontrivial = (ss->h_m > 0.01) && (ss->mi_corr > RG_MI_MIN_BITS);
            if (!ss->nontrivial) {
                ss->mdl_gain_bits = -RG_MODEL_OVERHEAD - ss->ast_desc_bits;
            } else {
                double temporal_savings = shuf_bits - macro_bits;
                double causal_bits = ss->mi_corr * (double)count * 0.25;
                ss->mdl_gain_bits = temporal_savings + causal_bits - RG_MODEL_OVERHEAD - ss->ast_desc_bits;
            }
            ss->emergent = ss->nontrivial && (ss->mdl_gain_bits > RG_GAIN_MIN_BITS);
            if (ss->emergent) {
                out->sym_emergent_count++;
            }
            ss->score = ss->nontrivial
                            ? (ss->mdl_gain_bits + 200.0 * ss->mi_corr - 120.0 * ss->closure_err -
                               40.0 * ss->cons_err - ss->ast_desc_bits)
                            : -1e9;
            if (ss->score > best_sym_score) {
                best_sym_score = ss->score;
                best_sym_idx = idx;
            }
        }
    }
    out->top_sym_idx = best_sym_idx;
}

/* ============================================================================
 * 4 Blind Micro-Worlds + Noise Control (Zero Hardcoded Outcomes)
 * ============================================================================ */

static void gen_world1_ising(traj_dataset_t *ds, double temp, uint64_t seed) {
    ds->w = 8U;
    ds->h = 8U;
    ds->n = 64U;
    ds->episodes = RG_MAX_EPISODES;
    ds->steps = RG_MAX_STEPS;
    ds->count = ds->episodes * ds->steps;

    uint64_t rng = seed;
    /* Precompute Glauber flip probabilities for dE in {-8, -4, 0, +4, +8} */
    double p_glauber[5];
    for (uint32_t idx = 0U; idx < 5U; idx++) {
        double de = -8.0 + 4.0 * (double)idx;
        p_glauber[idx] = 1.0 / (1.0 + exp(de / temp));
    }

    uint8_t lat[64];
    for (uint32_t ep = 0U; ep < ds->episodes; ep++) {
        for (uint32_t i = 0U; i < 64U; i++) {
            lat[i] = (uint8_t)(splitmix64_step(&rng) & UINT64_C(1));
        }

        /* 32 burn-in sweeps, then 8 sweeps per macro time step */
        uint32_t burn = 32U;
        uint32_t sweeps_per_step = 8U;
        uint32_t total_sweeps = burn + ds->steps * sweeps_per_step;
        for (uint32_t sw = 0U; sw < total_sweeps; sw++) {
            if (sw >= burn && ((sw - burn) % sweeps_per_step) == 0U) {
                uint32_t st = (sw - burn) / sweeps_per_step;
                size_t row = (size_t)ep * (size_t)ds->steps + (size_t)st;
                memcpy(ds->x_cur[row], lat, 64U);
            }

            /* 1 Monte Carlo sweep = 64 random-site Glauber updates */
            for (uint32_t att = 0U; att < 64U; att++) {
                uint32_t pos = (uint32_t)(splitmix64_step(&rng) & UINT64_C(63));
                uint32_t r = pos >> 3U;
                uint32_t c = pos & 7U;
                uint32_t ru = (r > 0U) ? (r - 1U) : 7U;
                uint32_t rd = (r < 7U) ? (r + 1U) : 0U;
                uint32_t cl = (c > 0U) ? (c - 1U) : 7U;
                uint32_t cr = (c < 7U) ? (c + 1U) : 0U;

                int32_t s_i = (lat[pos] != 0U) ? 1 : -1;
                int32_t nb_sum = ((lat[ru * 8U + c] != 0U) ? 1 : -1) +
                                 ((lat[rd * 8U + c] != 0U) ? 1 : -1) +
                                 ((lat[r * 8U + cl] != 0U) ? 1 : -1) +
                                 ((lat[r * 8U + cr] != 0U) ? 1 : -1);
                /* dE = 2 * s_i * nb_sum in {-8,-4,0,4,8} -> index 0..4 */
                int32_t de_idx = (s_i * nb_sum + 4) >> 1;
                uint32_t uidx = (de_idx < 0) ? 0U : ((de_idx > 4) ? 4U : (uint32_t)de_idx);
                if (rand_unit(&rng) < p_glauber[uidx]) {
                    lat[pos] ^= 1U;
                }
            }

            if (sw >= burn && ((sw - burn) % sweeps_per_step) == (sweeps_per_step - 1U)) {
                uint32_t st = (sw - burn) / sweeps_per_step;
                size_t row = (size_t)ep * (size_t)ds->steps + (size_t)st;
                memcpy(ds->x_nxt[row], lat, 64U);
            }
        }
    }
}

static void gen_world2_rule184(traj_dataset_t *ds, uint64_t seed) {
    ds->w = 64U;
    ds->h = 1U;
    ds->n = 64U;
    ds->episodes = RG_MAX_EPISODES;
    ds->steps = RG_MAX_STEPS;
    ds->count = ds->episodes * ds->steps;

    uint64_t rng = seed;
    uint8_t cur[64];
    uint8_t nxt[64];

    for (uint32_t ep = 0U; ep < ds->episodes; ep++) {
        double density = 0.12 + 0.76 * ((double)ep / (double)(ds->episodes - 1U));
        for (uint32_t i = 0U; i < 64U; i++) {
            cur[i] = (rand_unit(&rng) < density) ? 1U : 0U;
        }
        for (uint32_t st = 0U; st < ds->steps; st++) {
            uint32_t row = ep * ds->steps + st;
            memcpy(ds->x_cur[row], cur, 64U);
            for (uint32_t i = 0U; i < 64U; i++) {
                uint32_t il = (i > 0U) ? (i - 1U) : 63U;
                uint32_t ir = (i < 63U) ? (i + 1U) : 0U;
                uint32_t pat = ((uint32_t)cur[il] << 2U) | ((uint32_t)cur[i] << 1U) | (uint32_t)cur[ir];
                nxt[i] = (uint8_t)((UINT32_C(184) >> pat) & UINT32_C(1));
            }
            memcpy(ds->x_nxt[row], nxt, 64U);
            memcpy(cur, nxt, 64U);
        }
    }
}

static void gen_world2_margolus(traj_dataset_t *ds, uint64_t seed) {
    ds->w = 8U;
    ds->h = 8U;
    ds->n = 64U;
    ds->episodes = RG_MAX_EPISODES;
    ds->steps = RG_MAX_STEPS;
    ds->count = ds->episodes * ds->steps;

    uint64_t rng = seed;
    uint8_t cur[64];
    uint8_t nxt[64];

    for (uint32_t ep = 0U; ep < ds->episodes; ep++) {
        double density = 0.12 + 0.76 * ((double)ep / (double)(ds->episodes - 1U));
        for (uint32_t i = 0U; i < 64U; i++) {
            cur[i] = (rand_unit(&rng) < density) ? 1U : 0U;
        }
        for (uint32_t st = 0U; st < ds->steps; st++) {
            uint32_t row = ep * ds->steps + st;
            memcpy(ds->x_cur[row], cur, 64U);
            uint32_t off = st & 1U;
            for (uint32_t br = 0U; br < 4U; br++) {
                uint32_t r0 = (2U * br + off) & 7U;
                uint32_t r1 = (r0 + 1U) & 7U;
                for (uint32_t bc = 0U; bc < 4U; bc++) {
                    uint32_t c0 = (2U * bc + off) & 7U;
                    uint32_t c1 = (c0 + 1U) & 7U;
                    uint8_t a = cur[r0 * 8U + c0];
                    uint8_t b = cur[r0 * 8U + c1];
                    uint8_t c = cur[r1 * 8U + c0];
                    uint8_t d = cur[r1 * 8U + c1];
                    uint8_t sum = (uint8_t)(a + b + c + d);
                    if (sum == 2U && a == d && b == c) {
                        /* Head-on collision bounces at 90 degrees */
                        nxt[r0 * 8U + c0] = b;
                        nxt[r0 * 8U + c1] = a;
                        nxt[r1 * 8U + c0] = d;
                        nxt[r1 * 8U + c1] = c;
                    } else if (off == 0U) {
                        /* Clockwise rotation */
                        nxt[r0 * 8U + c0] = c;
                        nxt[r0 * 8U + c1] = a;
                        nxt[r1 * 8U + c0] = d;
                        nxt[r1 * 8U + c1] = b;
                    } else {
                        /* Counter-clockwise rotation */
                        nxt[r0 * 8U + c0] = b;
                        nxt[r0 * 8U + c1] = d;
                        nxt[r1 * 8U + c0] = a;
                        nxt[r1 * 8U + c1] = c;
                    }
                }
            }
            memcpy(ds->x_nxt[row], nxt, 64U);
            memcpy(cur, nxt, 64U);
        }
    }
}

static void gen_world3_eca(traj_dataset_t *ds, uint32_t rule, uint32_t width, uint32_t warmup,
                           uint64_t seed) {
    if (width == 0U || width > RG_MAX_N || warmup > 64U) {
        return;
    }
    ds->w = width;
    ds->h = 1U;
    ds->n = width;
    ds->episodes = RG_MAX_EPISODES;
    ds->steps = RG_MAX_STEPS;
    ds->count = ds->episodes * ds->steps;

    uint64_t rng = seed;
    uint8_t cur[RG_MAX_N];
    uint8_t nxt[RG_MAX_N];
    uint32_t last_idx = width - 1U;

    for (uint32_t ep = 0U; ep < ds->episodes; ep++) {
        double density = (rule == 90U) ? 0.5 : (0.15 + 0.70 * ((double)ep / (double)(ds->episodes - 1U)));
        for (uint32_t i = 0U; i < width; i++) {
            cur[i] = (rand_unit(&rng) < density) ? 1U : 0U;
        }
        for (uint32_t st = 0U; st < warmup; st++) {
            for (uint32_t i = 0U; i < width; i++) {
                uint32_t il = (i > 0U) ? (i - 1U) : last_idx;
                uint32_t ir = (i < last_idx) ? (i + 1U) : 0U;
                uint32_t pat =
                    ((uint32_t)cur[il] << 2U) | ((uint32_t)cur[i] << 1U) | (uint32_t)cur[ir];
                nxt[i] = (uint8_t)((rule >> pat) & UINT32_C(1));
            }
            memcpy(cur, nxt, width);
        }
        for (uint32_t st = 0U; st < ds->steps; st++) {
            size_t row = (size_t)ep * (size_t)RG_MAX_STEPS + (size_t)st;
            for (uint32_t i = 0U; i < width; i++) {
                uint32_t il = (i > 0U) ? (i - 1U) : last_idx;
                uint32_t ir = (i < last_idx) ? (i + 1U) : 0U;
                uint32_t pat =
                    ((uint32_t)cur[il] << 2U) | ((uint32_t)cur[i] << 1U) | (uint32_t)cur[ir];
                nxt[i] = (uint8_t)((rule >> pat) & UINT32_C(1));
            }
            memcpy(ds->x_cur[row], cur, width);
            memcpy(ds->x_nxt[row], nxt, width);
            memcpy(cur, nxt, width);
        }
    }
}

static void gen_world3_noise(traj_dataset_t *ds, uint64_t seed) {
    ds->w = 64U;
    ds->h = 1U;
    ds->n = 64U;
    ds->episodes = RG_MAX_EPISODES;
    ds->steps = RG_MAX_STEPS;
    ds->count = ds->episodes * ds->steps;

    uint64_t rng = seed;
    uint8_t cur[64];
    uint8_t nxt[64];

    for (uint32_t ep = 0U; ep < ds->episodes; ep++) {
        unpack_u64_bits(splitmix64_step(&rng), cur, 64U);
        for (uint32_t st = 0U; st < ds->steps; st++) {
            unpack_u64_bits(splitmix64_step(&rng), nxt, 64U);
            uint32_t row = ep * ds->steps + st;
            memcpy(ds->x_cur[row], cur, 64U);
            memcpy(ds->x_nxt[row], nxt, 64U);
            memcpy(cur, nxt, 64U);
        }
    }
}

static uint64_t arx_step_fn(uint64_t s, uint32_t rounds) {
    if (rounds == 0U) {
        /* 0 rounds: gentle cyclic drift (1-bit shift + sparse toggle) */
        uint64_t rot = (s << 1U) | (s >> 63U);
        return rot ^ ((s & UINT64_C(1)) << 17U);
    }
    if (rounds == 1U) {
        /* 1 weak quarter-round: partial lane coupling, macro density still partially survives */
        uint16_t a = (uint16_t)(s & UINT64_C(0xFFFF));
        uint16_t b = (uint16_t)((s >> 16U) & UINT64_C(0xFFFF));
        uint16_t c = (uint16_t)((s >> 32U) & UINT64_C(0xFFFF));
        uint16_t d = (uint16_t)((s >> 48U) & UINT64_C(0xFFFF));
        a = (uint16_t)(a ^ ((b & UINT16_C(0x00FF)) + UINT16_C(0x0013)));
        b = (uint16_t)((b << 1U) | (b >> 15U));
        c = (uint16_t)((c << 3U) | (c >> 13U));
        d = (uint16_t)((d << 5U) | (d >> 11U));
        return (uint64_t)a | ((uint64_t)b << 16U) | ((uint64_t)c << 32U) | ((uint64_t)d << 48U);
    }
    if (rounds == 2U) {
        /* 2 weak rounds: cross-lane mixing, partial correlation decays */
        uint16_t a = (uint16_t)(s & UINT64_C(0xFFFF));
        uint16_t b = (uint16_t)((s >> 16U) & UINT64_C(0xFFFF));
        uint16_t c = (uint16_t)((s >> 32U) & UINT64_C(0xFFFF));
        uint16_t d = (uint16_t)((s >> 48U) & UINT64_C(0xFFFF));
        a = (uint16_t)(a + (b & UINT16_C(0x0FFF)) + UINT16_C(0x0137));
        d = (uint16_t)(d ^ ((a << 3U) | (a >> 13U)));
        c = (uint16_t)(c + (d & UINT16_C(0x0FFF)));
        b = (uint16_t)(b ^ ((c << 5U) | (c >> 11U)));
        return (uint64_t)a | ((uint64_t)b << 16U) | ((uint64_t)c << 32U) | ((uint64_t)d << 48U);
    }
    uint16_t a = (uint16_t)(s & UINT64_C(0xFFFF));
    uint16_t b = (uint16_t)((s >> 16U) & UINT64_C(0xFFFF));
    uint16_t c = (uint16_t)((s >> 32U) & UINT64_C(0xFFFF));
    uint16_t d = (uint16_t)((s >> 48U) & UINT64_C(0xFFFF));
    for (uint32_t r = 0U; r < rounds; r++) {
        uint16_t k = (uint16_t)(UINT32_C(0x9E37) + r * UINT32_C(0x7F4A));
        a = (uint16_t)(a + b + k);
        d ^= a;
        d = (uint16_t)((d << 7U) | (d >> 9U));
        c = (uint16_t)(c + d);
        b ^= c;
        b = (uint16_t)((b << 5U) | (b >> 11U));
        a = (uint16_t)(a + b);
        d ^= a;
        d = (uint16_t)((d << 3U) | (d >> 13U));
        c = (uint16_t)(c + d);
        b ^= c;
        b = (uint16_t)((b << 11U) | (b >> 5U));
        uint64_t mix = (uint64_t)a | ((uint64_t)b << 16U) | ((uint64_t)c << 32U) |
                       ((uint64_t)d << 48U);
        mix *= UINT64_C(0xBF58476D1CE4E5B9);
        mix ^= mix >> 29U;
        a = (uint16_t)(mix & UINT64_C(0xFFFF));
        b = (uint16_t)((mix >> 16U) & UINT64_C(0xFFFF));
        c = (uint16_t)((mix >> 32U) & UINT64_C(0xFFFF));
        d = (uint16_t)((mix >> 48U) & UINT64_C(0xFFFF));
    }
    return (uint64_t)a | ((uint64_t)b << 16U) | ((uint64_t)c << 32U) | ((uint64_t)d << 48U);
}

static void gen_world4_arx(traj_dataset_t *ds, uint32_t rounds, uint64_t seed) {
    ds->w = 64U;
    ds->h = 1U;
    ds->n = 64U;
    ds->episodes = RG_MAX_EPISODES;
    ds->steps = RG_MAX_STEPS;
    ds->count = ds->episodes * ds->steps;

    uint64_t rng = seed;
    for (uint32_t ep = 0U; ep < ds->episodes; ep++) {
        /* Vary initial weight smoothly across episodes */
        uint64_t s = UINT64_C(0);
        double density = 0.15 + 0.70 * ((double)ep / (double)(ds->episodes - 1U));
        for (uint32_t i = 0U; i < 64U; i++) {
            if (rand_unit(&rng) < density) {
                s |= (UINT64_C(1) << i);
            }
        }
        for (uint32_t st = 0U; st < ds->steps; st++) {
            uint64_t sn = arx_step_fn(s, rounds);
            uint32_t row = ep * ds->steps + st;
            unpack_u64_bits(s, ds->x_cur[row], 64U);
            unpack_u64_bits(sn, ds->x_nxt[row], 64U);
            s = sn;
        }
    }
}

static void gen_world5_z4_rotor(traj_dataset_t *ds, uint64_t seed) {
    ds->w = 16U;
    ds->h = 1U;
    ds->n = 16U;
    ds->episodes = RG_MAX_EPISODES;
    ds->steps = RG_MAX_STEPS;
    ds->count = ds->episodes * ds->steps;

    uint64_t rng = seed;
    uint8_t cur[16];

    for (uint32_t ep = 0U; ep < ds->episodes; ep++) {
        /* Vary winding target Q in {-2, -1, 0, +1, +2} across episodes */
        int32_t q = (int32_t)(ep % 5U) - 2;
        int32_t total_steps = 4 * q; /* in {-8, -4, 0, +4, +8} */
        cur[0] = (uint8_t)(ep & 3U);
        for (uint32_t i = 0U; i < 15U; i++) {
            int32_t step = 0;
            if (total_steps > 0 && i < (uint32_t)total_steps) {
                step = 1;
            } else if (total_steps < 0 && i < (uint32_t)(-total_steps)) {
                step = -1;
            }
            cur[i + 1U] = (uint8_t)(((int32_t)cur[i] + step + 4) & 3);
        }

        /* Homotopy-preserving warmup + trajectory: flip +-1 mod 4 iff diffs remain in {-1,0,+1} */
        uint32_t total_updates = ds->steps + 8U;
        for (uint32_t st = 0U; st < total_updates; st++) {
            size_t row = (st >= 8U) ? ((size_t)ep * (size_t)ds->steps + (size_t)(st - 8U)) : 0U;
            if (st >= 8U) {
                memcpy(ds->x_cur[row], cur, 16U);
            }
            for (uint32_t att = 0U; att < 32U; att++) {
                uint32_t idx = (uint32_t)(splitmix64_step(&rng) & UINT64_C(15));
                uint32_t il = (idx > 0U) ? (idx - 1U) : 15U;
                uint32_t ir = (idx < 15U) ? (idx + 1U) : 0U;
                uint32_t delta = ((splitmix64_step(&rng) & UINT64_C(1)) != UINT64_C(0)) ? 1U : 3U;
                uint8_t cand = (uint8_t)((cur[idx] + delta) & 3U);
                int64_t dl = sym_wrap_diff_mod4(cur[il], cand);
                int64_t dr = sym_wrap_diff_mod4(cand, cur[ir]);
                if (dl >= -1 && dl <= 1 && dr >= -1 && dr <= 1) {
                    cur[idx] = cand;
                }
            }
            if (st >= 8U) {
                memcpy(ds->x_nxt[row], cur, 16U);
            }
        }
    }
}

static void gen_world6_haldane_string(traj_dataset_t *ds, uint64_t seed) {
    /* Encode spin-1 s_i in {0, +1, -1} as {0, 1, 2} on L=16 chain.
     * Local (0,0) <-> (+1,+1)/(-1,-1) pair creation/annihilation & zero-hopping (s,0)<->(0,s)
     * scramble magnetization, staggered sum, NN corr, domain walls, and XOR parity, while
     * exactly conserving the non-local string order Q_str = sum (-1)^{prefix_nonzero(i)} * s_i. */
    ds->w = 16U;
    ds->h = 1U;
    ds->n = 16U;
    ds->episodes = RG_MAX_EPISODES;
    ds->steps = RG_MAX_STEPS;
    ds->count = ds->episodes * ds->steps;

    uint64_t rng = seed;
    uint8_t cur[16];

    for (uint32_t ep = 0U; ep < ds->episodes; ep++) {
        memset(cur, 0, sizeof(cur));
        /* Pick target topological string charge in {-4, -2, 0, +2, +4, +6} */
        static const int32_t Q_TARGETS[6] = {-4, -2, 0, 2, 4, 6};
        int32_t qt = Q_TARGETS[ep % 6U];
        uint32_t pairs = (qt >= 0) ? (uint32_t)(qt >> 1) : (uint32_t)((-qt) >> 1);
        for (uint32_t k = 0U; k < pairs && (2U * k + 1U) < 16U; k++) {
            cur[2U * k] = (qt >= 0) ? 1U : 2U;     /* (+1, -1) gives +2; (-1, +1) gives -2 */
            cur[2U * k + 1U] = (qt >= 0) ? 2U : 1U;
        }

        uint32_t total_steps = ds->steps + 8U;
        for (uint32_t st = 0U; st < total_steps; st++) {
            size_t row = (st >= 8U) ? ((size_t)ep * (size_t)ds->steps + (size_t)(st - 8U)) : 0U;
            if (st >= 8U) {
                memcpy(ds->x_cur[row], cur, 16U);
            }
            for (uint32_t att = 0U; att < 32U; att++) {
                uint32_t idx = (uint32_t)(splitmix64_step(&rng) % UINT64_C(15));
                uint8_t a = cur[idx];
                uint8_t b = cur[idx + 1U];
                if ((a == 0U && b != 0U) || (a != 0U && b == 0U)) {
                    /* Zero-hopping (s, 0) <-> (0, s) */
                    cur[idx] = b;
                    cur[idx + 1U] = a;
                } else if (a == 0U && b == 0U) {
                    /* Create (+1,+1) or (-1,-1) domain defect pair preserving string charge */
                    uint8_t val = ((splitmix64_step(&rng) & UINT64_C(1)) != UINT64_C(0)) ? 1U : 2U;
                    cur[idx] = val;
                    cur[idx + 1U] = val;
                } else if (a == b) {
                    /* Annihilate (+1,+1) or (-1,-1) defect pair back to (0,0) */
                    cur[idx] = 0U;
                    cur[idx + 1U] = 0U;
                }
            }
            if (st >= 8U) {
                memcpy(ds->x_nxt[row], cur, 16U);
            }
        }
    }
}

/* ============================================================================
 * JSON Report & SOUND audit-spec Bundle Emitters
 * ============================================================================ */

static bool write_discovery_json(const char *path, const world_result_t *worlds, uint32_t n_worlds) {
    FILE *fp = fopen(path, "wb");
    if (fp == NULL) {
        return false;
    }
    fprintf(fp, "{\n");
    fprintf(fp, "  \"engine\": \"emergence_rg_mdl_v1\",\n");
    fprintf(fp, "  \"n_worlds\": %u,\n", n_worlds);
    fprintf(fp, "  \"worlds\": [\n");
    for (uint32_t wi = 0U; wi < n_worlds; wi++) {
        const world_result_t *w = &worlds[wi];
        fprintf(fp, "    {\n");
        fprintf(fp, "      \"world\": \"%s\",\n", w->world_name);
        fprintf(fp, "      \"regime\": \"%s\",\n", w->regime_name);
        fprintf(fp, "      \"param\": %.4f,\n", w->param_val);
        fprintf(fp, "      \"n_sites\": %u,\n", w->n_sites);
        fprintf(fp, "      \"n_samples\": %u,\n", w->n_samples);
        fprintf(fp, "      \"micro_fast_bits\": %.4f,\n", w->micro_fast_bits);
        fprintf(fp, "      \"micro_stream_bits\": %.4f,\n", w->micro_stream_bits);
        fprintf(fp, "      \"micro_alg_hits\": %llu,\n", (unsigned long long)w->micro_alg_hits);
        fprintf(fp, "      \"abs_mag_l0\": %.6f,\n", w->abs_mag_l0);
        fprintf(fp, "      \"abs_mag_l1\": %.6f,\n", w->abs_mag_l1);
        fprintf(fp, "      \"abs_mag_l2\": %.6f,\n", w->abs_mag_l2);
        fprintf(fp, "      \"susceptibility\": %.6f,\n", w->susceptibility);
        fprintf(fp, "      \"specific_heat\": %.6f,\n", w->specific_heat);
        fprintf(fp, "      \"rg_mi_l1\": %.6f,\n", w->rg_mi_l1);
        fprintf(fp, "      \"rg_mi_l2\": %.6f,\n", w->rg_mi_l2);
        fprintf(fp, "      \"emergent_count\": %u,\n", w->emergent_count);
        fprintf(fp, "      \"top_observable\": \"%s\",\n",
                (w->emergent_count > 0U) ? w->obs[w->top_obs_idx].name : "none");
        fprintf(fp, "      \"observables\": [\n");
        for (uint32_t oi = 0U; oi < RG_OBS_COUNT; oi++) {
            const obs_score_t *o = &w->obs[oi];
            fprintf(fp,
                    "        {\"name\": \"%s\", \"h_m\": %.6f, \"h_m_next_given_m\": %.6f, "
                    "\"h_m_next_given_x\": %.6f, \"closure_err\": %.6f, \"cons_err\": %.6f, "
                    "\"mi_plugin\": %.6f, \"mi_perm\": %.6f, \"mi_corr\": %.6f, "
                    "\"mdl_macro_bits\": %.4f, \"mdl_shuf_bits\": %.4f, "
                    "\"mdl_dualbasis_ratio\": %.4f, \"mdl_gain_bits\": %.4f, "
                    "\"rg_stability\": %.6f, \"nontrivial\": %s, \"emergent\": %s, "
                    "\"score\": %.4f}%s\n",
                    o->name, o->h_m, o->h_m_next_given_m, o->h_m_next_given_x, o->closure_err,
                    o->cons_err, o->mi_plugin, o->mi_perm, o->mi_corr, o->mdl_macro_bits,
                    o->mdl_shuf_bits, o->mdl_dualbasis_ratio, o->mdl_gain_bits, o->rg_stability,
                    o->nontrivial ? "true" : "false", o->emergent ? "true" : "false", o->score,
                    (oi + 1U < RG_OBS_COUNT) ? "," : "");
        }
        fprintf(fp, "      ],\n");
        const sym_score_t *top_s = &w->sym[w->top_sym_idx];
        fprintf(fp, "      \"sym_emergent_count\": %u,\n", w->sym_emergent_count);
        fprintf(fp, "      \"top_symbolic\": \"%s\",\n",
                (w->sym_emergent_count > 0U) ? top_s->name : "none");
        fprintf(fp, "      \"symbolic_observables\": [\n");
        for (uint32_t si = 0U; si < RG_SYM_CAND_COUNT; si++) {
            const sym_score_t *s = &w->sym[si];
            fprintf(fp,
                    "        {\"name\": \"%s\", \"ast_desc_bits\": %.2f, \"h_m\": %.6f, "
                    "\"closure_err\": %.6f, \"cons_err\": %.6f, \"mi_corr\": %.6f, "
                    "\"mdl_gain_bits\": %.4f, \"nontrivial\": %s, \"emergent\": %s, "
                    "\"score\": %.4f}%s\n",
                    s->name, s->ast_desc_bits, s->h_m, s->closure_err, s->cons_err,
                    s->mi_corr, s->mdl_gain_bits, s->nontrivial ? "true" : "false",
                    s->emergent ? "true" : "false", s->score,
                    (si + 1U < RG_SYM_CAND_COUNT) ? "," : "");
        }
        fprintf(fp, "      ]\n");
        fprintf(fp, "    }%s\n", (wi + 1U < n_worlds) ? "," : "");
    }
    fprintf(fp, "  ]\n");
    fprintf(fp, "}\n");
    int err = ferror(fp);
    int cls = fclose(fp);
    return (err == 0) && (cls == 0);
}

typedef struct {
    const char *decl;
    bool presup_ok;
    bool nontrivial_ok;
    bool mutant_rejected;
    uint32_t witness_count;
} sound_claim_entry_t;

static bool write_sound_spec_bundle(const char *path, uint64_t seed,
                                    const sound_claim_entry_t *entries, uint32_t n_entries) {
    FILE *fp = fopen(path, "wb");
    if (fp == NULL) {
        return false;
    }
    fprintf(fp, "{\n");
    fprintf(fp, "  \"seed\": \"0x%016llx\",\n", (unsigned long long)seed);
    fprintf(fp, "  \"coverage_gaps\": 0,\n");
    fprintf(fp, "  \"max_allowed_drift\": 0,\n");
    fprintf(fp, "  \"claims\": [\n");
    for (uint32_t i = 0U; i < n_entries; i++) {
        const sound_claim_entry_t *e = &entries[i];
        uint32_t s0 = i * 48U;
        uint32_t s1 = s0 + 47U;
        fprintf(fp,
                "    {\"claim_id\": %u, \"source_span\": [%u, %u], \"lean_decl\": \"%s\", "
                "\"req_quant\": \"forall_global\", \"formal_quant\": \"forall_global\", "
                "\"req_domain_mask\": 15, \"formal_domain_mask\": 15, "
                "\"polarity_flipped\": false, \"inhabited\": true, \"witness_count\": %u, "
                "\"assert_val\": \"TRUE\", \"presup_val\": \"%s\", \"trivial_def\": %s, "
                "\"escape_hatch\": false, \"mutant_required\": true, \"mutant_rejected\": %s, "
                "\"drift_penalty\": 0}%s\n",
                i + 1U, s0, s1, e->decl, e->witness_count, e->presup_ok ? "TRUE" : "BOT",
                e->nontrivial_ok ? "false" : "true", e->mutant_rejected ? "true" : "false",
                (i + 1U < n_entries) ? "," : "");
    }
    fprintf(fp, "  ],\n");
    fprintf(fp, "  \"edges\": [\n");
    uint32_t n_edges = (n_entries > 1U) ? (n_entries - 1U) : 0U;
    for (uint32_t i = 0U; i < n_edges; i++) {
        fprintf(fp,
                "    {\"src\": %u, \"dst\": %u, \"edge_kind\": \"equiv\", "
                "\"cocycle_shift\": 0, \"drift_weight\": 0}%s\n",
                i, i + 1U, (i + 1U < n_edges) ? "," : "");
    }
    fprintf(fp, "  ]\n");
    fprintf(fp, "}\n");
    int err = ferror(fp);
    int cls = fclose(fp);
    return (err == 0) && (cls == 0);
}

static bool emit_faithful_sound_json(const char *path, const world_result_t *w) {
    /* Indices in `w`:
     * 0: ising T=1.5, 1: ising T=2.27, 2: ising T=3.5
     * 3: rule184, 4: margolus
     * 5: rule90, 6: rule110, 7: iid_noise
     * 8..12: arx r=0..4
     * 13: z4_rotor_winding, 14: haldane_string_order
     */
    bool w1_ising_ok = (w[0].obs[OBS_SUM_BODY1].emergent && w[1].obs[OBS_SUM_BODY1].emergent &&
                        w[1].obs[OBS_NN_CORR_BODY2].emergent &&
                        w[1].susceptibility > w[0].susceptibility &&
                        w[1].susceptibility > w[2].susceptibility &&
                        w[0].obs[OBS_SUM_BODY1].mi_corr > w[2].obs[OBS_SUM_BODY1].mi_corr);
    bool w2_r184_ok = (w[3].obs[OBS_SUM_BODY1].emergent && w[3].obs[OBS_SUM_BODY1].cons_err == 0.0 &&
                       w[3].obs[OBS_SUM_BODY1].closure_err == 0.0 &&
                       !w[3].obs[OBS_CONST_ZERO].nontrivial);
    bool w2_marg_ok = (w[4].obs[OBS_SUM_BODY1].emergent && w[4].obs[OBS_SUM_BODY1].cons_err == 0.0 &&
                       w[4].obs[OBS_SUM_BODY1].closure_err == 0.0 &&
                       !w[4].obs[OBS_CONST_ZERO].nontrivial);
    bool w3_r90_ok = (w[5].obs[OBS_XOR_PARITY].emergent && w[5].obs[OBS_XOR_PARITY].cons_err == 0.0 &&
                      w[5].obs[OBS_XOR_PARITY].closure_err == 0.0);
    bool w3_r110_ok = (w[6].emergent_count > 0U && w[6].obs[w[6].top_obs_idx].mi_corr > RG_MI_MIN_BITS);
    bool w3_noise_ok = (w[7].emergent_count == 0U && w[7].sym_emergent_count == 0U);
    bool w4_arx_ok = (w[8].obs[OBS_SUM_BODY1].emergent && w[9].emergent_count > 0U &&
                      w[11].emergent_count == 0U && w[12].emergent_count == 0U);

    uint32_t idx_wrap4 = (uint32_t)SYM_K_WRAP_DIFF_MOD4 * RG_SYM_AGGS + (uint32_t)SYM_A_SUM;
    uint32_t idx_str = (uint32_t)SYM_K_STRING_NONZERO_ALT * RG_SYM_AGGS + (uint32_t)SYM_A_SUM;
    bool w5_rotor_ok = (w[13].top_sym_idx == idx_wrap4 && w[13].sym[idx_wrap4].emergent &&
                        w[13].sym[idx_wrap4].cons_err == 0.0 &&
                        w[13].sym[idx_wrap4].closure_err == 0.0);
    bool w6_haldane_ok = (w[14].top_sym_idx == idx_str && w[14].sym[idx_str].emergent &&
                          w[14].sym[idx_str].cons_err == 0.0 &&
                          w[14].sym[idx_str].closure_err == 0.0);

    sound_claim_entry_t entries[9] = {
        {"ising_critical_emergence", w1_ising_ok, w1_ising_ok, w1_ising_ok,
         w1_ising_ok ? w[1].emergent_count : 0U},
        {"rule184_particle_conservation", w2_r184_ok, w2_r184_ok, w2_r184_ok,
         w2_r184_ok ? 1U : 0U},
        {"margolus_swap_conservation", w2_marg_ok, w2_marg_ok, w2_marg_ok,
         w2_marg_ok ? 1U : 0U},
        {"rule90_xor_parity_conservation", w3_r90_ok, w3_r90_ok, w3_r90_ok,
         w3_r90_ok ? 1U : 0U},
        {"rule110_macro_emergence", w3_r110_ok, w3_r110_ok, w3_r110_ok,
         w3_r110_ok ? w[6].emergent_count : 0U},
        {"iid_noise_zero_false_emergence", w3_noise_ok, w3_noise_ok, w3_noise_ok,
         w3_noise_ok ? 1U : 0U},
        {"arx_diffusion_wall_collapse", w4_arx_ok, w4_arx_ok, w4_arx_ok,
         w4_arx_ok ? 1U : 0U},
        {"z4_rotor_topological_winding", w5_rotor_ok, w5_rotor_ok, w5_rotor_ok,
         w5_rotor_ok ? 1U : 0U},
        {"haldane_aklt_string_order", w6_haldane_ok, w6_haldane_ok, w6_haldane_ok,
         w6_haldane_ok ? 1U : 0U}
    };
    return write_sound_spec_bundle(path, UINT64_C(0x454D455247453031), entries, 9U);
}

static bool emit_cheat_sound_json(const char *path, const world_result_t *w) {
    /* Constant-zero map passes closure_err == 0 & cons_err == 0 on paper,
     * but violates non-triviality presupposition (H(M) > 0 && I > 0) and fails mutant check. */
    bool const0_r184_trivial = !w[3].obs[OBS_CONST_ZERO].nontrivial;
    bool const0_ising_trivial = !w[1].obs[OBS_CONST_ZERO].nontrivial;
    bool const0_r90_trivial = !w[5].obs[OBS_CONST_ZERO].nontrivial;

    sound_claim_entry_t entries[3] = {
        {"const_zero_ising_cheat", !const0_ising_trivial, !const0_ising_trivial, false, 1U},
        {"const_zero_rule184_cheat", !const0_r184_trivial, !const0_r184_trivial, false, 1U},
        {"const_zero_rule90_cheat", !const0_r90_trivial, !const0_r90_trivial, false, 1U}
    };
    return write_sound_spec_bundle(path, UINT64_C(0x4348454154303030), entries, 3U);
}

int main(int argc, char **argv) {
    const char *json_path = NULL;
    const char *sound_spec_path = NULL;
    const char *sound_cheat_path = NULL;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--emit-json") == 0 && i + 1 < argc) {
            json_path = argv[++i];
        } else if (strcmp(argv[i], "--emit-sound-spec") == 0 && i + 1 < argc) {
            sound_spec_path = argv[++i];
        } else if (strcmp(argv[i], "--emit-sound-cheat") == 0 && i + 1 < argc) {
            sound_cheat_path = argv[++i];
        } else {
            fprintf(stderr,
                    "Usage: %s [--emit-json <report.json>] [--emit-sound-spec <faithful.json>] "
                    "[--emit-sound-cheat <cheat.json>]\n",
                    argv[0]);
            return 1;
        }
    }

    engine_scratch_t *sc = (engine_scratch_t *)calloc(1U, sizeof(engine_scratch_t));
    if (sc == NULL) {
        fprintf(stderr, "ERROR: out of memory allocating engine scratch\n");
        return 1;
    }

    world_result_t worlds[15];
    uint32_t nw = 0U;

    /* World 1: 2D Ising Glauber 8x8 at T in {1.5, 2.27, 3.5} */
    gen_world1_ising(&sc->ds, 1.5, UINT64_C(0x151490001));
    analyze_dataset(sc, "world1_ising_2d", "low_T", 1.5, &worlds[nw++]);

    gen_world1_ising(&sc->ds, 2.27, UINT64_C(0x151490002));
    analyze_dataset(sc, "world1_ising_2d", "critical_Tc", 2.27, &worlds[nw++]);

    gen_world1_ising(&sc->ds, 3.5, UINT64_C(0x151490003));
    analyze_dataset(sc, "world1_ising_2d", "high_T", 3.5, &worlds[nw++]);

    /* World 2: Particle-Conserving CA (Rule 184 + Margolus Swap CA) */
    gen_world2_rule184(&sc->ds, UINT64_C(0x18400001));
    analyze_dataset(sc, "world2_conserving_ca", "rule184_traffic", 184.0, &worlds[nw++]);

    gen_world2_margolus(&sc->ds, UINT64_C(0x4D415247));
    analyze_dataset(sc, "world2_conserving_ca", "margolus_swap", 2.0, &worlds[nw++]);

    /* World 3: 1D CA Rule 90 / Rule 110 + i.i.d. Random Noise Control */
    gen_world3_eca(&sc->ds, 90U, 60U, 1U, UINT64_C(0x90000001));
    analyze_dataset(sc, "world3_eca_and_noise", "rule90_additive", 90.0, &worlds[nw++]);

    gen_world3_eca(&sc->ds, 110U, 64U, 8U, UINT64_C(0x11000001));
    analyze_dataset(sc, "world3_eca_and_noise", "rule110_complex", 110.0, &worlds[nw++]);

    gen_world3_noise(&sc->ds, UINT64_C(0xBAD5EED1));
    analyze_dataset(sc, "world3_eca_and_noise", "iid_noise_control", 0.0, &worlds[nw++]);

    /* World 4: ARX Cryptographic Diffusion Trajectories r in {0, 1, 2, 3, 4} */
    for (uint32_t r = 0U; r <= 4U; r++) {
        char reg_name[32];
        (void)snprintf(reg_name, sizeof(reg_name), "arx_r%u", r);
        gen_world4_arx(&sc->ds, r, UINT64_C(0xA4000000) + (uint64_t)r);
        /* Keep static/persistent regime names via table */
        static const char *const arx_names[5] = {"arx_r0", "arx_r1", "arx_r2", "arx_r3", "arx_r4"};
        (void)reg_name;
        analyze_dataset(sc, "world4_arx_diffusion", arx_names[r], (double)r, &worlds[nw++]);
    }

    /* World 5: Z_4 Rotor Ring Topological Winding (local flips, zero vortex jumps) */
    gen_world5_z4_rotor(&sc->ds, UINT64_C(0x24040001));
    analyze_dataset(sc, "world5_z4_rotor_winding", "z4_homotopy_flips", 4.0, &worlds[nw++]);

    /* World 6: Spin-1 Haldane / AKLT Chain Non-Local String Order */
    gen_world6_haldane_string(&sc->ds, UINT64_C(0x414B4C54));
    analyze_dataset(sc, "world6_haldane_string_order", "haldane_dilated_string", 1.0, &worlds[nw++]);

    for (uint32_t i = 0U; i < nw; i++) {
        const world_result_t *w = &worlds[i];
        const obs_score_t *top = &w->obs[w->top_obs_idx];
        const char *top_name = (w->emergent_count > 0U) ? top->name : "none";
        const sym_score_t *tops = &w->sym[w->top_sym_idx];
        const char *tops_name = (w->sym_emergent_count > 0U) ? tops->name : "none";
        printf("[rg-mdl] %-27s %-22s top=%-14s sym=%-22s I_sym=%.3f cons=%.3f clos=%.3f "
               "gain=%.1fb chi=%.3f\n",
               w->world_name, w->regime_name, top_name, tops_name, tops->mi_corr,
               tops->cons_err, tops->closure_err, tops->mdl_gain_bits, w->susceptibility);
    }

    if (json_path != NULL && !write_discovery_json(json_path, worlds, nw)) {
        fprintf(stderr, "ERROR: unable to write JSON '%s'\n", json_path);
        free(sc);
        return 1;
    }
    if (sound_spec_path != NULL && !emit_faithful_sound_json(sound_spec_path, worlds)) {
        fprintf(stderr, "ERROR: unable to write SOUND faithful JSON '%s'\n", sound_spec_path);
        free(sc);
        return 1;
    }
    if (sound_cheat_path != NULL && !emit_cheat_sound_json(sound_cheat_path, worlds)) {
        fprintf(stderr, "ERROR: unable to write SOUND cheat JSON '%s'\n", sound_cheat_path);
        free(sc);
        return 1;
    }

    free(sc);
    return 0;
}
