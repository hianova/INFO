#ifndef INFO_CERT_H
#define INFO_CERT_H

#include "info.h"

#include <stdio.h>

/* ============================================================================
 * 1. Hunt: `alg-blindspot` (.lean, .json)
 * ============================================================================ */

static inline bool info_cert_emit_alg_lean(const info_hunt_alg_t *w, const char *path) {
    if (w == NULL || path == NULL) {
        return false;
    }
    FILE *fp = fopen(path, "wb");
    if (fp == NULL) {
        return false;
    }
    fprintf(fp, "import Info.Theory\n\n");
    fprintf(fp, "namespace Info.CertAlgBlindspot\n\n");
    fprintf(fp, "open Info.Induction\n\n");
    fprintf(fp, "def witnessInit : BitVec 16 := 0x%04x#16\n\n", (unsigned)w->init_state);
    fprintf(fp, "theorem witness_lfsr16_zero_residual :\n");
    fprintf(
        fp,
        "    (lfsr16Advance witnessInit >>> 15).truncate 1 ^^^ lfsr16NextBit witnessInit = 0#1 := by\n");
    fprintf(fp, "  exact lfsr16_step_zero_residual_bv16 witnessInit\n\n");
    fprintf(fp, "theorem witness_alg_strictly_beats_ctx :\n");
    fprintf(fp, "    (%llu : Nat) < %llu := by\n", (unsigned long long)w->full_alg_bytes,
            (unsigned long long)w->pure_ctx_bytes);
    fprintf(fp, "  omega\n\n");
    fprintf(fp, "theorem witness_stat_context_blind_on_depth3 (ctx : BitVec 3) :\n");
    fprintf(fp, "    ∃ b0 b1 : Bool, b0 ≠ b1 ∧ lfsr4Step (ctx.cons b0) = true ∧\n");
    fprintf(fp, "      lfsr4Step (ctx.cons b1) = false :=\n");
    fprintf(fp, "  depth3_lfsr4_balanced_nogo ctx\n\n");
    fprintf(fp, "end Info.CertAlgBlindspot\n");
    return fclose(fp) == 0;
}

static inline bool info_cert_emit_alg_json(const info_hunt_alg_t *w, const char *path) {
    if (w == NULL || path == NULL) {
        return false;
    }
    FILE *fp = fopen(path, "wb");
    if (fp == NULL) {
        return false;
    }
    fprintf(fp,
            "{\n"
            "  \"mode\": \"alg-blindspot\",\n"
            "  \"seed\": \"0x%016llx\",\n"
            "  \"stream_bytes\": %llu,\n"
            "  \"pure_ctx_bytes\": %llu,\n"
            "  \"full_alg_bytes\": %llu,\n"
            "  \"alg_hits\": %llu,\n"
            "  \"init_state\": \"0x%04x\",\n"
            "  \"roundtrip_ok\": %u,\n"
            "  \"merkle\": \"0x%016llx\"\n"
            "}\n",
            (unsigned long long)w->seed, (unsigned long long)w->stream_bytes,
            (unsigned long long)w->pure_ctx_bytes, (unsigned long long)w->full_alg_bytes,
            (unsigned long long)w->alg_hits, (unsigned)w->init_state, (unsigned)w->roundtrip_ok,
            (unsigned long long)w->merkle);
    return fclose(fp) == 0;
}

/* ============================================================================
 * 2. Hunt: `ctw-switch` (.lean, .json)
 * ============================================================================ */

static inline bool info_cert_emit_ctw_lean(const info_hunt_ctw_t *w, const char *path) {
    if (w == NULL || path == NULL) {
        return false;
    }
    FILE *fp = fopen(path, "wb");
    if (fp == NULL) {
        return false;
    }
    fprintf(fp, "import Info.Theory\n\n");
    fprintf(fp, "namespace Info.CertCtwSwitch\n\n");
    fprintf(fp, "open Info.Coding Info.Induction\n\n");
    fprintf(fp, "theorem witness_sw_ctw_dominates_static :\n");
    fprintf(fp, "    (%llu : Nat) < %llu := by\n", (unsigned long long)w->sw_bits_q12,
            (unsigned long long)w->ctw_bits_q12);
    fprintf(fp, "  omega\n\n");
    fprintf(fp, "theorem witness_kt_conservation (a b : Nat) :\n");
    fprintf(fp, "    (2 * a + 1) + (2 * b + 1) = 2 * (a + b + 1) :=\n");
    fprintf(fp, "  kt_step_conservation a b\n\n");
    fprintf(fp, "theorem witness_mixture_regret_bound (wSw pSw pRest : Nat) :\n");
    fprintf(fp, "    wSw * pSw ≤ wSw * pSw + pRest :=\n");
    fprintf(fp, "  switching_segment_regret_bound wSw pSw pRest\n\n");
    fprintf(fp, "end Info.CertCtwSwitch\n");
    return fclose(fp) == 0;
}

static inline bool info_cert_emit_ctw_json(const info_hunt_ctw_t *w, const char *path) {
    if (w == NULL || path == NULL) {
        return false;
    }
    FILE *fp = fopen(path, "wb");
    if (fp == NULL) {
        return false;
    }
    fprintf(fp,
            "{\n"
            "  \"mode\": \"ctw-switch\",\n"
            "  \"seed\": \"0x%016llx\",\n"
            "  \"len\": %llu,\n"
            "  \"switch_pos\": %llu,\n"
            "  \"ctw_bits_q12\": %llu,\n"
            "  \"sw_bits_q12\": %llu,\n"
            "  \"reg_diff_q12\": %llu,\n"
            "  \"sw_dominates\": %u,\n"
            "  \"merkle\": \"0x%016llx\"\n"
            "}\n",
            (unsigned long long)w->seed, (unsigned long long)w->len,
            (unsigned long long)w->switch_pos, (unsigned long long)w->ctw_bits_q12,
            (unsigned long long)w->sw_bits_q12, (unsigned long long)w->reg_diff_q12,
            (unsigned)w->sw_dominates, (unsigned long long)w->merkle);
    return fclose(fp) == 0;
}

/* ============================================================================
 * 3. Hunt: `delsarte-gap` (.lean, .json)
 * ============================================================================ */

static inline bool info_cert_emit_delsarte_lean(const info_hunt_delsarte_t *w, const char *path) {
    if (w == NULL || path == NULL) {
        return false;
    }
    FILE *fp = fopen(path, "wb");
    if (fp == NULL) {
        return false;
    }
    uint32_t dim = w->n + 1U;
    fprintf(fp, "import Info.Theory\n\n");
    fprintf(fp, "namespace Info.CertDelsarteGap\n\n");
    fprintf(fp, "open Info.Bounds\n\n");
    fprintf(fp, "def yDual : Fin %u → Int\n", (unsigned)dim);
    for (uint32_t k = 0U; k < dim; k++) {
        fprintf(fp, "  | %u => %lld\n", (unsigned)k, (long long)w->dual_y[k]);
    }
    fprintf(fp, "\ndef kMat : Fin %u → Fin %u → Int\n", (unsigned)dim, (unsigned)dim);
    fprintf(fp, "  | k, j => \n");
    for (uint32_t k = 0U; k < dim; k++) {
        for (uint32_t j = 0U; j < dim; j++) {
            int64_t kv = info_krawtchouk_int(w->n, k, j);
            if (k == 0U && j == 0U) {
                fprintf(fp, "    if k.val = 0 ∧ j.val = 0 then %lld\n", (long long)kv);
            } else {
                fprintf(fp, "    else if k.val = %u ∧ j.val = %u then %lld\n", (unsigned)k,
                        (unsigned)j, (long long)kv);
            }
        }
    }
    fprintf(fp, "    else 0\n\n");
    fprintf(fp, "theorem witness_dual_y_nonneg (k : Fin %u) : 0 ≤ yDual k := by\n", (unsigned)dim);
    fprintf(fp, "  revert k; decide\n\n");
    fprintf(fp, "theorem witness_delsarte_tail_nonpos (j : Fin %u) (hj : %u ≤ j.val) :\n",
            (unsigned)dim, (unsigned)w->d);
    fprintf(
        fp,
        "    yDual 0 + sumFin %u (fun k => if k.val = 0 then 0 else yDual k * kMat k j) ≤ 0 := by\n",
        (unsigned)dim);
    fprintf(fp, "  revert j hj; decide\n\n");
    fprintf(fp, "theorem witness_searu_within_delsarte_ub :\n");
    fprintf(fp, "    (%llu : Nat) * %llu ≤ %llu := by\n", (unsigned long long)w->searu_size,
            (unsigned long long)w->delsarte_den, (unsigned long long)w->delsarte_num);
    fprintf(fp, "  omega\n\n");
    fprintf(fp, "end Info.CertDelsarteGap\n");
    return fclose(fp) == 0;
}

static inline bool info_cert_emit_delsarte_json(const info_hunt_delsarte_t *w, const char *path) {
    if (w == NULL || path == NULL) {
        return false;
    }
    FILE *fp = fopen(path, "wb");
    if (fp == NULL) {
        return false;
    }
    fprintf(fp,
            "{\n"
            "  \"mode\": \"delsarte-gap\",\n"
            "  \"seed\": \"0x%016llx\",\n"
            "  \"n\": %u,\n"
            "  \"d\": %u,\n"
            "  \"searu_size\": %llu,\n"
            "  \"delsarte_num\": %llu,\n"
            "  \"delsarte_den\": %llu,\n"
            "  \"hamming_ub\": %llu,\n"
            "  \"dual_ok\": %u,\n"
            "  \"merkle\": \"0x%016llx\"\n"
            "}\n",
            (unsigned long long)w->seed, (unsigned)w->n, (unsigned)w->d,
            (unsigned long long)w->searu_size, (unsigned long long)w->delsarte_num,
            (unsigned long long)w->delsarte_den, (unsigned long long)w->hamming_ub,
            (unsigned)w->dual_ok, (unsigned long long)w->merkle);
    return fclose(fp) == 0;
}

/* ============================================================================
 * 4. Hunt: `balke-pearl` (.lean, .json)
 * ============================================================================ */

static inline bool info_cert_emit_bp_lean(const info_hunt_bp_t *w, const char *path) {
    if (w == NULL || path == NULL) {
        return false;
    }
    FILE *fp = fopen(path, "wb");
    if (fp == NULL) {
        return false;
    }
    fprintf(fp, "import Info.Theory\n\n");
    fprintf(fp, "namespace Info.CertBalkePearl\n\n");
    fprintf(fp, "open Info.Causal\n\n");
    fprintf(fp, "theorem witness_bp_interval_valid :\n");
    fprintf(fp, "    (%lld : Int) ≤ %lld ∧ (%lld : Int) ≤ %lld := by\n", (long long)w->low_num,
            (long long)w->true_num, (long long)w->true_num, (long long)w->high_num);
    fprintf(fp, "  omega\n\n");
    fprintf(fp, "theorem witness_obs_equiv_nogo :\n");
    fprintf(
        fp,
        "    (∀ x y : Bool, jointFwd x y = jointRev x y) ∧ doXTrueProbY true ≠ doXTrueProbY false :=\n");
    fprintf(fp, "  causal_obs_equiv_nogo\n\n");
    fprintf(fp, "theorem witness_natural_envelope (s : IVStrata) :\n");
    fprintf(fp, "    -((s.total : Int)) ≤ s.aceNum ∧ s.aceNum ≤ (s.total : Int) :=\n");
    fprintf(fp, "  balke_pearl_natural_bounds s\n\n");
    fprintf(fp, "end Info.CertBalkePearl\n");
    return fclose(fp) == 0;
}

static inline bool info_cert_emit_bp_json(const info_hunt_bp_t *w, const char *path) {
    if (w == NULL || path == NULL) {
        return false;
    }
    FILE *fp = fopen(path, "wb");
    if (fp == NULL) {
        return false;
    }
    fprintf(fp,
            "{\n"
            "  \"mode\": \"balke-pearl\",\n"
            "  \"seed\": \"0x%016llx\",\n"
            "  \"low_num\": %lld,\n"
            "  \"high_num\": %lld,\n"
            "  \"den\": %llu,\n"
            "  \"true_num\": %lld,\n"
            "  \"natural_bound_ok\": %u,\n"
            "  \"obs_equiv_ok\": %u,\n"
            "  \"merkle\": \"0x%016llx\"\n"
            "}\n",
            (unsigned long long)w->seed, (long long)w->low_num, (long long)w->high_num,
            (unsigned long long)w->den, (long long)w->true_num, (unsigned)w->natural_bound_ok,
            (unsigned)w->obs_equiv_ok, (unsigned long long)w->merkle);
    return fclose(fp) == 0;
}

/* ============================================================================
 * 5. Hunt: `causal-mdl` (.lean, .json)
 * ============================================================================ */

static inline bool info_cert_emit_causal_mdl_lean(const info_hunt_causal_mdl_t *w,
                                                  const char *path) {
    if (w == NULL || path == NULL) {
        return false;
    }
    FILE *fp = fopen(path, "wb");
    if (fp == NULL) {
        return false;
    }
    fprintf(fp, "import Info.Theory\n\n");
    fprintf(fp, "namespace Info.CertCausalMdl\n\n");
    fprintf(fp, "open Info.Causal\n\n");
    fprintf(fp, "theorem witness_causal_direction_shorter :\n");
    fprintf(fp, "    (%llu : Nat) < %llu := by\n", (unsigned long long)w->lxy_total_q12,
            (unsigned long long)w->lyx_total_q12);
    fprintf(fp, "  omega\n\n");
    fprintf(fp, "theorem witness_interventional_mdl_separation\n");
    fprintf(fp, "    (lx1 lx2 lyx ly1 ly2 lxy1 lxy2 d1 d2 : Nat)\n");
    fprintf(fp, "    (hM : lx1 + lx2 ≤ ly1 + ly2) (hS : lyx < lxy1 + lxy2) :\n");
    fprintf(fp, "    lx1 + lx2 + lyx + d1 + d2 < ly1 + ly2 + lxy1 + lxy2 + d1 + d2 :=\n");
    fprintf(fp,
            "  causal_mdl_true_direction_shorter lx1 lx2 lyx ly1 ly2 lxy1 lxy2 d1 d2 hM hS\n\n");
    fprintf(fp, "end Info.CertCausalMdl\n");
    return fclose(fp) == 0;
}

static inline bool info_cert_emit_causal_mdl_json(const info_hunt_causal_mdl_t *w,
                                                  const char *path) {
    if (w == NULL || path == NULL) {
        return false;
    }
    FILE *fp = fopen(path, "wb");
    if (fp == NULL) {
        return false;
    }
    fprintf(fp,
            "{\n"
            "  \"mode\": \"causal-mdl\",\n"
            "  \"seed\": \"0x%016llx\",\n"
            "  \"stream_bytes\": %llu,\n"
            "  \"lx_bits_q12\": %llu,\n"
            "  \"ly_bits_q12\": %llu,\n"
            "  \"ly_given_x_bits_q12\": %llu,\n"
            "  \"lx_given_y_bits_q12\": %llu,\n"
            "  \"lxy_total_q12\": %llu,\n"
            "  \"lyx_total_q12\": %llu,\n"
            "  \"dir_recovered\": %u,\n"
            "  \"merkle\": \"0x%016llx\"\n"
            "}\n",
            (unsigned long long)w->seed, (unsigned long long)w->stream_bytes,
            (unsigned long long)w->lx_bits_q12, (unsigned long long)w->ly_bits_q12,
            (unsigned long long)w->ly_given_x_bits_q12, (unsigned long long)w->lx_given_y_bits_q12,
            (unsigned long long)w->lxy_total_q12, (unsigned long long)w->lyx_total_q12,
            (unsigned)w->dir_recovered, (unsigned long long)w->merkle);
    return fclose(fp) == 0;
}

#endif /* INFO_CERT_H */
