#include "info_cert.h"
#include "info_superpos_ml_ring0.h"
#include "info_superpos_ring0.h"
#include "info_wasm_abi.h"

#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define INFO_CLI_MAX_BYTES (4U * 1024U * 1024U)

static info_codec_ws_t g_ws;
static info_hutter_ws_t g_hutter_ws;
static info_hutter_state_t g_hutter_st;
static info_cert_ws_t g_cert_ws;
static info_alpha_ws_t g_alpha_ws;
static info_mdl_sample_t g_mdl_samples[8192];
static info_mdl_spec_t g_mdl_spec;
static uint8_t g_buf_a[INFO_CLI_MAX_BYTES + 1024U];
static uint8_t g_buf_b[INFO_CLI_MAX_BYTES + 1024U];
static uint8_t g_buf_c[INFO_CLI_MAX_BYTES + 1024U];
static uint8_t g_buf_bg[INFO_CLI_MAX_BYTES + 1024U];
static uint8_t g_buf_bg_canon[INFO_CLI_MAX_BYTES + 1024U];
static uint8_t g_buf_prefix[INFO_CLI_MAX_BYTES + 1024U];
static int64_t g_i64_buf[INFO_CLI_MAX_BYTES >> 3U];
static int16_t g_i16_buf[INFO_CLI_MAX_BYTES >> 1U];
static flow_eint_t g_holo_rho_surv[1296];

static bool info_cstr_eq(const char *a, const char *b) {
    if (a == NULL || b == NULL) {
        return false;
    }
    return strcmp(a, b) == 0;
}

static bool info_parse_u64(const char *s, uint64_t *out) {
    if (s == NULL || *s == '\0' || out == NULL) {
        return false;
    }
    char *endp = NULL;
    unsigned long long v = strtoull(s, &endp, 0);
    if (endp == NULL || *endp != '\0') {
        return false;
    }
    *out = (uint64_t)v;
    return true;
}

static const char *info_parse_opt(int argc, char **argv, int start, const char *flag) {
    for (int i = start; i + 1 < argc; i++) {
        if (info_cstr_eq(argv[i], flag)) {
            return argv[i + 1];
        }
    }
    return NULL;
}

static bool info_has_flag(int argc, char **argv, int start, const char *flag) {
    for (int i = start; i < argc; i++) {
        if (info_cstr_eq(argv[i], flag)) {
            return true;
        }
    }
    return false;
}

static bool info_read_file(const char *path, uint8_t *dst, size_t cap, size_t *out_len) {
    return flow_ir_read_bytes_file(path, dst, cap, out_len);
}

static bool info_write_file(const char *path, const uint8_t *src, size_t len) {
    FILE *fp = fopen(path, "wb");
    if (fp == NULL) {
        return false;
    }
    size_t wr = (len > 0U) ? fwrite(src, 1U, len, fp) : 0U;
    int cls = fclose(fp);
    return (wr == len) && (cls == 0);
}

static bool info_mem_eq(const uint8_t *a, const uint8_t *b, size_t n) {
    for (size_t i = 0U; i < n; i++) {
        if (a[i] != b[i]) {
            return false;
        }
    }
    return true;
}

/* ============================================================================
 * T1..T16 Selftests (Zero Heap, Zero Fails)
 * ============================================================================ */

static uint32_t test_t1_t4_primitives(void) {
    uint32_t fails = UINT32_C(0);
    /* T1: E1/E2/E3 AC bit-exact roundtrip across edge lengths */
    static const size_t lens[6] = {0U, 1U, 2U, 3U, 257U, 4096U};
    for (size_t li = 0U; li < 6U; li++) {
        size_t n = lens[li];
        for (size_t i = 0U; i < n; i++) {
            g_buf_a[i] = (uint8_t)(((i * 73U + 19U) ^ (i >> 3U)) & UINT32_C(0xFF));
        }
        size_t cl = info_ac_test_roundtrip(g_buf_a, n, g_buf_b, sizeof(g_buf_b), g_buf_c);
        if (cl == 0U || (n > 0U && !info_mem_eq(g_buf_a, g_buf_c, n))) {
            fails++;
        }
    }
    /* T2: stretch / squash monotonicity & inverse agreement */
    int32_t prev_s = info_stretch(1U);
    for (uint32_t p = 16U; p <= 4095U; p += 17U) {
        int32_t st = info_stretch(p);
        if (st < prev_s) {
            fails++;
        }
        prev_s = st;
        if (p >= 64U && p <= 4032U) {
            uint32_t back = info_squash(st);
            int32_t diff = (int32_t)back - (int32_t)p;
            if (diff < -16 || diff > 16) {
                fails++;
            }
        }
    }
    /* T3: Q12 -log2 LUT exact values & monotonicity */
    uint32_t nlog_half = info_neg_log2_q12(2048U);
    uint32_t nlog_qtr = info_neg_log2_q12(1024U);
    if (nlog_half != 4096U || nlog_qtr != 8192U ||
        info_neg_log2_q12(1U) <= info_neg_log2_q12(2048U) ||
        info_neg_log2_q12(2048U) <= info_neg_log2_q12(4095U) ||
        info_neg_log2_q12(1032U) >= nlog_qtr) {
        fails++;
    }
    /* T4: INF1 short edge cases (0, 1, 2, 3, 19 bytes) + corruption rejection */
    static const size_t short_lens[5] = {0U, 1U, 2U, 3U, 19U};
    for (size_t li = 0U; li < 5U; li++) {
        size_t n = short_lens[li];
        for (size_t i = 0U; i < n; i++) {
            g_buf_a[i] = (uint8_t)('A' + (uint8_t)(i & 15U));
        }
        size_t cl = info_compress(&g_ws, g_buf_a, n, g_buf_b, sizeof(g_buf_b), INFO_CODEC_FLAG_ALG);
        size_t dl = info_decompress(&g_ws, g_buf_b, cl, g_buf_c, sizeof(g_buf_c));
        if (cl < INFO_INF1_HEADER_BYTES || dl != n ||
            (n > 0U && !info_mem_eq(g_buf_a, g_buf_c, n))) {
            fails++;
        }
        if (n > 0U) {
            g_buf_b[12] ^= UINT8_C(1); /* corrupt fnv32 */
            if (info_decompress(&g_ws, g_buf_b, cl, g_buf_c, sizeof(g_buf_c)) != SIZE_MAX) {
                fails++;
            }
        }
    }
    return fails;
}

static uint32_t test_t5_t7_codec_roundtrip(void) {
    uint32_t fails = UINT32_C(0);
    /* T5: Repetitive structured English/Code block compresses dramatically (< 1.5 bpb) & roundtrips
     */
    static const char k_sample[] =
        "theorem info_hutter_compress (x : BitVec 32) : info_decompress (info_compress x) = x := by\n"
        "  have h := arith_decode_recovers_bit_bv32 0#32 0xFFFFFFFF#32 2048#32 x\n"
        "  exact h\n";
    size_t slen = strlen(k_sample);
    size_t n = 0U;
    for (uint32_t rep = 0U; rep < 32U; rep++) {
        memcpy(g_buf_a + n, k_sample, slen);
        n += slen;
    }
    size_t cl = info_compress(&g_ws, g_buf_a, n, g_buf_b, sizeof(g_buf_b), INFO_CODEC_FLAG_ALG);
    size_t dl = info_decompress(&g_ws, g_buf_b, cl, g_buf_c, sizeof(g_buf_c));
    if (cl == 0U || cl * 8U >= n * 2U || dl != n || !info_mem_eq(g_buf_a, g_buf_c, n)) {
        fails++;
    }
    /* T5b: Order-0/1 bit-plane compression check (3 zero top bits + 5 random low bits) */
    uint64_t xr0 = UINT64_C(0xA1B2C3D4E5F60718);
    for (size_t i = 0U; i < 1024U; i++) {
        xr0 ^= (xr0 << 13U);
        xr0 ^= (xr0 >> 7U);
        xr0 ^= (xr0 << 17U);
        g_buf_c[i] = (uint8_t)(xr0 & UINT64_C(0x1F));
    }
    size_t cl_ord0 = info_compress(&g_ws, g_buf_c, 1024U, g_buf_b, sizeof(g_buf_b), UINT32_C(0));
    if (cl_ord0 == 0U || cl_ord0 > 704U) {
        fails++;
    }
    /* T5c: High-order tagged context lookup/update check: [u, v, w(u,v), r] tuples */
    uint64_t xr2 = UINT64_C(0x1122334455667788);
    for (size_t i = 0U; i < 2048U; i++) {
        xr2 ^= (xr2 << 13U);
        xr2 ^= (xr2 >> 7U);
        xr2 ^= (xr2 << 17U);
        uint32_t u = (uint32_t)(xr2 & 7U);
        uint32_t v = (uint32_t)((xr2 >> 3U) & 7U);
        uint32_t w = ((u * 37U + 11U) ^ (v * 73U + 5U) ^ ((u & v) * 19U)) & 255U;
        uint32_t r = (uint32_t)((xr2 >> 8U) & 255U);
        g_buf_c[i * 4U + 0U] = (uint8_t)u;
        g_buf_c[i * 4U + 1U] = (uint8_t)v;
        g_buf_c[i * 4U + 2U] = (uint8_t)w;
        g_buf_c[i * 4U + 3U] = (uint8_t)r;
    }
    info_stream_eval_t ev_ord2;
    info_eval_stream_bits(&g_ws, g_buf_c, 4096U, g_buf_c + 4096U, 4096U, UINT32_C(0), &ev_ord2);
    if ((ev_ord2.total_bits_q12 >> 12U) > 17400U) {
        fails++;
    }
    /* T5d: Match model hit & mismatch-cancel verification */
    uint64_t xrm = UINT64_C(0xCAFEBABEDEADBEEF);
    for (size_t i = 0U; i < 512U; i++) {
        xrm ^= (xrm << 13U);
        xrm ^= (xrm >> 7U);
        xrm ^= (xrm << 17U);
        g_buf_c[i] = (uint8_t)(xrm & 255U);
        g_buf_c[512U + i] = g_buf_c[i];
    }
    info_stream_eval_t ev_match;
    info_eval_stream_bits(&g_ws, NULL, 0U, g_buf_c, 1024U, UINT32_C(0), &ev_match);
    if (ev_match.match_hits < 3500U || ev_match.f1_bits_q12 * 16U >= ev_match.f0_bits_q12) {
        fails++;
    }
    for (size_t i = 0U; i < 256U; i++) {
        xrm ^= (xrm << 13U);
        xrm ^= (xrm >> 7U);
        xrm ^= (xrm << 17U);
        g_buf_c[i] = (uint8_t)(xrm & 255U);
        g_buf_c[256U + i] = (i < 128U) ? g_buf_c[i] : (uint8_t)(g_buf_c[i] ^ 0xFFU);
    }
    info_stream_eval_t ev_mism;
    info_eval_stream_bits(&g_ws, g_buf_c, 256U, g_buf_c + 256U, 256U, UINT32_C(0), &ev_mism);
    if ((ev_mism.f1_bits_q12 >> 12U) > 1600U) {
        fails++;
    }
    /* T6: Pseudo-random bytes must reject magic tamper & still roundtrip losslessly */
    uint64_t x = UINT64_C(0x9E3779B97F4A7C15);
    for (size_t i = 0U; i < 2048U; i++) {
        x ^= (x << 13U);
        x ^= (x >> 7U);
        x ^= (x << 17U);
        g_buf_a[i] = (uint8_t)(x & UINT64_C(0xFF));
    }
    cl = info_compress(&g_ws, g_buf_a, 2048U, g_buf_b, sizeof(g_buf_b), INFO_CODEC_FLAG_ALG);
    dl = info_decompress(&g_ws, g_buf_b, cl, g_buf_c, sizeof(g_buf_c));
    if (dl != 2048U || !info_mem_eq(g_buf_a, g_buf_c, 2048U)) {
        fails++;
    }
    g_buf_b[0] ^= UINT8_C(1);
    if (info_decompress(&g_ws, g_buf_b, cl, g_buf_c, sizeof(g_buf_c)) != SIZE_MAX) {
        fails++;
    }
    /* T7: Prefix conditional compression strictly shorter on matched domain than mismatched domain
     */
    info_stream_eval_t ev_same, ev_diff;
    size_t pfx_len = slen * 12U;
    for (size_t i = 0U; i < pfx_len; i++) {
        g_buf_c[i] = (uint8_t)((i * 199U) & UINT32_C(0xFF));
    }
    info_eval_stream_bits(&g_ws, g_buf_a, pfx_len, g_buf_a + pfx_len, slen * 4U,
                          INFO_CODEC_FLAG_ALG, &ev_same);
    info_eval_stream_bits(&g_ws, g_buf_c, pfx_len, g_buf_a + pfx_len, slen * 4U,
                          INFO_CODEC_FLAG_ALG, &ev_diff);
    if (ev_same.total_bits_q12 >= ev_diff.total_bits_q12) {
        fails++;
    }
    return fails;
}

static uint32_t test_t8_t10_separation(void) {
    uint32_t fails = UINT32_C(0);
    info_sep_atlas_t sa;
    info_classify_separation(&g_ws, g_buf_a, g_buf_b, g_buf_c, sizeof(g_buf_b), &sa);
    /* T8: LFSR-23 pure ctx >= 7.5 bpb (30720 bits) vs full alg <= 0.15 bpb (614 bits) */
    if (sa.lfsr_roundtrip_ok != 1U || sa.lfsr_ctx_bits < 30720U || sa.lfsr_alg_bits > 614U ||
        sa.lfsr_hits < 30000U) {
        fails++;
    }
    /* T9: Rule-30 32-bit CA separation */
    if (sa.ca_roundtrip_ok != 1U || sa.ca_alg_bits > 614U || sa.ca_ctx_bits < 30720U ||
        sa.ca_hits < 30000U) {
        fails++;
    }
    /* T10: Affine Mod-65536 separation */
    if (sa.aff_roundtrip_ok != 1U || sa.aff_ctx_bits < 30720U || sa.aff_alg_bits > 614U ||
        sa.aff_hits < 30000U) {
        fails++;
    }
    return fails;
}

static uint32_t test_t11_t16_theory_and_certs(void) {
    uint32_t fails = UINT32_C(0);
    /* T11: CTW stationary & switching dominance + KT conservation */
    info_ctw_atlas_t ctw;
    info_classify_ctw(&ctw);
    if (ctw.kt_conservation_ok != 1U || ctw.switching_dominates_ok != 1U ||
        ctw.ctw_stat_bits_q12 >= ctw.kt_stat_bits_q12 ||
        ctw.sw_ctw_sw_bits_q12 >= ctw.ctw_sw_bits_q12) {
        fails++;
    }
    /* T12: Delsarte Krawtchouk dual LP verification & SEARU code bounds */
    info_delsarte_atlas_t da;
    info_classify_delsarte(&da);
    if (da.all_dual_ok != 1U || da.num_rows < 8U) {
        fails++;
    }
    if (info_krawtchouk_int(7U, 0U, 3U) != 1 || info_krawtchouk_int(7U, 1U, 3U) != 1 ||
        info_krawtchouk_int(7U, 2U, 3U) != -3) {
        fails++;
    }
    /* T13: Balke-Pearl + Causal MDL + obs equiv */
    info_causal_atlas_t ca;
    info_classify_causal(&g_ws, g_buf_a, g_buf_b, &ca);
    if (ca.bp_sound != 1U || ca.obs_equiv_verified != 1U || ca.causal_mdl_correct < 4U) {
        fails++;
    }
    /* T14: Online regime-change surprise spike detection */
    size_t sw_len = 1024U;
    for (size_t i = 0U; i < sw_len; i++) {
        g_buf_a[i] = (i < 512U) ? UINT8_C(0x41) : (uint8_t)(((i * 97U) ^ (i >> 2U)) & 0xFFU);
    }
    info_stream_eval_t ev_sw;
    info_eval_stream_bits(&g_ws, NULL, 0U, g_buf_a, sw_len, INFO_CODEC_FLAG_ALG, &ev_sw);
    if (ev_sw.spike_offset < 512U || ev_sw.spike_offset > 528U || ev_sw.max_surprise_q12 < 8192U) {
        fails++;
    }
    /* T15: All 5 hunt witnesses + linear FIR1 cert checks */
    info_hunt_alg_t ha;
    info_hunt_alg_blindspot(UINT64_C(0x1337), &g_ws, g_buf_a, g_buf_b, g_buf_c, sizeof(g_buf_b),
                            &ha);
    if (ha.roundtrip_ok != 1U || ha.full_alg_bytes >= ha.pure_ctx_bytes ||
        !info_cert_emit_alg_fir(&ha, NULL, &g_cert_ws) || !g_cert_ws.ir_eval_ok) {
        fails++;
    }
    info_hunt_ctw_t hc;
    info_hunt_ctw_switch(UINT64_C(0x1337), &hc);
    if (hc.sw_dominates != 1U || !info_cert_emit_ctw_fir(&hc, NULL, &g_cert_ws) ||
        !g_cert_ws.ir_eval_ok) {
        fails++;
    }
    info_hunt_delsarte_t hd;
    info_hunt_delsarte_gap(UINT64_C(0x73), &hd);
    if (hd.dual_ok != 1U || hd.searu_size < 16U ||
        !info_cert_emit_delsarte_fir(&hd, NULL, &g_cert_ws) || !g_cert_ws.ir_eval_ok) {
        fails++;
    }
    info_hunt_bp_t hb;
    info_hunt_balke_pearl(UINT64_C(0x42), &hb);
    if (hb.natural_bound_ok != 1U || !info_cert_emit_bp_fir(&hb, NULL, &g_cert_ws) ||
        !g_cert_ws.ir_eval_ok) {
        fails++;
    }
    info_hunt_causal_mdl_t hm;
    info_hunt_causal_mdl(UINT64_C(0x55), &g_ws, g_buf_a, g_buf_b, &hm);
    if (hm.dir_recovered != 1U || !info_cert_emit_causal_mdl_fir(&hm, NULL, &g_cert_ws) ||
        !g_cert_ws.ir_eval_ok) {
        fails++;
    }
    /* T16: FLOW POD ABI layout & hash check (32-byte InfoEvalResult, zero .olean dependency) */
    if (sizeof(info_eval_result_t) != INFO_EVAL_RESULT_SIZE || INFO_EVAL_RESULT_SIZE != 32U ||
        INFO_WASM_ABI_HASH == UINT64_C(0)) {
        fails++;
    }
    return fails;
}

static bool info_buf_contains(const uint8_t *hay, size_t hlen, const char *needle) {
    size_t nlen = strlen(needle);
    if (nlen == 0U || hlen < nlen) {
        return false;
    }
    for (size_t i = 0U; i + nlen <= hlen; i++) {
        if (memcmp(hay + i, needle, nlen) == 0) {
            return true;
        }
    }
    return false;
}

static uint32_t test_t17_alpha_mdl(void) {
    uint32_t fails = UINT32_C(0);
    static const char k_src_a[] =
        "/* ELE subsystem dispatch */\n"
        "uint64_t ele_eval_circuit(const uint32_t *ele_nodes, uint32_t ele_cnt) {\n"
        "    uint64_t ele_acc = 25173U;\n"
        "    for (uint32_t ele_i = 0; ele_i < ele_cnt; ele_i++) {\n"
        "        uint64_t ele_v = flow_ir_eval_u64(ele_nodes, ele_i & 31U);\n"
        "        ele_acc ^= (ele_v << 16U) | (ele_v >> 8U);\n"
        "    }\n"
        "    return ele_acc;\n"
        "}\n";
    static const char k_src_b[] =
        "/* ECON multi-line\n * clearing alternative */\n"
        "uint64_t econ_clear_book(const uint32_t *econ_orders, uint32_t econ_len) {\n"
        "    uint64_t econ_sum = 99991U;\n"
        "    for (uint32_t econ_k = 0; econ_k < econ_len; econ_k++) {\n"
        "        uint64_t econ_val = flow_ir_eval_u64(econ_orders, econ_k & 31U);\n"
        "        econ_sum ^= (econ_val << 16U) | (econ_val >> 8U);\n"
        "    }\n"
        "    return econ_sum;\n"
        "}\n";
    static const char k_unrel[] =
        "while (q_state != 0U) { if ((q_state & 1U) != 0U) { acc_x += 777U; } else { acc_y -= 333U; } q_state >>= 1U; }\n"
        "switch (mode_tag) { case 3: return \"alpha\"; case 5: return \"beta\"; case 7: return \"gamma\"; default: return \"delta\"; }\n";

    size_t half = INFO_CLI_MAX_BYTES >> 2U;
    uint8_t *c_a = g_buf_a;
    uint8_t *c_b = g_buf_b;
    uint8_t *c_idem = g_buf_c;
    uint8_t *c_unrel = g_buf_c + half;

    size_t l_a = info_alpha_canonicalize(&g_alpha_ws, (const uint8_t *)k_src_a, strlen(k_src_a),
                                         INFO_LANG_C, c_a, half);
    size_t l_b = info_alpha_canonicalize(&g_alpha_ws, (const uint8_t *)k_src_b, strlen(k_src_b),
                                         INFO_LANG_C, c_b, half);
    size_t l_idem = info_alpha_canonicalize(&g_alpha_ws, c_a, l_a, INFO_LANG_C, c_idem, half);
    size_t l_unrel = info_alpha_canonicalize(&g_alpha_ws, (const uint8_t *)k_unrel, strlen(k_unrel),
                                             INFO_LANG_C, c_unrel, half);

    if (l_a == 0U || l_a != l_b || !info_mem_eq(c_a, c_b, l_a)) {
        fails++;
    }
    if (l_idem != l_a || !info_mem_eq(c_a, c_idem, l_a)) {
        fails++;
    }
    if (!info_buf_contains(c_a, l_a, "flow_ir_eval_u64") || info_buf_contains(c_a, l_a, "ele_") ||
        info_buf_contains(c_a, l_a, "/*")) {
        fails++;
    }

    const uint8_t *clones[3] = {c_a, c_b, c_idem};
    size_t clone_lens[3] = {l_a, l_b, l_idem};
    info_joint_mdl_t jm_good, jm_bad;
    info_eval_joint_mdl(&g_ws, clones, clone_lens, 3U, c_a, l_a, INFO_CODEC_FLAG_ALG, &jm_good);
    if (jm_good.joint_savings_bits_q12 <= 0 || jm_good.extract_gain_bits_q12 <= 0) {
        fails++;
    }
    info_eval_joint_mdl(&g_ws, clones, clone_lens, 2U, c_unrel, l_unrel, INFO_CODEC_FLAG_ALG,
                        &jm_bad);
    if (jm_bad.extract_gain_bits_q12 >= 0) {
        fails++;
    }

    /* Regression: >256 unique C identifiers emit V100..VFFF (0 VX) cleanly & idempotently,
     * and INFO_LANG_C_STRICT canonicalizes flow_* library prefixes. */
    static char many_buf[16384];
    size_t mpos = 0U;
    for (uint32_t k = 0U; k < 300U && mpos + 32U < sizeof(many_buf); k++) {
        int wr = snprintf(many_buf + mpos, sizeof(many_buf) - mpos, "uint32_t uvar_%u = %uU;\n",
                          (unsigned)k, (unsigned)k);
        if (wr > 0) {
            mpos += (size_t)wr;
        }
    }
    size_t l_many = info_alpha_canonicalize(&g_alpha_ws, (const uint8_t *)many_buf, mpos,
                                            INFO_LANG_C, c_a, half);
    if (g_alpha_ws.unique_ids != 300U || g_alpha_ws.vx_count != 0U ||
        !info_buf_contains(c_a, l_many, "V100") || info_buf_contains(c_a, l_many, "VX")) {
        fails++;
    }
    size_t l_many_idem =
        info_alpha_canonicalize(&g_alpha_ws, c_a, l_many, INFO_LANG_C, c_idem, half);
    if (l_many_idem != l_many || !info_mem_eq(c_a, c_idem, l_many)) {
        fails++;
    }
    size_t l_strict = info_alpha_canonicalize(&g_alpha_ws, (const uint8_t *)k_src_a,
                                              strlen(k_src_a), INFO_LANG_C_STRICT, c_b, half);
    if (l_strict == 0U || info_buf_contains(c_b, l_strict, "flow_ir_eval_u64")) {
        fails++;
    }
    return fails;
}

static uint32_t test_t18_lean_expr_alpha(void) {
    uint32_t fails = UINT32_C(0);
    static const char k_expr_a[] = "THM C_Alpha.thm : AP FA PROP C_Alpha.add BV0\n"
                                   "AP LM BV0 AP C_Alpha.add C_Alpha.zero\n";
    static const char k_expr_b[] = "THM C_Beta.lem : AP FA PROP C_Beta.mul BV0\n"
                                   "AP LM BV0 AP C_Beta.mul C_Gamma.one\n";
    static const char k_expr_unrel[] = "DEF C_Delta.fn : LT LV0 ST bv AP BV2 BV3\n"
                                       "AP AP BV1 AP C_Delta.g BV0\n";

    size_t half = INFO_CLI_MAX_BYTES >> 2U;
    uint8_t *e_a = g_buf_a;
    uint8_t *e_b = g_buf_b;
    uint8_t *e_c = g_buf_c;
    uint8_t *e_u = g_buf_c + half;

    size_t l_a = info_alpha_canonicalize(&g_alpha_ws, (const uint8_t *)k_expr_a, strlen(k_expr_a),
                                         INFO_LANG_LEAN_EXPR, e_a, half);
    size_t l_b = info_alpha_canonicalize(&g_alpha_ws, (const uint8_t *)k_expr_b, strlen(k_expr_b),
                                         INFO_LANG_LEAN_EXPR, e_b, half);
    size_t l_c = info_alpha_canonicalize(&g_alpha_ws, e_a, l_a, INFO_LANG_LEAN_EXPR, e_c, half);
    size_t l_u = info_alpha_canonicalize(&g_alpha_ws, (const uint8_t *)k_expr_unrel,
                                         strlen(k_expr_unrel), INFO_LANG_LEAN_EXPR, e_u, half);

    if (l_a == 0U || l_a != l_b || !info_mem_eq(e_a, e_b, l_a) || l_c != l_a ||
        !info_mem_eq(e_a, e_c, l_a)) {
        fails++;
    }
    if (!info_buf_contains(e_a, l_a, "AP") || !info_buf_contains(e_a, l_a, "BV0") ||
        info_buf_contains(e_a, l_a, "C_Alpha")) {
        fails++;
    }

    const uint8_t *clones[3] = {e_a, e_b, e_c};
    size_t clone_lens[3] = {l_a, l_b, l_c};
    info_joint_mdl_t jm_good, jm_bad;
    info_eval_joint_mdl(&g_ws, clones, clone_lens, 3U, e_a, l_a, INFO_CODEC_FLAG_ALG, &jm_good);
    info_eval_joint_mdl(&g_ws, clones, clone_lens, 2U, e_u, l_u, INFO_CODEC_FLAG_ALG, &jm_bad);
    if (jm_good.extract_gain_bits_q12 <= 0 || jm_bad.extract_gain_bits_q12 >= 0) {
        fails++;
    }
    return fails;
}

static uint32_t test_t19_inf2_streaming(void) {
    uint32_t fails = UINT32_C(0);
    /* First verify 8-byte match beats 4-byte decoy collisions + ICM state transition + mixer_b */
    static const char k_setup[] = "SIG8AAAA_TAIL SIG8QQ IG8AQQ G8AAQQ 8AAAQQ AAAAQQ ";
    static const char k_probe[] = "SIG8AAAA_";
    size_t slen = strlen(k_setup);
    size_t qlen = strlen(k_probe);

    info_hutter_stream_begin(&g_hutter_ws, &g_hutter_st, INFO_CODEC_FLAG_ALG);
    size_t p1_cl = info_hutter_encode_block(&g_hutter_ws, &g_hutter_st, (const uint8_t *)k_setup,
                                            slen, g_buf_b, sizeof(g_buf_b));
    size_t p2_cl = info_hutter_encode_block(&g_hutter_ws, &g_hutter_st, (const uint8_t *)k_probe,
                                            qlen, g_buf_b + p1_cl, sizeof(g_buf_b) - p1_cl);
    if (p1_cl == 0U || p2_cl == 0U || g_hutter_st.match_len < 8U) {
        fails++;
    }

    static const char k_phrase[] =
        "Hutter Prize continuous INF2 streaming context-mixing: dual mixers, 2-stage APM, "
        "ICM finite-state probability table, 8-byte long-range match & online law induction.\n";
    static const size_t blk_lens[4] = {2048U, 1777U, 3001U, 1366U};
    const size_t total_len = 8192U;
    size_t pos = 0U;
    size_t plen = strlen(k_phrase);
    while (pos < 6144U) {
        size_t chunk = (6144U - pos < plen) ? (6144U - pos) : plen;
        memcpy(g_buf_a + pos, k_phrase, chunk);
        pos += chunk;
    }
    info_gen_lfsr23_stream(UINT32_C(0x5ACE1), g_buf_a + 6144U, 2048U);

    info_hutter_stream_begin(&g_hutter_ws, &g_hutter_st, INFO_CODEC_FLAG_ALG);
    size_t cmp_lens[4] = {0U, 0U, 0U, 0U};
    size_t raw_off = 0U;
    size_t cmp_off = 0U;
    for (uint32_t b = 0U; b < 4U; b++) {
        size_t cl =
            info_hutter_encode_block(&g_hutter_ws, &g_hutter_st, g_buf_a + raw_off, blk_lens[b],
                                     g_buf_b + cmp_off, sizeof(g_buf_b) - cmp_off);
        if (cl == 0U) {
            fails++;
            return fails;
        }
        cmp_lens[b] = cl;
        raw_off += blk_lens[b];
        cmp_off += cl;
    }
    uint64_t fnv_enc = info_hutter_stream_fnv64(&g_hutter_st);
    uint32_t icm_nz = 0U;
    for (uint32_t i = 0U; i < INFO_HWS_ICM_SIZE; i++) {
        if (g_hutter_ws.icm_ctx[i] != 0U) {
            icm_nz = 1U;
            break;
        }
    }
    /* Verify mix_b nonzero training & tight cmp budget */
    int32_t mb_diff = 0;
    for (uint32_t c = 0U; c < INFO_HWS_MIX_CTX; c++) {
        if (g_hutter_ws.mix_b[c][0] != 192 || g_hutter_ws.mix_b[c][1] != 384) {
            mb_diff = 1;
            break;
        }
    }
    if (g_hutter_st.total_bytes != (uint64_t)total_len || g_hutter_st.match_hits == 0U ||
        g_hutter_st.alg_hits == 0U || icm_nz == 0U || mb_diff == 0 || cmp_off >= 420U) {
        fails++;
    }

    info_hutter_stream_begin(&g_hutter_ws, &g_hutter_st, INFO_CODEC_FLAG_ALG);
    raw_off = 0U;
    cmp_off = 0U;
    for (uint32_t b = 0U; b < 4U; b++) {
        size_t dl = info_hutter_decode_block(&g_hutter_ws, &g_hutter_st, g_buf_b + cmp_off,
                                             cmp_lens[b], g_buf_c + raw_off, blk_lens[b]);
        if (dl != blk_lens[b]) {
            fails++;
        }
        raw_off += blk_lens[b];
        cmp_off += cmp_lens[b];
    }
    if (info_hutter_stream_fnv64(&g_hutter_st) != fnv_enc ||
        !info_mem_eq(g_buf_a, g_buf_c, total_len)) {
        fails++;
    }

    uint8_t hdr[INFO_INF2_HEADER_BYTES];
    uint32_t p_flags = 0U;
    uint64_t p_orig = 0U;
    info_inf2_write_header(hdr, INFO_CODEC_FLAG_ALG, (uint64_t)total_len);
    if (!info_inf2_parse_header(hdr, &p_flags, &p_orig) || p_flags != INFO_CODEC_FLAG_ALG ||
        p_orig != (uint64_t)total_len) {
        fails++;
    }
    return fails;
}

static int64_t cli_u64_to_i64(uint64_t u) {
    if (u <= (uint64_t)INT64_MAX) {
        return (int64_t)u;
    }
    return (int64_t)(u - UINT64_C(0x8000000000000000)) + INT64_MIN;
}

static uint32_t test_t20_numeric_mdl(void) {
    uint32_t fails = UINT32_C(0);
    /* Empty n=0 roundtrip */
    size_t enc0 = info_numeric_delta_encode(g_i64_buf, 0U, g_buf_b, sizeof(g_buf_b));
    size_t dec0 = info_numeric_delta_decode(g_buf_b, enc0, g_i64_buf, 16U);
    if (enc0 != INFO_NUM_DELTA_HDR || dec0 != 0U) {
        fails++;
    }

    /* Single-element extreme roundtrips */
    static const int64_t k_single[4] = {INT64_MIN, INT64_MAX, 0, -1};
    for (size_t i = 0U; i < 4U; i++) {
        int64_t v = k_single[i];
        int64_t out_v = 0;
        size_t cl = info_numeric_delta_encode(&v, 1U, g_buf_b, sizeof(g_buf_b));
        size_t dl = info_numeric_delta_decode(g_buf_b, cl, &out_v, 1U);
        if (cl != (size_t)INFO_NUM_DELTA_HDR + 8U || dl != 1U || out_v != v) {
            fails++;
        }
    }

    /* Edge extremes array roundtrip */
    static const int64_t k_edge[12] = {INT64_MIN, INT64_MAX,     INT64_MIN,     0, -1,        1,
                                       INT64_MAX, INT64_MIN + 1, INT64_MAX - 1, 0, INT64_MIN, 42};
    size_t n_edge = sizeof(k_edge) / sizeof(k_edge[0]);
    size_t cl_edge = info_numeric_delta_encode(k_edge, n_edge, g_buf_b, sizeof(g_buf_b));
    size_t dl_edge = info_numeric_delta_decode(g_buf_b, cl_edge, g_i64_buf, 64U);
    if (cl_edge != (size_t)INFO_NUM_DELTA_HDR + n_edge * 8U || dl_edge != n_edge) {
        fails++;
    } else {
        for (size_t i = 0U; i < n_edge; i++) {
            if (g_i64_buf[i] != k_edge[i]) {
                fails++;
            }
        }
    }

    /* Capacity & tamper rejection */
    if (info_numeric_delta_encode(k_edge, n_edge, g_buf_b, cl_edge - 1U) != 0U ||
        info_numeric_delta_decode(g_buf_b, cl_edge - 1U, g_i64_buf, 64U) != SIZE_MAX ||
        info_numeric_delta_decode(g_buf_b, cl_edge, g_i64_buf, n_edge - 1U) != SIZE_MAX) {
        fails++;
    }
    g_buf_b[0] ^= UINT8_C(1);
    if (info_numeric_delta_decode(g_buf_b, cl_edge, g_i64_buf, 64U) != SIZE_MAX) {
        fails++;
    }

    /* Random, linear, and quadratic series (n = 512) */
    const size_t n = 512U;
    int64_t *in_v = g_i64_buf;
    int64_t *dec_v = g_i64_buf + 1024U;
    uint64_t xr = UINT64_C(0x9E3779B97F4A7C15);
    for (size_t i = 0U; i < n; i++) {
        xr ^= (xr << 13U);
        xr ^= (xr >> 7U);
        xr ^= (xr << 17U);
        in_v[i] = cli_u64_to_i64(xr);
    }
    size_t cl_r = info_numeric_delta_encode(in_v, n, g_buf_b, sizeof(g_buf_b));
    size_t dl_r = info_numeric_delta_decode(g_buf_b, cl_r, dec_v, 1024U);
    if (dl_r != n) {
        fails++;
    } else {
        for (size_t i = 0U; i < n; i++) {
            if (dec_v[i] != in_v[i]) {
                fails++;
            }
        }
    }

    for (size_t i = 0U; i < n; i++) {
        in_v[i] = 1000000 + (int64_t)i * 37;
    }
    size_t cl_lin = info_numeric_delta_encode(in_v, n, g_buf_b, sizeof(g_buf_b));
    size_t dl_lin = info_numeric_delta_decode(g_buf_b, cl_lin, dec_v, 1024U);
    if (dl_lin != n) {
        fails++;
    } else {
        for (size_t i = 0U; i < n; i++) {
            if (dec_v[i] != in_v[i]) {
                fails++;
            }
        }
    }

    for (size_t i = 0U; i < n; i++) {
        int64_t ii = (int64_t)i;
        in_v[i] = ii * ii * 3 - ii * 17 + 42;
        info_put_u64_le_pub(g_buf_a + (i << 3U), (uint64_t)in_v[i]);
    }
    size_t cl_q = info_numeric_delta_encode(in_v, n, g_buf_b, sizeof(g_buf_b));
    size_t dl_q = info_numeric_delta_decode(g_buf_b, cl_q, dec_v, 1024U);
    if (dl_q != n) {
        fails++;
    } else {
        for (size_t i = 0U; i < n; i++) {
            if (dec_v[i] != in_v[i]) {
                fails++;
            }
        }
    }

    /* Numeric MDL beats raw-byte MDL on smooth quadratic series (both full and fast modes) */
    info_stream_eval_t ev_raw, ev_num, ev_num_fast;
    info_fast_mdl_t fm_raw;
    info_eval_stream_bits(&g_ws, NULL, 0U, g_buf_a, n << 3U, INFO_CODEC_FLAG_ALG, &ev_raw);
    info_eval_numeric_mdl(&g_ws, in_v, n, UINT32_C(0), g_buf_b, sizeof(g_buf_b), &ev_num);
    info_eval_fast_mdl(&g_ws, g_buf_a, n << 3U, &fm_raw);
    info_eval_numeric_mdl(&g_ws, in_v, n, UINT32_C(1), g_buf_b, sizeof(g_buf_b), &ev_num_fast);
    if (ev_num.orig_bytes != (uint64_t)(n << 3U) || ev_num_fast.orig_bytes != (uint64_t)(n << 3U) ||
        ev_num.total_bits_q12 >= ev_raw.total_bits_q12 ||
        ev_num_fast.total_bits_q12 >= fm_raw.total_bits_q12) {
        fails++;
    }
    return fails;
}

static uint32_t test_t21_fast_mdl(void) {
    uint32_t fails = UINT32_C(0);
    const size_t n = 4096U;
    static const char k_txt[] =
        "theorem info_fast_mdl_monotone (x : Nat) : x <= x + 1 := by omega\n"
        "uint64_t step(uint64_t a, uint64_t b) { return (a ^ b) + 17ULL; }\n";
    size_t tlen = strlen(k_txt);

    for (size_t i = 0U; i < n; i++) {
        g_buf_a[i] = UINT8_C(0);
    }
    for (size_t i = 0U; i < 16384U; i++) {
        g_buf_b[i] = (uint8_t)k_txt[i % tlen];
    }
    uint64_t xr = UINT64_C(0xA5A5F0F012345678);
    for (size_t i = 0U; i < n; i++) {
        xr ^= (xr << 13U);
        xr ^= (xr >> 7U);
        xr ^= (xr << 17U);
        g_buf_c[i] = (uint8_t)(xr & UINT64_C(0xFF));
    }

    info_fast_mdl_t fm_const, fm_text, fm_rand;
    info_eval_fast_mdl(&g_ws, g_buf_a, n, &fm_const);
    info_eval_fast_mdl(&g_ws, g_buf_b, n, &fm_text);
    info_eval_fast_mdl(&g_ws, g_buf_c, n, &fm_rand);

    if (fm_const.orig_bytes != (uint64_t)n || fm_const.payload_fnv != info_fnv1a(g_buf_a, n) ||
        fm_const.total_bits_q12 >= fm_text.total_bits_q12 ||
        fm_text.total_bits_q12 >= fm_rand.total_bits_q12) {
        fails++;
    }

    /* >= 4x speedup check over full 10-expert info_eval_stream_bits */
    volatile uint64_t sink = UINT64_C(0);
    info_stream_eval_t ev_full;
    info_fast_mdl_t fm_fast;
    clock_t t0 = clock();
    for (uint32_t r = 0U; r < 16U; r++) {
        info_eval_stream_bits(&g_ws, NULL, 0U, g_buf_b, 16384U, INFO_CODEC_FLAG_ALG, &ev_full);
        sink += ev_full.total_bits_q12;
    }
    clock_t t1 = clock();
    for (uint32_t r = 0U; r < 16U; r++) {
        info_eval_fast_mdl(&g_ws, g_buf_b, 16384U, &fm_fast);
        sink += fm_fast.total_bits_q12;
    }
    clock_t t2 = clock();
    (void)sink;

    double dt_full = (double)(t1 - t0);
    double dt_fast = (double)(t2 - t1);
    if (dt_fast <= 0.0) {
        dt_fast = 1.0;
    }
    if (dt_full < 4.0 * dt_fast) {
        fails++;
    }
    return fails;
}

typedef struct {
    bool sframe_ok;
    bool sframe_parseval_ok;
    bool sframe_erasure_ok;
    uint32_t walsh_raw_bytes;
    uint32_t walsh_time_bytes;
    uint32_t walsh_basis_bytes;
    uint32_t walsh_encoded_bytes;
    uint32_t gint_raw_bytes;
    uint32_t gint_time_bytes;
    uint32_t gint_basis_bytes;
    uint32_t gint_encoded_bytes;
    uint32_t prng_raw_bytes;
    uint32_t prng_encoded_bytes;
    bool dual_roundtrip_ok;
    uint64_t holo_diag_norm;
    uint32_t holo_zero_leakage_shards;
    uint32_t holo_recover_2of3_shards;
    uint32_t holo_recover_rho_shards;
    bool sroute_exact_ok;
    bool sroute_erasure_ok;
    uint32_t sroute_hops;
    bool comb_rank_ok;
    uint32_t comb_walsh_raw_bytes;
    uint32_t comb_walsh_encoded_bytes;
    uint32_t comb_blocks_comb;
    bool codebook_ok;
    uint32_t codebook_raw_bytes;
    uint32_t codebook_encoded_bytes;
    uint64_t codebook_raw_l2;
    uint64_t codebook_resid_l2;
    bool ok;
} info_superpos_audit_t;

static uint32_t audit_walsh_parity6(uint32_t v) {
    uint32_t x = v & UINT32_C(0x3F);
    x ^= (x >> 4U);
    x ^= (x >> 2U);
    x ^= (x >> 1U);
    return x & UINT32_C(1);
}

static bool run_superposition_audit(info_superpos_audit_t *out) {
    if (out == NULL) {
        return false;
    }
    memset(out, 0, sizeof(*out));

    /* 1. Superposed Interference Frame (64-slot Z[i], Parseval + 1-slot erasure tolerance) */
    static const uint32_t sf_keys[4] = {3U, 17U, 42U, 61U};
    static const flow_gint_t sf_vals[4] = {{7, -2}, {-5, 9}, {11, 4}, {-3, -8}};
    info_sframe_t sf;
    bool sf_ok = info_sframe_init(&sf, 6U);
    for (uint32_t i = 0U; sf_ok && i < 4U; i++) {
        sf_ok = info_sframe_superpose(&sf, sf_keys[i], sf_vals[i]);
    }
    for (uint32_t i = 0U; sf_ok && i < 4U; i++) {
        flow_gint_t got = {0, 0};
        if (!info_sframe_project(&sf, sf_keys[i], &got) || got.re != sf_vals[i].re ||
            got.im != sf_vals[i].im) {
            sf_ok = false;
        }
    }
    flow_gint_t zero_proj = {0, 0};
    if (!sf_ok || !info_sframe_project(&sf, 0U, &zero_proj) || zero_proj.re != 0 ||
        zero_proj.im != 0) {
        sf_ok = false;
    }
    uint64_t time_e = UINT64_C(0);
    uint64_t freq_e = UINT64_C(0);
    bool pv_ok = sf_ok && info_sframe_parseval_verify(&sf, &time_e, &freq_e) && (time_e > 0U) &&
                 (freq_e == UINT64_C(64) * time_e);
    bool er_ok = sf_ok && info_sframe_erase_slot(&sf, 19U);
    for (uint32_t i = 0U; er_ok && i < 4U; i++) {
        flow_gint_t got = {0, 0};
        int64_t rem = 0;
        if (!info_sframe_project_nearest(&sf, sf_keys[i], &got, &rem) || got.re != sf_vals[i].re ||
            got.im != sf_vals[i].im) {
            er_ok = false;
        }
    }
    out->sframe_ok = sf_ok;
    out->sframe_parseval_ok = pv_ok;
    out->sframe_erasure_ok = er_ok;

    /* 2. Dual-Basis Unitary MDL Codec ("ISP1"): Walsh-sparse, Z[i]-V coherent, PRNG red-line */
    const size_t n_samps = 2048U; /* 32 blocks * 64 = 4096 B */
    int16_t *dec_buf = (int16_t *)(void *)g_buf_c;
    info_dualbasis_stats_t st_w, st_g, st_r;
    bool dual_rt = true;

    /* 2a. Walsh-sparse wave: dense in time, 2 spikes in Walsh basis */
    for (uint32_t b = 0U; b < 32U; b++) {
        uint32_t k1 = ((b * 5U) + 3U) & UINT32_C(63);
        uint32_t k2 = ((b * 11U) + 19U) & UINT32_C(63);
        if (k1 == k2) {
            k2 = (k2 + 1U) & UINT32_C(63);
        }
        size_t base = (size_t)b * 64U;
        for (uint32_t j = 0U; j < 64U; j++) {
            int32_t s1 = (audit_walsh_parity6(k1 & j) != 0U) ? -13 : 13;
            int32_t s2 = (audit_walsh_parity6(k2 & j) != 0U) ? -7 : 7;
            g_i16_buf[base + j] = (int16_t)(s1 + s2);
        }
    }
    size_t enc_w = info_dualbasis_encode(g_i16_buf, n_samps, g_buf_b, sizeof(g_buf_b), &st_w);
    size_t dec_w = info_dualbasis_decode(g_buf_b, enc_w, dec_buf, n_samps);
    if (enc_w == 0U || dec_w != n_samps || memcmp(g_i16_buf, dec_buf, n_samps * 2U) != 0 ||
        st_w.encoded_bytes >= st_w.raw_bytes || st_w.walsh_bytes >= st_w.time_bytes) {
        dual_rt = false;
    }

    /* 2b. Z[i]-V coherent pattern: pre-image V^dag(x, 0)/2 so V produces sparse Z[i] mode */
    for (uint32_t b = 0U; b < 32U; b++) {
        size_t base = (size_t)b * 64U;
        for (uint32_t m = 0U; m < 16U; m++) {
            int64_t xr = (int64_t)((b + m) % 7U) - 3;
            int64_t xi = (int64_t)(((b * 3U) + m) % 5U) - 2;
            flow_gint_t gx = {2 * xr, 2 * xi};
            flow_gint_t gy = {0, 0};
            (void)flow_gint_butterfly2_adj(&gx, &gy);
            g_i16_buf[base + (m * 4U) + 0U] = (int16_t)(gx.re >> 2);
            g_i16_buf[base + (m * 4U) + 1U] = (int16_t)(gx.im >> 2);
            g_i16_buf[base + (m * 4U) + 2U] = (int16_t)(gy.re >> 2);
            g_i16_buf[base + (m * 4U) + 3U] = (int16_t)(gy.im >> 2);
        }
    }
    size_t enc_g = info_dualbasis_encode(g_i16_buf, n_samps, g_buf_b, sizeof(g_buf_b), &st_g);
    size_t dec_g = info_dualbasis_decode(g_buf_b, enc_g, dec_buf, n_samps);
    if (enc_g == 0U || dec_g != n_samps || memcmp(g_i16_buf, dec_buf, n_samps * 2U) != 0 ||
        st_g.encoded_bytes >= st_g.raw_bytes || st_g.gint_bytes >= st_g.time_bytes) {
        dual_rt = false;
    }

    /* 2c. PRNG noise: Holevo/Pigeonhole ceiling (cannot beat raw) */
    uint64_t z = UINT64_C(0x9E3779B97F4A7C15);
    for (size_t i = 0U; i < n_samps; i++) {
        z += UINT64_C(0x9E3779B97F4A7C15);
        uint64_t x = z;
        x = (x ^ (x >> 30U)) * UINT64_C(0xBF58476D1CE4E5B9);
        x = (x ^ (x >> 27U)) * UINT64_C(0x94D049BB133111EB);
        x ^= (x >> 31U);
        g_i16_buf[i] = (int16_t)(uint16_t)(x & UINT64_C(0xFFFF));
    }
    size_t enc_r = info_dualbasis_encode(g_i16_buf, n_samps, g_buf_b, sizeof(g_buf_b), &st_r);
    size_t dec_r = info_dualbasis_decode(g_buf_b, enc_r, dec_buf, n_samps);
    if (enc_r == 0U || dec_r != n_samps || memcmp(g_i16_buf, dec_buf, n_samps * 2U) != 0 ||
        st_r.encoded_bytes < st_r.raw_bytes) {
        dual_rt = false;
    }

    out->walsh_raw_bytes = st_w.raw_bytes;
    out->walsh_time_bytes = st_w.time_bytes;
    out->walsh_basis_bytes = st_w.walsh_bytes;
    out->walsh_encoded_bytes = st_w.encoded_bytes;
    out->gint_raw_bytes = st_g.raw_bytes;
    out->gint_time_bytes = st_g.time_bytes;
    out->gint_basis_bytes = st_g.gint_bytes;
    out->gint_encoded_bytes = st_g.encoded_bytes;
    out->prng_raw_bytes = st_r.raw_bytes;
    out->prng_encoded_bytes = st_r.encoded_bytes;
    out->dual_roundtrip_ok = dual_rt;

    /* 3. Holographic AME(4,6) [[3,1,2]]_6 zero 1-shard leakage + 2-of-3 recovery */
    static const flow_eint_t c_log[6] = {{2, -1}, {0, 3}, {-4, 2}, {5, 1}, {-1, -3}, {3, 0}};
    info_holo_ame46_t store;
    bool holo_enc_ok = info_holo_ame46_encode(c_log, &store);
    uint64_t expected_norm = UINT64_C(0);
    for (uint32_t a = 0U; a < 6U; a++) {
        expected_norm += (uint64_t)flow_eint_norm_sq_u128(c_log[a]);
    }
    uint64_t expected_diag = UINT64_C(36) * expected_norm;
    out->holo_diag_norm = expected_diag;

    for (uint32_t sh = 0U; holo_enc_ok && sh < 3U; sh++) {
        uint64_t diag = UINT64_C(0);
        if (info_holo_ame46_check_zero_leakage(&store, sh, &diag) && diag == expected_diag) {
            out->holo_zero_leakage_shards++;
        }
        bool coh_ok = true;
        for (uint32_t env = 0U; env < 6U; env++) {
            flow_eint_t rec[6];
            if (!info_holo_ame46_recover_2of3(&store, sh, env, rec)) {
                coh_ok = false;
                break;
            }
            for (uint32_t a = 0U; a < 6U; a++) {
                if (rec[a].re != c_log[a].re || rec[a].om != c_log[a].om) {
                    coh_ok = false;
                    break;
                }
            }
        }
        if (coh_ok) {
            out->holo_recover_2of3_shards++;
        }
        flow_eint_t rho_log[36];
        if (info_holo_ame46_partial_trace_2of3(&store, sh, g_holo_rho_surv) &&
            info_holo_ame46_recover_from_rho(g_holo_rho_surv, sh, rho_log)) {
            bool rho_ok = true;
            for (uint32_t a1 = 0U; a1 < 6U && rho_ok; a1++) {
                for (uint32_t a2 = 0U; a2 < 6U; a2++) {
                    flow_eint_t exp_entry = {0, 0};
                    (void)flow_eint_mul(c_log[a1], flow_eint_conj(c_log[a2]), &exp_entry);
                    flow_eint_t got_entry = rho_log[(a1 * 6U) + a2];
                    if (got_entry.re != exp_entry.re || got_entry.om != exp_entry.om) {
                        rho_ok = false;
                        break;
                    }
                }
            }
            if (rho_ok) {
                out->holo_recover_rho_shards++;
            }
        }
    }

    /* 4. Routable Superposed Interference Index (multi-hop link chains + slot erasure) */
    info_sframe_t rt;
    bool sr_ok = info_sframe_init(&rt, 6U) && info_sroute_bind(&rt, 5U, 23U, 100) &&
                 info_sroute_bind(&rt, 23U, 41U, 200) && info_sroute_bind(&rt, 41U, 41U, 777) &&
                 info_sroute_bind(&rt, 12U, 58U, 300) && info_sroute_bind(&rt, 58U, 58U, -333);
    info_sroute_res_t r_a = {0U, 0, 0U, false};
    info_sroute_res_t r_b = {0U, 0, 0U, false};
    if (sr_ok) {
        sr_ok = info_sroute_hop(&rt, 5U, 8U, false, &r_a) && r_a.terminated &&
                r_a.terminal_key == 41U && r_a.payload == 777 && r_a.hops == 2U &&
                info_sroute_hop(&rt, 12U, 8U, false, &r_b) && r_b.terminated &&
                r_b.terminal_key == 58U && r_b.payload == -333 && r_b.hops == 1U;
    }
    bool sr_erase_ok = false;
    info_sframe_t rt_e;
    if (sr_ok && info_sframe_init(&rt_e, 6U) && info_sroute_bind(&rt_e, 1U, 3U, 4) &&
        info_sroute_bind(&rt_e, 3U, 5U, 7) && info_sroute_bind(&rt_e, 5U, 5U, 9) &&
        info_sroute_bind(&rt_e, 2U, 6U, -3) && info_sroute_bind(&rt_e, 6U, 6U, -5) &&
        info_sframe_erase_slot(&rt_e, 31U)) {
        info_sroute_res_t r_ae = {0U, 0, 0U, false};
        info_sroute_res_t r_be = {0U, 0, 0U, false};
        sr_erase_ok = info_sroute_hop(&rt_e, 1U, 8U, true, &r_ae) && r_ae.terminated &&
                      r_ae.terminal_key == 5U && r_ae.payload == 9 && r_ae.hops == 2U &&
                      info_sroute_hop(&rt_e, 2U, 8U, true, &r_be) && r_be.terminated &&
                      r_be.terminal_key == 6U && r_be.payload == -5 && r_be.hops == 1U;
    }
    out->sroute_exact_ok = sr_ok;
    out->sroute_erasure_ok = sr_erase_ok;
    out->sroute_hops = r_a.hops;

    /* 5. Combinatorial Rank Bijection & "ISP1" M=8 sparse savings */
    static const uint64_t comb_masks[7] = {
        UINT64_C(0),
        UINT64_C(1),
        (UINT64_C(1) << 63U),
        (UINT64_C(1) << 63U) | UINT64_C(1),
        UINT64_C(0x0102040810204080),
        UINT64_C(0x0000FFFF0000FFFF),
        UINT64_C(0xFFFFFFFFFFFFFFFF),
    };
    bool comb_ok = true;
    for (size_t i = 0U; i < 7U; i++) {
        uint32_t m_got = 0U;
        uint64_t rk = UINT64_C(0);
        uint32_t rb = 0U;
        uint64_t um = UINT64_C(0);
        if (!info_comb64_rank(comb_masks[i], &m_got, &rk, &rb) ||
            !info_comb64_unrank(m_got, rk, &um) || um != comb_masks[i]) {
            comb_ok = false;
            break;
        }
    }
    uint64_t bad_mask = UINT64_C(0);
    if (info_comb64_unrank(1U, UINT64_C(64), &bad_mask) ||
        info_comb64_unrank(2U, UINT64_C(2016), &bad_mask)) {
        comb_ok = false;
    }

    for (uint32_t b = 0U; b < 32U; b++) {
        size_t base = (size_t)b * 64U;
        for (uint32_t j = 0U; j < 64U; j++) {
            int32_t acc = 0;
            for (uint32_t p = 0U; p < 8U; p++) {
                uint32_t k = ((p * 7U) + (b * 3U) + 1U) & UINT32_C(63);
                int32_t amp = (int32_t)(p + 1U) * 5;
                acc += (audit_walsh_parity6(k & j) != 0U) ? -amp : amp;
            }
            g_i16_buf[base + j] = (int16_t)acc;
        }
    }
    info_dualbasis_stats_t st_c;
    size_t enc_c = info_dualbasis_encode(g_i16_buf, n_samps, g_buf_b, sizeof(g_buf_b), &st_c);
    size_t dec_c = info_dualbasis_decode(g_buf_b, enc_c, dec_buf, n_samps);
    if (enc_c == 0U || dec_c != n_samps || memcmp(g_i16_buf, dec_buf, n_samps * 2U) != 0 ||
        st_c.blocks_comb != 32U || st_c.walsh_bytes >= (12U + (32U * (2U + 8U + 16U)))) {
        comb_ok = false;
    }
    out->comb_rank_ok = comb_ok;
    out->comb_walsh_raw_bytes = st_c.raw_bytes;
    out->comb_walsh_encoded_bytes = st_c.encoded_bytes;
    out->comb_blocks_comb = st_c.blocks_comb;

    /* 6. Seeded FWHT-OMP Signed-Superposition Residual Codebook ("ISC1") */
    info_codebook_stats_t st_cb;
    size_t enc_cb = info_codebook_encode(g_i16_buf, n_samps, UINT64_C(0xD00DC0DE), 4U, 3U, g_buf_b,
                                         sizeof(g_buf_b), &st_cb);
    size_t dec_cb = info_codebook_decode(g_buf_b, enc_cb, dec_buf, n_samps);
    int16_t *dec_cb2 = (int16_t *)(void *)g_buf_bg;
    size_t dec_cb2_n = info_codebook_decode(g_buf_b, enc_cb, dec_cb2, n_samps);
    bool cb_ok = (enc_cb > 0U) && (dec_cb == n_samps) && (dec_cb2_n == n_samps) &&
                 (memcmp(dec_buf, dec_cb2, n_samps * 2U) == 0) && st_cb.energy_monotone_ok &&
                 (st_cb.resid_energy_l2 < st_cb.raw_energy_l2) &&
                 (st_cb.encoded_bytes < st_cb.raw_bytes);
    out->codebook_ok = cb_ok;
    out->codebook_raw_bytes = st_cb.raw_bytes;
    out->codebook_encoded_bytes = st_cb.encoded_bytes;
    out->codebook_raw_l2 = st_cb.raw_energy_l2;
    out->codebook_resid_l2 = st_cb.resid_energy_l2;

    out->ok = out->sframe_ok && out->sframe_parseval_ok && out->sframe_erasure_ok &&
              out->dual_roundtrip_ok && (out->holo_zero_leakage_shards == 3U) &&
              (out->holo_recover_2of3_shards == 3U) && (out->holo_recover_rho_shards == 3U) &&
              out->sroute_exact_ok && out->sroute_erasure_ok && out->comb_rank_ok &&
              out->codebook_ok;
    return out->ok;
}

static uint32_t test_t22_superposition_storage(void) {
    info_superpos_audit_t aud;
    if (!run_superposition_audit(&aud)) {
        return UINT32_C(1);
    }
    return (info_superpos_ml_ring0_selftest() == 0) ? UINT32_C(0) : UINT32_C(1);
}

static uint32_t test_t23_distill_mdl_spec(void) {
    uint32_t fails = UINT32_C(0);
    /* Phase 1: 40 samples regime 0 (static), Phase 2: 40 regime 1 (freeFall), Phase 3: 40 regime 2
     */
    for (uint32_t i = UINT32_C(0); i < UINT32_C(120); i++) {
        g_mdl_samples[i].idx = i;
        if (i < UINT32_C(40)) {
            g_mdl_samples[i].regime = UINT32_C(0x0000);
            g_mdl_samples[i].signal_q16 = 0;
            g_mdl_samples[i].aux_q16 = 655;
        } else if (i < UINT32_C(80)) {
            g_mdl_samples[i].regime = UINT32_C(0x0101);
            g_mdl_samples[i].signal_q16 = 163840;
            g_mdl_samples[i].aux_q16 = 2621;
        } else {
            g_mdl_samples[i].regime = UINT32_C(0x0402);
            g_mdl_samples[i].signal_q16 = 6553;
            g_mdl_samples[i].aux_q16 = 26214;
        }
    }
    info_distill_mdl_spec(g_mdl_samples, UINT32_C(120), UINT64_C(12) << 12U, UINT64_C(2048) << 12U,
                          &g_mdl_spec);
    if (g_mdl_spec.raw_samples != UINT32_C(120) || g_mdl_spec.num_events != UINT32_C(3) ||
        g_mdl_spec.regime_switches != UINT32_C(2) || g_mdl_spec.novel_residual != UINT32_C(0) ||
        g_mdl_spec.mdl_gain_bits_q12 <= 0) {
        fails++;
    }

    /* High-surprise chaotic sequence must flag novel_residual when exceeding threshold */
    for (uint32_t i = UINT32_C(0); i < UINT32_C(64); i++) {
        g_mdl_samples[i].idx = i;
        g_mdl_samples[i].regime = UINT32_C(0x0203);
        g_mdl_samples[i].signal_q16 = ((i & 1U) == 0U) ? 2097152 : -2097152;
        g_mdl_samples[i].aux_q16 = ((i & 1U) == 0U) ? 65536 : 0;
    }
    info_distill_mdl_spec(g_mdl_samples, UINT32_C(64), UINT64_C(64) << 12U, UINT64_C(32) << 12U,
                          &g_mdl_spec);
    if (g_mdl_spec.novel_residual != UINT32_C(1)) {
        fails++;
    }
    return fails;
}

static int info_cmd_selftest(void) {
    uint32_t f_prim = test_t1_t4_primitives();
    uint32_t f_codec = test_t5_t7_codec_roundtrip();
    uint32_t f_sep = test_t8_t10_separation();
    uint32_t f_thy = test_t11_t16_theory_and_certs();
    uint32_t f_mdl = test_t17_alpha_mdl() + test_t18_lean_expr_alpha() + test_t19_inf2_streaming() +
                     test_t20_numeric_mdl() + test_t21_fast_mdl() +
                     test_t22_superposition_storage() + test_t23_distill_mdl_spec();
    uint32_t total = f_prim + f_codec + f_sep + f_thy + f_mdl;
    printf("[selftest] T1..T4(prim)=%s T5..T7(codec)=%s T8..T10(alg_sep)=%s "
           "T11..T23(ctw/delsarte/causal/fir/alpha_mdl/lean_expr/inf2/num_mdl/fast_mdl/"
           "superpos/distill)=%s | fails=%u\n",
           f_prim == 0U ? "PASS" : "FAIL", f_codec == 0U ? "PASS" : "FAIL",
           f_sep == 0U ? "PASS" : "FAIL", (f_thy + f_mdl) == 0U ? "PASS" : "FAIL", (unsigned)total);
    return (total == 0U) ? 0 : 1;
}

/* ============================================================================
 * CLI Commands
 * ============================================================================ */

static uint32_t cli_get_u32_le(const uint8_t *p) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8U) | ((uint32_t)p[2] << 16U) |
           ((uint32_t)p[3] << 24U);
}

static int info_cmd_compress(int argc, char **argv) {
    const char *in_p = argv[2];
    const char *out_p = argv[3];
    uint32_t flags = info_has_flag(argc, argv, 4, "--no-alg") ? UINT32_C(0) : INFO_CODEC_FLAG_ALG;
    bool force_stream = info_has_flag(argc, argv, 4, "--stream");

    FILE *fi = fopen(in_p, "rb");
    if (fi == NULL) {
        (void)fprintf(stderr, "ERROR: cannot open %s\n", in_p);
        return 1;
    }
    if (fseek(fi, 0L, SEEK_END) != 0) {
        (void)fclose(fi);
        (void)fprintf(stderr, "ERROR: cannot seek %s\n", in_p);
        return 1;
    }
    long fsz_l = ftell(fi);
    if (fsz_l < 0L || fseek(fi, 0L, SEEK_SET) != 0) {
        (void)fclose(fi);
        (void)fprintf(stderr, "ERROR: cannot determine size of %s\n", in_p);
        return 1;
    }
    uint64_t fsz = (uint64_t)fsz_l;

    if (!force_stream && fsz <= (uint64_t)INFO_CLI_MAX_BYTES) {
        size_t len = (fsz > 0U) ? fread(g_buf_a, 1U, (size_t)fsz, fi) : 0U;
        int extra = fgetc(fi);
        (void)fclose(fi);
        if (len != (size_t)fsz || extra != EOF) {
            (void)fprintf(stderr, "ERROR: cannot read %s cleanly\n", in_p);
            return 1;
        }
        size_t cmp_len = info_compress(&g_ws, g_buf_a, len, g_buf_b, sizeof(g_buf_b), flags);
        if (cmp_len == 0U || !info_write_file(out_p, g_buf_b, cmp_len)) {
            (void)fprintf(stderr, "ERROR: compress/write failed\n");
            return 1;
        }
        printf("[compress] in=%zuB out=%zuB flags=%u\n", len, cmp_len, (unsigned)flags);
        return 0;
    }

    FILE *fo = fopen(out_p, "wb");
    if (fo == NULL) {
        (void)fclose(fi);
        (void)fprintf(stderr, "ERROR: cannot write %s\n", out_p);
        return 1;
    }
    uint8_t hdr[INFO_INF2_HEADER_BYTES];
    info_inf2_write_header(hdr, flags, fsz);
    if (fwrite(hdr, 1U, INFO_INF2_HEADER_BYTES, fo) != (size_t)INFO_INF2_HEADER_BYTES) {
        (void)fclose(fi);
        (void)fclose(fo);
        return 1;
    }

    info_hutter_stream_begin(&g_hutter_ws, &g_hutter_st, flags);
    uint64_t total_in = UINT64_C(0);
    uint64_t total_out = (uint64_t)INFO_INF2_HEADER_BYTES;
    uint32_t blocks = UINT32_C(0);
    while (total_in < fsz) {
        uint64_t rem = fsz - total_in;
        size_t want =
            (rem > (uint64_t)INFO_INF2_BLOCK_MAX) ? (size_t)INFO_INF2_BLOCK_MAX : (size_t)rem;
        size_t got = fread(g_buf_a, 1U, want, fi);
        if (got != want) {
            (void)fclose(fi);
            (void)fclose(fo);
            (void)fprintf(stderr, "ERROR: short read on %s\n", in_p);
            return 1;
        }
        size_t cl = info_hutter_encode_block(&g_hutter_ws, &g_hutter_st, g_buf_a, got, g_buf_b,
                                             sizeof(g_buf_b));
        if (cl == 0U) {
            (void)fclose(fi);
            (void)fclose(fo);
            (void)fprintf(stderr, "ERROR: INF2 encode block overflow\n");
            return 1;
        }
        uint8_t bhdr[INFO_INF2_BLOCK_HDR];
        info_inf2_write_block_hdr(bhdr, (uint32_t)got, (uint32_t)cl);
        if (fwrite(bhdr, 1U, INFO_INF2_BLOCK_HDR, fo) != (size_t)INFO_INF2_BLOCK_HDR ||
            fwrite(g_buf_b, 1U, cl, fo) != cl) {
            (void)fclose(fi);
            (void)fclose(fo);
            return 1;
        }
        total_in += (uint64_t)got;
        total_out += (uint64_t)INFO_INF2_BLOCK_HDR + (uint64_t)cl;
        blocks++;
    }

    uint8_t tr[INFO_INF2_TRAILER_BYTES];
    info_put_u64_le_pub(tr, info_hutter_stream_fnv64(&g_hutter_st));
    if (fwrite(tr, 1U, INFO_INF2_TRAILER_BYTES, fo) != (size_t)INFO_INF2_TRAILER_BYTES) {
        (void)fclose(fi);
        (void)fclose(fo);
        return 1;
    }
    total_out += (uint64_t)INFO_INF2_TRAILER_BYTES;
    (void)fclose(fi);
    if (fclose(fo) != 0) {
        return 1;
    }
    printf("[compress-inf2] in=%lluB out=%lluB blocks=%u flags=%u\n", (unsigned long long)total_in,
           (unsigned long long)total_out, (unsigned)blocks, (unsigned)flags);
    return 0;
}

static int info_cmd_decompress(const char *in_p, const char *out_p) {
    FILE *fi = fopen(in_p, "rb");
    if (fi == NULL) {
        (void)fprintf(stderr, "ERROR: cannot open %s\n", in_p);
        return 1;
    }
    uint8_t magic_hdr[4];
    if (fread(magic_hdr, 1U, 4U, fi) != 4U) {
        (void)fclose(fi);
        (void)fprintf(stderr, "ERROR: empty or invalid compressed file %s\n", in_p);
        return 1;
    }
    uint32_t magic = cli_get_u32_le(magic_hdr);
    if (magic == INFO_INF1_MAGIC) {
        g_buf_a[0] = magic_hdr[0];
        g_buf_a[1] = magic_hdr[1];
        g_buf_a[2] = magic_hdr[2];
        g_buf_a[3] = magic_hdr[3];
        size_t rest = fread(g_buf_a + 4U, 1U, sizeof(g_buf_a) - 4U, fi);
        int extra = fgetc(fi);
        (void)fclose(fi);
        size_t len = 4U + rest;
        if (extra != EOF || len < INFO_INF1_HEADER_BYTES) {
            (void)fprintf(stderr, "ERROR: cannot read %s\n", in_p);
            return 1;
        }
        size_t dec_len = info_decompress(&g_ws, g_buf_a, len, g_buf_b, INFO_CLI_MAX_BYTES);
        if (dec_len == SIZE_MAX || !info_write_file(out_p, g_buf_b, dec_len)) {
            (void)fprintf(stderr, "ERROR: decompress failed\n");
            return 1;
        }
        printf("[decompress] in=%zuB out=%zuB\n", len, dec_len);
        return 0;
    }
    if (magic != INFO_INF2_MAGIC) {
        (void)fclose(fi);
        (void)fprintf(stderr, "ERROR: unknown magic in %s\n", in_p);
        return 1;
    }

    uint8_t hdr[INFO_INF2_HEADER_BYTES];
    hdr[0] = magic_hdr[0];
    hdr[1] = magic_hdr[1];
    hdr[2] = magic_hdr[2];
    hdr[3] = magic_hdr[3];
    if (fread(hdr + 4U, 1U, INFO_INF2_HEADER_BYTES - 4U, fi) !=
        (size_t)(INFO_INF2_HEADER_BYTES - 4U)) {
        (void)fclose(fi);
        (void)fprintf(stderr, "ERROR: truncated INF2 header\n");
        return 1;
    }
    uint32_t flags = UINT32_C(0);
    uint64_t orig_bytes = UINT64_C(0);
    if (!info_inf2_parse_header(hdr, &flags, &orig_bytes)) {
        (void)fclose(fi);
        return 1;
    }
    FILE *fo = fopen(out_p, "wb");
    if (fo == NULL) {
        (void)fclose(fi);
        (void)fprintf(stderr, "ERROR: cannot write %s\n", out_p);
        return 1;
    }
    info_hutter_stream_begin(&g_hutter_ws, &g_hutter_st, flags);
    uint64_t decoded = UINT64_C(0);
    uint64_t total_in = (uint64_t)INFO_INF2_HEADER_BYTES;
    while (decoded < orig_bytes) {
        uint8_t bhdr[INFO_INF2_BLOCK_HDR];
        if (fread(bhdr, 1U, INFO_INF2_BLOCK_HDR, fi) != (size_t)INFO_INF2_BLOCK_HDR) {
            (void)fclose(fi);
            (void)fclose(fo);
            return 1;
        }
        uint32_t raw_len = UINT32_C(0);
        uint32_t cmp_len = UINT32_C(0);
        info_inf2_parse_block_hdr(bhdr, &raw_len, &cmp_len);
        if (raw_len == 0U || raw_len > INFO_INF2_BLOCK_MAX ||
            (uint64_t)raw_len > (orig_bytes - decoded) || cmp_len == 0U ||
            (size_t)cmp_len > sizeof(g_buf_a)) {
            (void)fclose(fi);
            (void)fclose(fo);
            return 1;
        }
        if (fread(g_buf_a, 1U, (size_t)cmp_len, fi) != (size_t)cmp_len) {
            (void)fclose(fi);
            (void)fclose(fo);
            return 1;
        }
        if (info_hutter_decode_block(&g_hutter_ws, &g_hutter_st, g_buf_a, (size_t)cmp_len, g_buf_b,
                                     (size_t)raw_len) != (size_t)raw_len ||
            fwrite(g_buf_b, 1U, (size_t)raw_len, fo) != (size_t)raw_len) {
            (void)fclose(fi);
            (void)fclose(fo);
            return 1;
        }
        decoded += (uint64_t)raw_len;
        total_in += (uint64_t)INFO_INF2_BLOCK_HDR + (uint64_t)cmp_len;
    }
    uint8_t tr[INFO_INF2_TRAILER_BYTES];
    if (fread(tr, 1U, INFO_INF2_TRAILER_BYTES, fi) != (size_t)INFO_INF2_TRAILER_BYTES ||
        info_get_u64_le_pub(tr) != info_hutter_stream_fnv64(&g_hutter_st) || fgetc(fi) != EOF) {
        (void)fclose(fi);
        (void)fclose(fo);
        (void)fprintf(stderr, "ERROR: INF2 checksum or trailer mismatch\n");
        return 1;
    }
    total_in += (uint64_t)INFO_INF2_TRAILER_BYTES;
    (void)fclose(fi);
    if (fclose(fo) != 0) {
        return 1;
    }
    printf("[decompress-inf2] in=%lluB out=%lluB\n", (unsigned long long)total_in,
           (unsigned long long)decoded);
    return 0;
}

static int info_cmd_eval_bpb(int argc, char **argv) {
    const char *in_p = argv[2];
    uint32_t flags = info_has_flag(argc, argv, 3, "--no-alg") ? UINT32_C(0) : INFO_CODEC_FLAG_ALG;
    bool fast_mode = info_has_flag(argc, argv, 3, "--fast");
    const char *out_json = info_parse_opt(argc, argv, 3, "--out-json");
    size_t len = 0U;
    if (!info_read_file(in_p, g_buf_a, INFO_CLI_MAX_BYTES, &len)) {
        (void)fprintf(stderr, "ERROR: cannot read %s\n", in_p);
        return 1;
    }
    info_stream_eval_t ev;
    if (fast_mode) {
        info_fast_mdl_t fm;
        info_eval_fast_mdl(&g_ws, g_buf_a, len, &fm);
        info_zero_bytes(&ev, sizeof(ev));
        ev.orig_bytes = fm.orig_bytes;
        ev.total_bits_q12 = fm.total_bits_q12;
        ev.payload_fnv = fm.payload_fnv;
    } else {
        info_eval_stream_bits(&g_ws, NULL, 0U, g_buf_a, len, flags, &ev);
    }
    if (out_json != NULL) {
        FILE *fp = fopen(out_json, "wb");
        if (fp == NULL) {
            return 1;
        }
        fprintf(fp,
                "{\n"
                "  \"orig_bytes\": %llu,\n"
                "  \"total_bits_q12\": %llu,\n"
                "  \"fast_mode\": %u,\n"
                "  \"alg_hits\": %llu,\n"
                "  \"match_hits\": %llu,\n"
                "  \"max_surprise_q12\": %llu,\n"
                "  \"spike_offset\": %llu,\n"
                "  \"f0_bits_q12\": %llu,\n"
                "  \"f1_bits_q12\": %llu,\n"
                "  \"fnv1a\": \"0x%016llx\"\n"
                "}\n",
                (unsigned long long)ev.orig_bytes, (unsigned long long)ev.total_bits_q12,
                fast_mode ? 1U : 0U, (unsigned long long)ev.alg_hits,
                (unsigned long long)ev.match_hits, (unsigned long long)ev.max_surprise_q12,
                (unsigned long long)ev.spike_offset, (unsigned long long)ev.f0_bits_q12,
                (unsigned long long)ev.f1_bits_q12, (unsigned long long)ev.payload_fnv);
        if (fclose(fp) != 0) {
            return 1;
        }
    }
    double bpb =
        (ev.orig_bytes > 0U) ? ((double)ev.total_bits_q12 / ((double)ev.orig_bytes * 4096.0)) : 0.0;
    printf("[eval-bpb] bytes=%llu bits_q12=%llu bpb=%.4f fast=%u alg_hits=%llu spike_off=%llu\n",
           (unsigned long long)ev.orig_bytes, (unsigned long long)ev.total_bits_q12, bpb,
           fast_mode ? 1U : 0U, (unsigned long long)ev.alg_hits,
           (unsigned long long)ev.spike_offset);
    return 0;
}

static int info_cmd_eval_numeric(int argc, char **argv) {
    const char *in_p = argv[2];
    bool fast_mode = info_has_flag(argc, argv, 3, "--fast");
    const char *out_json = info_parse_opt(argc, argv, 3, "--out-json");
    size_t len = 0U;
    if (!info_read_file(in_p, g_buf_a, INFO_CLI_MAX_BYTES, &len)) {
        (void)fprintf(stderr, "ERROR: cannot read %s\n", in_p);
        return 1;
    }
    if ((len & UINT32_C(7)) != 0U) {
        (void)fprintf(stderr, "ERROR: %s size (%zu) is not a multiple of 8 bytes (int64_t)\n", in_p,
                      len);
        return 1;
    }
    size_t n = len >> 3U;
    for (size_t i = 0U; i < n; i++) {
        uint64_t u = info_get_u64_le_pub(g_buf_a + (i << 3U));
        g_i64_buf[i] = cli_u64_to_i64(u);
    }
    info_stream_eval_t ev;
    info_eval_numeric_mdl(&g_ws, g_i64_buf, n, fast_mode ? UINT32_C(1) : UINT32_C(0), g_buf_b,
                          sizeof(g_buf_b), &ev);
    uint64_t enc_bytes = (n > 0U) ? ((uint64_t)INFO_NUM_DELTA_HDR + ((uint64_t)n << 3U)) : 0ULL;
    double bpb =
        (ev.orig_bytes > 0U) ? ((double)ev.total_bits_q12 / ((double)ev.orig_bytes * 4096.0)) : 0.0;
    if (out_json != NULL) {
        FILE *fp = fopen(out_json, "wb");
        if (fp == NULL) {
            return 1;
        }
        fprintf(fp,
                "{\n"
                "  \"num_elements\": %zu,\n"
                "  \"orig_bytes\": %llu,\n"
                "  \"encoded_bytes\": %llu,\n"
                "  \"fast_mode\": %u,\n"
                "  \"total_bits_q12\": %llu,\n"
                "  \"bpb\": %.6f,\n"
                "  \"alg_hits\": %llu,\n"
                "  \"match_hits\": %llu,\n"
                "  \"fnv1a\": \"0x%016llx\"\n"
                "}\n",
                n, (unsigned long long)ev.orig_bytes, (unsigned long long)enc_bytes,
                fast_mode ? 1U : 0U, (unsigned long long)ev.total_bits_q12, bpb,
                (unsigned long long)ev.alg_hits, (unsigned long long)ev.match_hits,
                (unsigned long long)ev.payload_fnv);
        if (fclose(fp) != 0) {
            return 1;
        }
    }
    printf("[eval-numeric] elems=%zu orig_bytes=%llu bits_q12=%llu bpb=%.4f fast=%u\n", n,
           (unsigned long long)ev.orig_bytes, (unsigned long long)ev.total_bits_q12, bpb,
           fast_mode ? 1U : 0U);
    return 0;
}

static int info_cmd_ncd(int argc, char **argv) {
    const char *p_a = argv[2];
    const char *p_b = argv[3];
    const char *out_json = info_parse_opt(argc, argv, 4, "--out-json");
    size_t la = 0U;
    size_t lb = 0U;
    if (!info_read_file(p_a, g_buf_a, INFO_CLI_MAX_BYTES >> 1U, &la) ||
        !info_read_file(p_b, g_buf_b, INFO_CLI_MAX_BYTES >> 1U, &lb)) {
        (void)fprintf(stderr, "ERROR: cannot read %s or %s\n", p_a, p_b);
        return 1;
    }
    info_stream_eval_t ea, eb, eba, eab;
    info_eval_stream_bits(&g_ws, NULL, 0U, g_buf_a, la, INFO_CODEC_FLAG_ALG, &ea);
    info_eval_stream_bits(&g_ws, NULL, 0U, g_buf_b, lb, INFO_CODEC_FLAG_ALG, &eb);
    info_eval_stream_bits(&g_ws, g_buf_a, la, g_buf_b, lb, INFO_CODEC_FLAG_ALG, &eba);
    info_eval_stream_bits(&g_ws, g_buf_b, lb, g_buf_a, la, INFO_CODEC_FLAG_ALG, &eab);

    if (out_json != NULL) {
        FILE *fp = fopen(out_json, "wb");
        if (fp == NULL) {
            return 1;
        }
        fprintf(fp,
                "{\n"
                "  \"len_a\": %zu,\n"
                "  \"len_b\": %zu,\n"
                "  \"la_bits_q12\": %llu,\n"
                "  \"lb_bits_q12\": %llu,\n"
                "  \"lb_given_a_bits_q12\": %llu,\n"
                "  \"la_given_b_bits_q12\": %llu\n"
                "}\n",
                la, lb, (unsigned long long)ea.total_bits_q12,
                (unsigned long long)eb.total_bits_q12, (unsigned long long)eba.total_bits_q12,
                (unsigned long long)eab.total_bits_q12);
        if (fclose(fp) != 0) {
            return 1;
        }
    }
    printf("[ncd] la_q12=%llu lb_q12=%llu lb|a_q12=%llu la|b_q12=%llu\n",
           (unsigned long long)ea.total_bits_q12, (unsigned long long)eb.total_bits_q12,
           (unsigned long long)eba.total_bits_q12, (unsigned long long)eab.total_bits_q12);
    return 0;
}

static int info_cmd_causal_mdl(int argc, char **argv) {
    const char *p_x = argv[2];
    const char *p_y = argv[3];
    const char *out_json = info_parse_opt(argc, argv, 4, "--out-json");
    size_t lx = 0U;
    size_t ly = 0U;
    if (!info_read_file(p_x, g_buf_a, INFO_CLI_MAX_BYTES >> 2U, &lx) ||
        !info_read_file(p_y, g_buf_b, INFO_CLI_MAX_BYTES >> 2U, &ly) || lx != ly || lx == 0U) {
        (void)fprintf(stderr, "ERROR: invalid pair files %s / %s\n", p_x, p_y);
        return 1;
    }
    /* Interleave (x, y) into g_buf_c and evaluate even (X) and odd (Y|X) bit costs */
    for (size_t i = 0U; i < lx; i++) {
        g_buf_c[2U * i] = g_buf_a[i];
        g_buf_c[2U * i + 1U] = g_buf_b[i];
    }
    size_t c_fwd = info_compress(&g_ws, g_buf_c, 2U * lx, g_buf_b + lx, sizeof(g_buf_b) - lx,
                                 INFO_CODEC_FLAG_ALG);
    /* Reverse interleave (y, x) */
    for (size_t i = 0U; i < lx; i++) {
        g_buf_c[2U * i] = g_buf_b[i];
        g_buf_c[2U * i + 1U] = g_buf_a[i];
    }
    size_t c_rev = info_compress(&g_ws, g_buf_c, 2U * lx, g_buf_b + lx, sizeof(g_buf_b) - lx,
                                 INFO_CODEC_FLAG_ALG);
    if (out_json != NULL) {
        FILE *fp = fopen(out_json, "wb");
        if (fp == NULL) {
            return 1;
        }
        fprintf(fp,
                "{\n"
                "  \"pairs\": %zu,\n"
                "  \"fwd_xy_bytes\": %zu,\n"
                "  \"rev_yx_bytes\": %zu,\n"
                "  \"predicted_dir\": \"%s\"\n"
                "}\n",
                lx, c_fwd, c_rev, (c_fwd < c_rev) ? "X->Y" : ((c_rev < c_fwd) ? "Y->X" : "TIE"));
        if (fclose(fp) != 0) {
            return 1;
        }
    }
    printf("[causal-mdl] n=%zu fwd_xy=%zuB rev_yx=%zuB dir=%s\n", lx, c_fwd, c_rev,
           (c_fwd < c_rev) ? "X->Y" : ((c_rev < c_fwd) ? "Y->X" : "TIE"));
    return 0;
}

static int info_cmd_classify_ctw(const char *out_json) {
    info_ctw_atlas_t a;
    info_classify_ctw(&a);
    if (out_json != NULL) {
        FILE *fp = fopen(out_json, "wb");
        if (fp == NULL) {
            return 1;
        }
        fprintf(fp,
                "{\n"
                "  \"stationary_bytes\": %llu,\n"
                "  \"kt_stat_bits_q12\": %llu,\n"
                "  \"ctw_stat_bits_q12\": %llu,\n"
                "  \"sw_ctw_stat_bits_q12\": %llu,\n"
                "  \"switching_bytes\": %llu,\n"
                "  \"kt_sw_bits_q12\": %llu,\n"
                "  \"ctw_sw_bits_q12\": %llu,\n"
                "  \"sw_ctw_sw_bits_q12\": %llu,\n"
                "  \"kt_conservation_ok\": %u,\n"
                "  \"switching_dominates_ok\": %u\n"
                "}\n",
                (unsigned long long)a.stationary_bytes, (unsigned long long)a.kt_stat_bits_q12,
                (unsigned long long)a.ctw_stat_bits_q12, (unsigned long long)a.sw_ctw_stat_bits_q12,
                (unsigned long long)a.switching_bytes, (unsigned long long)a.kt_sw_bits_q12,
                (unsigned long long)a.ctw_sw_bits_q12, (unsigned long long)a.sw_ctw_sw_bits_q12,
                (unsigned)a.kt_conservation_ok, (unsigned)a.switching_dominates_ok);
        if (fclose(fp) != 0) {
            return 1;
        }
    }
    printf("[classify-ctw] stat(kt=%llu ctw=%llu) sw(ctw=%llu sw_ctw=%llu) cons=%u dom=%u\n",
           (unsigned long long)(a.kt_stat_bits_q12 >> 12U),
           (unsigned long long)(a.ctw_stat_bits_q12 >> 12U),
           (unsigned long long)(a.ctw_sw_bits_q12 >> 12U),
           (unsigned long long)(a.sw_ctw_sw_bits_q12 >> 12U), (unsigned)a.kt_conservation_ok,
           (unsigned)a.switching_dominates_ok);
    return 0;
}

static int info_cmd_classify_separation(const char *out_json) {
    info_sep_atlas_t a;
    info_classify_separation(&g_ws, g_buf_a, g_buf_b, g_buf_c, sizeof(g_buf_b), &a);
    if (out_json != NULL) {
        FILE *fp = fopen(out_json, "wb");
        if (fp == NULL) {
            return 1;
        }
        fprintf(fp,
                "{\n"
                "  \"stream_bytes\": %llu,\n"
                "  \"lfsr_ctx_bits\": %llu,\n"
                "  \"lfsr_alg_bits\": %llu,\n"
                "  \"lfsr_hits\": %llu,\n"
                "  \"lfsr_roundtrip_ok\": %u,\n"
                "  \"ca_ctx_bits\": %llu,\n"
                "  \"ca_alg_bits\": %llu,\n"
                "  \"ca_hits\": %llu,\n"
                "  \"ca_roundtrip_ok\": %u,\n"
                "  \"aff_ctx_bits\": %llu,\n"
                "  \"aff_alg_bits\": %llu,\n"
                "  \"aff_hits\": %llu,\n"
                "  \"aff_roundtrip_ok\": %u\n"
                "}\n",
                (unsigned long long)a.stream_bytes, (unsigned long long)a.lfsr_ctx_bits,
                (unsigned long long)a.lfsr_alg_bits, (unsigned long long)a.lfsr_hits,
                (unsigned)a.lfsr_roundtrip_ok, (unsigned long long)a.ca_ctx_bits,
                (unsigned long long)a.ca_alg_bits, (unsigned long long)a.ca_hits,
                (unsigned)a.ca_roundtrip_ok, (unsigned long long)a.aff_ctx_bits,
                (unsigned long long)a.aff_alg_bits, (unsigned long long)a.aff_hits,
                (unsigned)a.aff_roundtrip_ok);
        if (fclose(fp) != 0) {
            return 1;
        }
    }
    printf("[classify-separation] lfsr(%llu->%llu b) ca(%llu->%llu b) aff(%llu->%llu b)\n",
           (unsigned long long)a.lfsr_ctx_bits, (unsigned long long)a.lfsr_alg_bits,
           (unsigned long long)a.ca_ctx_bits, (unsigned long long)a.ca_alg_bits,
           (unsigned long long)a.aff_ctx_bits, (unsigned long long)a.aff_alg_bits);
    return 0;
}

static int info_cmd_classify_delsarte(const char *out_json) {
    info_delsarte_atlas_t a;
    info_classify_delsarte(&a);
    if (out_json != NULL) {
        FILE *fp = fopen(out_json, "wb");
        if (fp == NULL) {
            return 1;
        }
        fprintf(fp, "{\n  \"num_rows\": %u,\n  \"all_dual_ok\": %u,\n  \"rows\": [\n",
                (unsigned)a.num_rows, (unsigned)a.all_dual_ok);
        for (uint32_t i = 0U; i < a.num_rows; i++) {
            const info_delsarte_row_t *r = &a.rows[i];
            fprintf(fp,
                    "    {\"n\": %u, \"d\": %u, \"searu_size\": %llu, \"singleton_ub\": %llu, "
                    "\"hamming_ub\": %llu, \"plotkin_ub\": %llu, \"delsarte_num\": %llu, "
                    "\"delsarte_den\": %llu, \"dual_ok\": %u, \"tight\": %u}%s\n",
                    (unsigned)r->n, (unsigned)r->d, (unsigned long long)r->searu_code_size,
                    (unsigned long long)r->singleton_ub, (unsigned long long)r->hamming_ub,
                    (unsigned long long)r->plotkin_ub, (unsigned long long)r->delsarte_ub_num,
                    (unsigned long long)r->delsarte_ub_den, (unsigned)r->dual_verified,
                    (unsigned)r->tight, (i + 1U < a.num_rows) ? "," : "");
        }
        fprintf(fp, "  ]\n}\n");
        if (fclose(fp) != 0) {
            return 1;
        }
    }
    printf("[classify-delsarte] rows=%u all_dual_ok=%u A(7,3)_searu=%llu\n", (unsigned)a.num_rows,
           (unsigned)a.all_dual_ok, (unsigned long long)a.rows[3].searu_code_size);
    return 0;
}

static int info_cmd_classify_causal(const char *out_json) {
    info_causal_atlas_t a;
    info_classify_causal(&g_ws, g_buf_a, g_buf_b, &a);
    if (out_json != NULL) {
        FILE *fp = fopen(out_json, "wb");
        if (fp == NULL) {
            return 1;
        }
        fprintf(fp,
                "{\n"
                "  \"bp_low_num\": %lld,\n"
                "  \"bp_high_num\": %lld,\n"
                "  \"bp_den\": %llu,\n"
                "  \"bp_true_num\": %lld,\n"
                "  \"bp_sound\": %u,\n"
                "  \"obs_equiv_verified\": %u,\n"
                "  \"causal_mdl_pairs_tested\": %u,\n"
                "  \"causal_mdl_correct\": %u,\n"
                "  \"sym_joint_blind_count\": %u\n"
                "}\n",
                (long long)a.bp_low_num, (long long)a.bp_high_num, (unsigned long long)a.bp_den,
                (long long)a.bp_true_num, (unsigned)a.bp_sound, (unsigned)a.obs_equiv_verified,
                (unsigned)a.causal_mdl_pairs_tested, (unsigned)a.causal_mdl_correct,
                (unsigned)a.sym_joint_blind_count);
        if (fclose(fp) != 0) {
            return 1;
        }
    }
    printf("[classify-causal] bp=[%lld,%lld]/%llu sound=%u causal_mdl=%u/%u\n",
           (long long)a.bp_low_num, (long long)a.bp_high_num, (unsigned long long)a.bp_den,
           (unsigned)a.bp_sound, (unsigned)a.causal_mdl_correct,
           (unsigned)a.causal_mdl_pairs_tested);
    return 0;
}

static int info_cmd_hunt(int argc, char **argv) {
    const char *mode = argv[2];
    const char *seed_s = info_parse_opt(argc, argv, 3, "--seed");
    const char *out_lean = info_parse_opt(argc, argv, 3, "--out-lean");
    const char *out_fir = info_parse_opt(argc, argv, 3, "--out-fir");
    const char *out_json = info_parse_opt(argc, argv, 3, "--out-json");
    uint64_t seed = UINT64_C(0x1337);
    if (seed_s != NULL && !info_parse_u64(seed_s, &seed)) {
        (void)fprintf(stderr, "ERROR: invalid --seed\n");
        return 1;
    }

    if (info_cstr_eq(mode, "alg-blindspot")) {
        info_hunt_alg_t w;
        info_hunt_alg_blindspot(seed, &g_ws, g_buf_a, g_buf_b, g_buf_c, sizeof(g_buf_b), &w);
        if (!info_cert_emit_alg_fir(&w, out_fir, &g_cert_ws)) {
            return 1;
        }
        if (out_lean != NULL && !info_cert_emit_alg_lean(&w, out_lean)) {
            return 1;
        }
        if (out_json != NULL && !info_cert_emit_alg_json(&w, &g_cert_ws, out_json)) {
            return 1;
        }
        printf("[hunt alg-blindspot] ctx=%lluB alg=%lluB hits=%llu merkle=0x%016llx\n",
               (unsigned long long)w.pure_ctx_bytes, (unsigned long long)w.full_alg_bytes,
               (unsigned long long)w.alg_hits, (unsigned long long)w.merkle);
        return 0;
    }
    if (info_cstr_eq(mode, "ctw-switch")) {
        info_hunt_ctw_t w;
        info_hunt_ctw_switch(seed, &w);
        if (!info_cert_emit_ctw_fir(&w, out_fir, &g_cert_ws)) {
            return 1;
        }
        if (out_lean != NULL && !info_cert_emit_ctw_lean(&w, out_lean)) {
            return 1;
        }
        if (out_json != NULL && !info_cert_emit_ctw_json(&w, &g_cert_ws, out_json)) {
            return 1;
        }
        printf("[hunt ctw-switch] ctw=%llu sw=%llu dom=%u merkle=0x%016llx\n",
               (unsigned long long)w.ctw_bits_q12, (unsigned long long)w.sw_bits_q12,
               (unsigned)w.sw_dominates, (unsigned long long)w.merkle);
        return 0;
    }
    if (info_cstr_eq(mode, "delsarte-gap")) {
        info_hunt_delsarte_t w;
        info_hunt_delsarte_gap(seed, &w);
        if (!info_cert_emit_delsarte_fir(&w, out_fir, &g_cert_ws)) {
            return 1;
        }
        if (out_lean != NULL && !info_cert_emit_delsarte_lean(&w, out_lean)) {
            return 1;
        }
        if (out_json != NULL && !info_cert_emit_delsarte_json(&w, &g_cert_ws, out_json)) {
            return 1;
        }
        printf("[hunt delsarte-gap] n=%u d=%u searu=%llu ub=%llu/%llu dual=%u\n", (unsigned)w.n,
               (unsigned)w.d, (unsigned long long)w.searu_size, (unsigned long long)w.delsarte_num,
               (unsigned long long)w.delsarte_den, (unsigned)w.dual_ok);
        return 0;
    }
    if (info_cstr_eq(mode, "balke-pearl")) {
        info_hunt_bp_t w;
        info_hunt_balke_pearl(seed, &w);
        if (!info_cert_emit_bp_fir(&w, out_fir, &g_cert_ws)) {
            return 1;
        }
        if (out_lean != NULL && !info_cert_emit_bp_lean(&w, out_lean)) {
            return 1;
        }
        if (out_json != NULL && !info_cert_emit_bp_json(&w, &g_cert_ws, out_json)) {
            return 1;
        }
        printf("[hunt balke-pearl] interval=[%lld,%lld]/%llu true=%lld ok=%u\n",
               (long long)w.low_num, (long long)w.high_num, (unsigned long long)w.den,
               (long long)w.true_num, (unsigned)w.natural_bound_ok);
        return 0;
    }
    if (info_cstr_eq(mode, "causal-mdl")) {
        info_hunt_causal_mdl_t w;
        info_hunt_causal_mdl(seed, &g_ws, g_buf_a, g_buf_b, &w);
        if (!info_cert_emit_causal_mdl_fir(&w, out_fir, &g_cert_ws)) {
            return 1;
        }
        if (out_lean != NULL && !info_cert_emit_causal_mdl_lean(&w, out_lean)) {
            return 1;
        }
        if (out_json != NULL && !info_cert_emit_causal_mdl_json(&w, &g_cert_ws, out_json)) {
            return 1;
        }
        printf("[hunt causal-mdl] lxy_q12=%llu lyx_q12=%llu ok=%u\n",
               (unsigned long long)w.lxy_total_q12, (unsigned long long)w.lyx_total_q12,
               (unsigned)w.dir_recovered);
        return 0;
    }
    (void)fprintf(stderr, "ERROR: unknown hunt mode '%s'\n", mode);
    return 1;
}

static uint32_t info_parse_lang(const char *s) {
    if (s == NULL || info_cstr_eq(s, "raw")) {
        return INFO_LANG_RAW;
    }
    if (info_cstr_eq(s, "c")) {
        return INFO_LANG_C;
    }
    if (info_cstr_eq(s, "c-strict")) {
        return INFO_LANG_C_STRICT;
    }
    if (info_cstr_eq(s, "lean")) {
        return INFO_LANG_LEAN;
    }
    if (info_cstr_eq(s, "py")) {
        return INFO_LANG_PY;
    }
    if (info_cstr_eq(s, "expr")) {
        return INFO_LANG_LEAN_EXPR;
    }
    return INFO_LANG_RAW;
}

static int info_cmd_alpha_canon(int argc, char **argv) {
    const char *in_p = argv[2];
    const char *out_p = argv[3];
    const char *lang_s = info_parse_opt(argc, argv, 4, "--lang");
    uint32_t lang = info_parse_lang(lang_s);
    size_t len = 0U;
    if (!info_read_file(in_p, g_buf_a, INFO_CLI_MAX_BYTES >> 1U, &len)) {
        (void)fprintf(stderr, "ERROR: cannot read %s\n", in_p);
        return 1;
    }
    size_t clen =
        info_alpha_canonicalize(&g_alpha_ws, g_buf_a, len, lang, g_buf_b, sizeof(g_buf_b));
    if (!info_write_file(out_p, g_buf_b, clen)) {
        (void)fprintf(stderr, "ERROR: cannot write %s\n", out_p);
        return 1;
    }
    printf("[alpha-canon] in=%zuB out=%zuB unique_ids=%u vx=%u\n", len, clen,
           (unsigned)g_alpha_ws.unique_ids, (unsigned)g_alpha_ws.vx_count);
    return 0;
}

static int info_cmd_alpha_ncd(int argc, char **argv) {
    const char *p_a = argv[2];
    const char *p_b = argv[3];
    const char *lang_s = info_parse_opt(argc, argv, 4, "--lang");
    const char *bg_p = info_parse_opt(argc, argv, 4, "--bg");
    const char *out_json = info_parse_opt(argc, argv, 4, "--out-json");
    uint32_t lang = info_parse_lang(lang_s);
    size_t max_in = INFO_CLI_MAX_BYTES >> 2U;
    size_t la = 0U;
    size_t lb = 0U;
    if (!info_read_file(p_a, g_buf_a, max_in, &la) || !info_read_file(p_b, g_buf_b, max_in, &lb)) {
        (void)fprintf(stderr, "ERROR: cannot read %s or %s\n", p_a, p_b);
        return 1;
    }
    info_stream_eval_t r_a, r_b, r_ba, r_ab;
    info_eval_stream_bits(&g_ws, NULL, 0U, g_buf_a, la, INFO_CODEC_FLAG_ALG, &r_a);
    info_eval_stream_bits(&g_ws, NULL, 0U, g_buf_b, lb, INFO_CODEC_FLAG_ALG, &r_b);
    info_eval_stream_bits(&g_ws, g_buf_a, la, g_buf_b, lb, INFO_CODEC_FLAG_ALG, &r_ba);
    info_eval_stream_bits(&g_ws, g_buf_b, lb, g_buf_a, la, INFO_CODEC_FLAG_ALG, &r_ab);

    size_t slot_cap = INFO_CLI_MAX_BYTES >> 1U;
    uint8_t *ca = g_buf_c;
    uint8_t *cb = g_buf_c + slot_cap;
    size_t cla = info_alpha_canonicalize(&g_alpha_ws, g_buf_a, la, lang, ca, slot_cap);
    uint32_t ids_a = g_alpha_ws.unique_ids;
    uint32_t vx_a = g_alpha_ws.vx_count;
    size_t clb = info_alpha_canonicalize(&g_alpha_ws, g_buf_b, lb, lang, cb, slot_cap);
    uint32_t ids_b = g_alpha_ws.unique_ids;
    uint32_t vx_b = g_alpha_ws.vx_count;

    info_stream_eval_t a_a, a_b, a_ba, a_ab;
    info_eval_stream_bits(&g_ws, NULL, 0U, ca, cla, INFO_CODEC_FLAG_ALG, &a_a);
    info_eval_stream_bits(&g_ws, NULL, 0U, cb, clb, INFO_CODEC_FLAG_ALG, &a_b);
    info_eval_stream_bits(&g_ws, ca, cla, cb, clb, INFO_CODEC_FLAG_ALG, &a_ba);
    info_eval_stream_bits(&g_ws, cb, clb, ca, cla, INFO_CODEC_FLAG_ALG, &a_ab);

    bool has_bg = false;
    info_stream_eval_t br_a, br_b, br_ba, br_ab;
    info_stream_eval_t ba_a, ba_b, ba_ba, ba_ab;
    info_zero_bytes(&br_a, sizeof(br_a));
    info_zero_bytes(&br_b, sizeof(br_b));
    info_zero_bytes(&br_ba, sizeof(br_ba));
    info_zero_bytes(&br_ab, sizeof(br_ab));
    info_zero_bytes(&ba_a, sizeof(ba_a));
    info_zero_bytes(&ba_b, sizeof(ba_b));
    info_zero_bytes(&ba_ba, sizeof(ba_ba));
    info_zero_bytes(&ba_ab, sizeof(ba_ab));

    if (bg_p != NULL) {
        size_t bg_len = 0U;
        if (!info_read_file(bg_p, g_buf_bg, INFO_CLI_MAX_BYTES >> 1U, &bg_len)) {
            (void)fprintf(stderr, "ERROR: cannot read --bg %s\n", bg_p);
            return 1;
        }
        size_t cbg_len = info_alpha_canonicalize(&g_alpha_ws, g_buf_bg, bg_len, lang,
                                                 g_buf_bg_canon, INFO_CLI_MAX_BYTES >> 1U);
        if (bg_len + la > INFO_CLI_MAX_BYTES || bg_len + lb > INFO_CLI_MAX_BYTES ||
            cbg_len + cla > INFO_CLI_MAX_BYTES || cbg_len + clb > INFO_CLI_MAX_BYTES) {
            (void)fprintf(stderr, "ERROR: --bg + target exceeds INFO_CLI_MAX_BYTES\n");
            return 1;
        }
        info_eval_stream_bits(&g_ws, g_buf_bg, bg_len, g_buf_a, la, INFO_CODEC_FLAG_ALG, &br_a);
        info_eval_stream_bits(&g_ws, g_buf_bg, bg_len, g_buf_b, lb, INFO_CODEC_FLAG_ALG, &br_b);
        memcpy(g_buf_prefix, g_buf_bg, bg_len);
        memcpy(g_buf_prefix + bg_len, g_buf_a, la);
        info_eval_stream_bits(&g_ws, g_buf_prefix, bg_len + la, g_buf_b, lb, INFO_CODEC_FLAG_ALG,
                              &br_ba);
        memcpy(g_buf_prefix + bg_len, g_buf_b, lb);
        info_eval_stream_bits(&g_ws, g_buf_prefix, bg_len + lb, g_buf_a, la, INFO_CODEC_FLAG_ALG,
                              &br_ab);

        info_eval_stream_bits(&g_ws, g_buf_bg_canon, cbg_len, ca, cla, INFO_CODEC_FLAG_ALG, &ba_a);
        info_eval_stream_bits(&g_ws, g_buf_bg_canon, cbg_len, cb, clb, INFO_CODEC_FLAG_ALG, &ba_b);
        memcpy(g_buf_prefix, g_buf_bg_canon, cbg_len);
        memcpy(g_buf_prefix + cbg_len, ca, cla);
        info_eval_stream_bits(&g_ws, g_buf_prefix, cbg_len + cla, cb, clb, INFO_CODEC_FLAG_ALG,
                              &ba_ba);
        memcpy(g_buf_prefix + cbg_len, cb, clb);
        info_eval_stream_bits(&g_ws, g_buf_prefix, cbg_len + clb, ca, cla, INFO_CODEC_FLAG_ALG,
                              &ba_ab);
        has_bg = true;
    }

    if (out_json != NULL) {
        FILE *fp = fopen(out_json, "wb");
        if (fp == NULL) {
            return 1;
        }
        fprintf(fp,
                "{\n"
                "  \"raw_la_q12\": %llu,\n"
                "  \"raw_lb_q12\": %llu,\n"
                "  \"raw_lba_q12\": %llu,\n"
                "  \"raw_lab_q12\": %llu,\n"
                "  \"alpha_len_a\": %zu,\n"
                "  \"alpha_len_b\": %zu,\n"
                "  \"alpha_ids_a\": %u,\n"
                "  \"alpha_ids_b\": %u,\n"
                "  \"alpha_vx_a\": %u,\n"
                "  \"alpha_vx_b\": %u,\n"
                "  \"alpha_la_q12\": %llu,\n"
                "  \"alpha_lb_q12\": %llu,\n"
                "  \"alpha_lba_q12\": %llu,\n"
                "  \"alpha_lab_q12\": %llu",
                (unsigned long long)r_a.total_bits_q12, (unsigned long long)r_b.total_bits_q12,
                (unsigned long long)r_ba.total_bits_q12, (unsigned long long)r_ab.total_bits_q12,
                cla, clb, (unsigned)ids_a, (unsigned)ids_b, (unsigned)vx_a, (unsigned)vx_b,
                (unsigned long long)a_a.total_bits_q12, (unsigned long long)a_b.total_bits_q12,
                (unsigned long long)a_ba.total_bits_q12, (unsigned long long)a_ab.total_bits_q12);
        if (has_bg) {
            fprintf(
                fp,
                ",\n"
                "  \"bg_raw_la_q12\": %llu,\n"
                "  \"bg_raw_lb_q12\": %llu,\n"
                "  \"bg_raw_lba_q12\": %llu,\n"
                "  \"bg_raw_lab_q12\": %llu,\n"
                "  \"bg_alpha_la_q12\": %llu,\n"
                "  \"bg_alpha_lb_q12\": %llu,\n"
                "  \"bg_alpha_lba_q12\": %llu,\n"
                "  \"bg_alpha_lab_q12\": %llu",
                (unsigned long long)br_a.total_bits_q12, (unsigned long long)br_b.total_bits_q12,
                (unsigned long long)br_ba.total_bits_q12, (unsigned long long)br_ab.total_bits_q12,
                (unsigned long long)ba_a.total_bits_q12, (unsigned long long)ba_b.total_bits_q12,
                (unsigned long long)ba_ba.total_bits_q12, (unsigned long long)ba_ab.total_bits_q12);
        }
        fprintf(fp, "\n}\n");
        if (fclose(fp) != 0) {
            return 1;
        }
    }
    printf("[alpha-ncd] raw_ba_q12=%llu alpha_ba_q12=%llu alpha_ab_q12=%llu\n",
           (unsigned long long)r_ba.total_bits_q12, (unsigned long long)a_ba.total_bits_q12,
           (unsigned long long)a_ab.total_bits_q12);
    return 0;
}

static int info_cmd_eval_mdl_group(int argc, char **argv) {
    bool use_alpha = info_has_flag(argc, argv, 2, "--alpha");
    uint32_t lang = info_parse_lang(info_parse_opt(argc, argv, 2, "--lang"));
    const char *shared_p = info_parse_opt(argc, argv, 2, "--shared");
    const char *out_json = info_parse_opt(argc, argv, 2, "--out-json");

    const uint8_t *ptrs[16];
    size_t lens[16];
    uint32_t count = UINT32_C(0);
    size_t pack_off = 0U;

    for (int i = 2; i < argc; i++) {
        if (info_cstr_eq(argv[i], "--alpha")) {
            continue;
        }
        if (info_cstr_eq(argv[i], "--lang") || info_cstr_eq(argv[i], "--shared") ||
            info_cstr_eq(argv[i], "--out-json")) {
            i++;
            continue;
        }
        if (count >= 16U) {
            (void)fprintf(stderr, "ERROR: too many group files (max 16)\n");
            return 1;
        }
        size_t flen = 0U;
        if (!info_read_file(argv[i], g_buf_a, INFO_CLI_MAX_BYTES >> 2U, &flen)) {
            (void)fprintf(stderr, "ERROR: cannot read %s\n", argv[i]);
            return 1;
        }
        if (pack_off >= INFO_CLI_MAX_BYTES) {
            (void)fprintf(stderr, "ERROR: group buffer full\n");
            return 1;
        }
        size_t rem = INFO_CLI_MAX_BYTES - pack_off;
        size_t stored = 0U;
        if (use_alpha) {
            stored =
                info_alpha_canonicalize(&g_alpha_ws, g_buf_a, flen, lang, g_buf_b + pack_off, rem);
        } else {
            if (flen > rem) {
                (void)fprintf(stderr, "ERROR: group buffer overflow\n");
                return 1;
            }
            memcpy(g_buf_b + pack_off, g_buf_a, flen);
            stored = flen;
        }
        ptrs[count] = g_buf_b + pack_off;
        lens[count] = stored;
        pack_off += stored;
        count++;
    }
    if (count == 0U) {
        (void)fprintf(stderr, "ERROR: eval-mdl-group requires >= 1 input file\n");
        return 1;
    }

    const uint8_t *shared_ptr = NULL;
    size_t shared_len = 0U;
    if (shared_p != NULL) {
        size_t slen = 0U;
        if (!info_read_file(shared_p, g_buf_a, INFO_CLI_MAX_BYTES >> 1U, &slen)) {
            (void)fprintf(stderr, "ERROR: cannot read --shared %s\n", shared_p);
            return 1;
        }
        if (use_alpha) {
            shared_len = info_alpha_canonicalize(&g_alpha_ws, g_buf_a, slen, lang, g_buf_c,
                                                 INFO_CLI_MAX_BYTES);
        } else {
            memcpy(g_buf_c, g_buf_a, slen);
            shared_len = slen;
        }
        shared_ptr = g_buf_c;
    }

    info_joint_mdl_t jm;
    info_eval_joint_mdl(&g_ws, ptrs, lens, count, shared_ptr, shared_len, INFO_CODEC_FLAG_ALG, &jm);

    if (out_json != NULL) {
        FILE *fp = fopen(out_json, "wb");
        if (fp == NULL) {
            return 1;
        }
        fprintf(fp,
                "{\n"
                "  \"count\": %u,\n"
                "  \"sum_indep_bits_q12\": %llu,\n"
                "  \"seq_joint_bits_q12\": %llu,\n"
                "  \"shared_bits_q12\": %llu,\n"
                "  \"sum_cond_shared_bits_q12\": %llu,\n"
                "  \"joint_savings_bits_q12\": %lld,\n"
                "  \"extract_gain_bits_q12\": %lld\n"
                "}\n",
                (unsigned)jm.count, (unsigned long long)jm.sum_indep_bits_q12,
                (unsigned long long)jm.seq_joint_bits_q12, (unsigned long long)jm.shared_bits_q12,
                (unsigned long long)jm.sum_cond_shared_bits_q12,
                (long long)jm.joint_savings_bits_q12, (long long)jm.extract_gain_bits_q12);
        if (fclose(fp) != 0) {
            return 1;
        }
    }
    printf("[eval-mdl-group] n=%u indep_q12=%llu seq_q12=%llu extract_gain_q12=%lld\n",
           (unsigned)jm.count, (unsigned long long)jm.sum_indep_bits_q12,
           (unsigned long long)jm.seq_joint_bits_q12, (long long)jm.extract_gain_bits_q12);
    return 0;
}

static int info_cmd_superpos_audit(int argc, char **argv) {
    const char *out_json = info_parse_opt(argc, argv, 2, "--out-json");
    info_superpos_audit_t aud;
    bool ok = run_superposition_audit(&aud);
    if (out_json != NULL) {
        FILE *fp = fopen(out_json, "wb");
        if (fp == NULL) {
            return 1;
        }
        fprintf(fp,
                "{\n"
                "  \"sframe_ok\": %s,\n"
                "  \"sframe_parseval_ok\": %s,\n"
                "  \"sframe_erasure_ok\": %s,\n"
                "  \"walsh_raw_bytes\": %u,\n"
                "  \"walsh_time_bytes\": %u,\n"
                "  \"walsh_basis_bytes\": %u,\n"
                "  \"walsh_encoded_bytes\": %u,\n"
                "  \"gint_raw_bytes\": %u,\n"
                "  \"gint_time_bytes\": %u,\n"
                "  \"gint_basis_bytes\": %u,\n"
                "  \"gint_encoded_bytes\": %u,\n"
                "  \"prng_raw_bytes\": %u,\n"
                "  \"prng_encoded_bytes\": %u,\n"
                "  \"dual_roundtrip_ok\": %s,\n"
                "  \"holo_diag_norm\": %llu,\n"
                "  \"holo_zero_leakage_shards\": %u,\n"
                "  \"holo_recover_2of3_shards\": %u,\n"
                "  \"holo_recover_rho_shards\": %u,\n"
                "  \"sroute_exact_ok\": %s,\n"
                "  \"sroute_erasure_ok\": %s,\n"
                "  \"sroute_hops\": %u,\n"
                "  \"comb_rank_ok\": %s,\n"
                "  \"comb_walsh_raw_bytes\": %u,\n"
                "  \"comb_walsh_encoded_bytes\": %u,\n"
                "  \"comb_blocks_comb\": %u,\n"
                "  \"codebook_ok\": %s,\n"
                "  \"codebook_raw_bytes\": %u,\n"
                "  \"codebook_encoded_bytes\": %u,\n"
                "  \"codebook_raw_l2\": %llu,\n"
                "  \"codebook_resid_l2\": %llu,\n"
                "  \"ok\": %s\n"
                "}\n",
                aud.sframe_ok ? "true" : "false", aud.sframe_parseval_ok ? "true" : "false",
                aud.sframe_erasure_ok ? "true" : "false", (unsigned)aud.walsh_raw_bytes,
                (unsigned)aud.walsh_time_bytes, (unsigned)aud.walsh_basis_bytes,
                (unsigned)aud.walsh_encoded_bytes, (unsigned)aud.gint_raw_bytes,
                (unsigned)aud.gint_time_bytes, (unsigned)aud.gint_basis_bytes,
                (unsigned)aud.gint_encoded_bytes, (unsigned)aud.prng_raw_bytes,
                (unsigned)aud.prng_encoded_bytes, aud.dual_roundtrip_ok ? "true" : "false",
                (unsigned long long)aud.holo_diag_norm, (unsigned)aud.holo_zero_leakage_shards,
                (unsigned)aud.holo_recover_2of3_shards, (unsigned)aud.holo_recover_rho_shards,
                aud.sroute_exact_ok ? "true" : "false", aud.sroute_erasure_ok ? "true" : "false",
                (unsigned)aud.sroute_hops, aud.comb_rank_ok ? "true" : "false",
                (unsigned)aud.comb_walsh_raw_bytes, (unsigned)aud.comb_walsh_encoded_bytes,
                (unsigned)aud.comb_blocks_comb, aud.codebook_ok ? "true" : "false",
                (unsigned)aud.codebook_raw_bytes, (unsigned)aud.codebook_encoded_bytes,
                (unsigned long long)aud.codebook_raw_l2, (unsigned long long)aud.codebook_resid_l2,
                ok ? "true" : "false");
        if (fclose(fp) != 0) {
            return 1;
        }
    }
    printf("[superpos-audit] ok=%s sframe=(proj=%s parseval=%s erase=%s) "
           "walsh=%u->%uB gint=%u->%uB prng=%u->%uB holo=(leak0=%u/3 coh=%u/3 rho=%u/3 diag=%llu) "
           "sroute=(exact=%s erase=%s hops=%u) comb=(ok=%s m8=%u->%uB blks=%u) "
           "isc1=(ok=%s %u->%uB l2=%llu->%llu)\n",
           ok ? "true" : "false", aud.sframe_ok ? "1" : "0", aud.sframe_parseval_ok ? "1" : "0",
           aud.sframe_erasure_ok ? "1" : "0", (unsigned)aud.walsh_raw_bytes,
           (unsigned)aud.walsh_encoded_bytes, (unsigned)aud.gint_raw_bytes,
           (unsigned)aud.gint_encoded_bytes, (unsigned)aud.prng_raw_bytes,
           (unsigned)aud.prng_encoded_bytes, (unsigned)aud.holo_zero_leakage_shards,
           (unsigned)aud.holo_recover_2of3_shards, (unsigned)aud.holo_recover_rho_shards,
           (unsigned long long)aud.holo_diag_norm, aud.sroute_exact_ok ? "1" : "0",
           aud.sroute_erasure_ok ? "1" : "0", (unsigned)aud.sroute_hops,
           aud.comb_rank_ok ? "1" : "0", (unsigned)aud.comb_walsh_raw_bytes,
           (unsigned)aud.comb_walsh_encoded_bytes, (unsigned)aud.comb_blocks_comb,
           aud.codebook_ok ? "1" : "0", (unsigned)aud.codebook_raw_bytes,
           (unsigned)aud.codebook_encoded_bytes, (unsigned long long)aud.codebook_raw_l2,
           (unsigned long long)aud.codebook_resid_l2);
    return ok ? 0 : 1;
}

static bool info_load_i16_blocks(const char *in_p, size_t *out_samps) {
    size_t len = 0U;
    if (!info_read_file(in_p, g_buf_a, INFO_CLI_MAX_BYTES, &len) || len == 0U ||
        (len & UINT32_C(127)) != 0U) {
        (void)fprintf(stderr, "ERROR: input must be non-empty multiple of 128 bytes (64 int16)\n");
        return false;
    }
    size_t n_samps = len >> 1U;
    for (size_t i = 0U; i < n_samps; i++) {
        uint32_t u = (uint32_t)g_buf_a[i * 2U] | ((uint32_t)g_buf_a[(i * 2U) + 1U] << 8U);
        g_i16_buf[i] = (int16_t)(uint16_t)u;
    }
    *out_samps = n_samps;
    return true;
}

static bool info_save_i16_samples(const char *out_p, size_t n_samps) {
    if (n_samps == 0U || (n_samps * 2U) > sizeof(g_buf_b)) {
        return false;
    }
    for (size_t i = 0U; i < n_samps; i++) {
        uint32_t u = (uint32_t)(uint16_t)g_i16_buf[i];
        g_buf_b[i * 2U] = (uint8_t)(u & UINT32_C(0xFF));
        g_buf_b[(i * 2U) + 1U] = (uint8_t)((u >> 8U) & UINT32_C(0xFF));
    }
    return info_write_file(out_p, g_buf_b, n_samps * 2U);
}

static int info_cmd_dualbasis_encode(int argc, char **argv) {
    const char *in_p = argv[2];
    const char *out_p = argv[3];
    const char *out_json = info_parse_opt(argc, argv, 4, "--out-json");
    size_t n_samps = 0U;
    if (!info_load_i16_blocks(in_p, &n_samps)) {
        return 1;
    }
    info_dualbasis_stats_t st;
    size_t enc_len = info_dualbasis_encode(g_i16_buf, n_samps, g_buf_b, sizeof(g_buf_b), &st);
    if (enc_len == 0U || !info_write_file(out_p, g_buf_b, enc_len)) {
        (void)fprintf(stderr, "ERROR: dualbasis encode/write failed\n");
        return 1;
    }
    if (out_json != NULL) {
        FILE *fp = fopen(out_json, "wb");
        if (fp == NULL) {
            return 1;
        }
        fprintf(fp,
                "{\n"
                "  \"n_blocks\": %u,\n"
                "  \"raw_bytes\": %u,\n"
                "  \"time_bytes\": %u,\n"
                "  \"walsh_bytes\": %u,\n"
                "  \"gint_bytes\": %u,\n"
                "  \"encoded_bytes\": %u,\n"
                "  \"blocks_time\": %u,\n"
                "  \"blocks_walsh\": %u,\n"
                "  \"blocks_gint\": %u,\n"
                "  \"blocks_raw\": %u,\n"
                "  \"blocks_comb\": %u\n"
                "}\n",
                (unsigned)st.n_blocks, (unsigned)st.raw_bytes, (unsigned)st.time_bytes,
                (unsigned)st.walsh_bytes, (unsigned)st.gint_bytes, (unsigned)st.encoded_bytes,
                (unsigned)st.blocks_time, (unsigned)st.blocks_walsh, (unsigned)st.blocks_gint,
                (unsigned)st.blocks_raw, (unsigned)st.blocks_comb);
        if (fclose(fp) != 0) {
            return 1;
        }
    }
    printf("[dualbasis-encode] %uB -> %uB (t=%u w=%u g=%u | blks t=%u w=%u g=%u raw=%u comb=%u)\n",
           (unsigned)st.raw_bytes, (unsigned)st.encoded_bytes, (unsigned)st.time_bytes,
           (unsigned)st.walsh_bytes, (unsigned)st.gint_bytes, (unsigned)st.blocks_time,
           (unsigned)st.blocks_walsh, (unsigned)st.blocks_gint, (unsigned)st.blocks_raw,
           (unsigned)st.blocks_comb);
    return 0;
}

static int info_cmd_dualbasis_decode(const char *in_p, const char *out_p) {
    size_t len = 0U;
    if (!info_read_file(in_p, g_buf_a, INFO_CLI_MAX_BYTES, &len)) {
        (void)fprintf(stderr, "ERROR: cannot read %s\n", in_p);
        return 1;
    }
    size_t n_samps = info_dualbasis_decode(g_buf_a, len, g_i16_buf, sizeof(g_i16_buf) >> 1U);
    if (n_samps == 0U || !info_save_i16_samples(out_p, n_samps)) {
        (void)fprintf(stderr, "ERROR: invalid ISP1 stream or write failed %s\n", in_p);
        return 1;
    }
    printf("[dualbasis-decode] %zuB -> %zuB\n", len, n_samps * 2U);
    return 0;
}

static int info_cmd_codebook_encode(int argc, char **argv) {
    const char *in_p = argv[2];
    const char *out_p = argv[3];
    const char *seed_s = info_parse_opt(argc, argv, 4, "--seed");
    const char *stages_s = info_parse_opt(argc, argv, 4, "--stages");
    const char *log2m_s = info_parse_opt(argc, argv, 4, "--log2-m");
    const char *out_json = info_parse_opt(argc, argv, 4, "--out-json");

    uint64_t seed = UINT64_C(0x5EED15C1);
    uint64_t stages = UINT64_C(4);
    uint64_t log2_m = UINT64_C(3);
    if (seed_s != NULL && !info_parse_u64(seed_s, &seed)) {
        (void)fprintf(stderr, "ERROR: invalid --seed %s\n", seed_s);
        return 1;
    }
    if (stages_s != NULL && (!info_parse_u64(stages_s, &stages) || stages == 0U || stages > 8U)) {
        (void)fprintf(stderr, "ERROR: invalid --stages (1..8)\n");
        return 1;
    }
    if (log2m_s != NULL && (!info_parse_u64(log2m_s, &log2_m) || log2_m > 4U)) {
        (void)fprintf(stderr, "ERROR: invalid --log2-m (0..4)\n");
        return 1;
    }

    size_t n_samps = 0U;
    if (!info_load_i16_blocks(in_p, &n_samps)) {
        return 1;
    }
    info_codebook_stats_t st;
    size_t enc_len = info_codebook_encode(g_i16_buf, n_samps, seed, (uint32_t)stages,
                                          (uint32_t)log2_m, g_buf_b, sizeof(g_buf_b), &st);
    if (enc_len == 0U || !info_write_file(out_p, g_buf_b, enc_len)) {
        (void)fprintf(stderr, "ERROR: codebook encode/write failed\n");
        return 1;
    }
    if (out_json != NULL) {
        FILE *fp = fopen(out_json, "wb");
        if (fp == NULL) {
            return 1;
        }
        fprintf(fp,
                "{\n"
                "  \"n_blocks\": %u,\n"
                "  \"raw_bytes\": %u,\n"
                "  \"encoded_bytes\": %u,\n"
                "  \"active_stages\": %u,\n"
                "  \"raw_energy_l2\": %llu,\n"
                "  \"resid_energy_l2\": %llu,\n"
                "  \"energy_monotone_ok\": %s\n"
                "}\n",
                (unsigned)st.n_blocks, (unsigned)st.raw_bytes, (unsigned)st.encoded_bytes,
                (unsigned)st.active_stages, (unsigned long long)st.raw_energy_l2,
                (unsigned long long)st.resid_energy_l2, st.energy_monotone_ok ? "true" : "false");
        if (fclose(fp) != 0) {
            return 1;
        }
    }
    printf("[codebook-encode] %uB -> %uB (stages=%u active=%u l2=%llu->%llu mono=%s)\n",
           (unsigned)st.raw_bytes, (unsigned)st.encoded_bytes, (unsigned)stages,
           (unsigned)st.active_stages, (unsigned long long)st.raw_energy_l2,
           (unsigned long long)st.resid_energy_l2, st.energy_monotone_ok ? "1" : "0");
    return 0;
}

static int info_cmd_codebook_decode(const char *in_p, const char *out_p) {
    size_t len = 0U;
    if (!info_read_file(in_p, g_buf_a, INFO_CLI_MAX_BYTES, &len)) {
        (void)fprintf(stderr, "ERROR: cannot read %s\n", in_p);
        return 1;
    }
    size_t n_samps = info_codebook_decode(g_buf_a, len, g_i16_buf, sizeof(g_i16_buf) >> 1U);
    if (n_samps == 0U || !info_save_i16_samples(out_p, n_samps)) {
        (void)fprintf(stderr, "ERROR: invalid ISC1 stream or write failed %s\n", in_p);
        return 1;
    }
    printf("[codebook-decode] %zuB -> %zuB\n", len, n_samps * 2U);
    return 0;
}

static const char *cli_json_skip_ws(const char *p, const char *end) {
    while (p < end && (*p == ' ' || *p == '\t' || *p == '\n' || *p == '\r')) {
        p++;
    }
    return p;
}

static const char *cli_json_skip_str(const char *p, const char *end) {
    if (p >= end || *p != '"') {
        return end;
    }
    p++;
    while (p < end) {
        if (*p == '\\') {
            p += 2;
            continue;
        }
        if (*p == '"') {
            return p + 1;
        }
        p++;
    }
    return end;
}

static const char *cli_json_skip_val(const char *p, const char *end) {
    p = cli_json_skip_ws(p, end);
    if (p >= end) {
        return end;
    }
    if (*p == '"') {
        return cli_json_skip_str(p, end);
    }
    if (*p == '{' || *p == '[') {
        char open_c = *p;
        char close_c = (open_c == '{') ? '}' : ']';
        int depth = 1;
        p++;
        while (p < end && depth > 0) {
            if (*p == '"') {
                p = cli_json_skip_str(p, end);
                continue;
            }
            if (*p == open_c) {
                depth++;
            } else if (*p == close_c) {
                depth--;
            }
            p++;
        }
        return p;
    }
    while (p < end && *p != ',' && *p != '}' && *p != ']' && *p != ' ' && *p != '\t' &&
           *p != '\n' && *p != '\r') {
        p++;
    }
    return p;
}

static const char *cli_json_obj_get(const char *obj, const char *end, const char *key) {
    const char *p = cli_json_skip_ws(obj, end);
    if (p >= end || *p != '{') {
        return NULL;
    }
    p++;
    size_t klen = strlen(key);
    while (p < end) {
        p = cli_json_skip_ws(p, end);
        if (p >= end || *p == '}') {
            break;
        }
        if (*p == ',') {
            p++;
            continue;
        }
        if (*p != '"') {
            break;
        }
        const char *kstart = p + 1;
        const char *kend_q = cli_json_skip_str(p, end);
        if (kend_q <= p + 1 || kend_q > end) {
            break;
        }
        size_t cur_klen = (size_t)((kend_q - 1) - kstart);
        p = cli_json_skip_ws(kend_q, end);
        if (p >= end || *p != ':') {
            break;
        }
        p = cli_json_skip_ws(p + 1, end);
        if (cur_klen == klen && memcmp(kstart, key, klen) == 0) {
            return p;
        }
        p = cli_json_skip_val(p, end);
    }
    return NULL;
}

static bool cli_json_parse_i64(const char *p, const char *end, int64_t *out) {
    if (p == NULL || out == NULL) {
        return false;
    }
    p = cli_json_skip_ws(p, end);
    if (p >= end) {
        return false;
    }
    char buf[48];
    size_t n = 0U;
    while (p + n < end && n + 1U < sizeof(buf)) {
        char c = p[n];
        if ((c >= '0' && c <= '9') || c == '-' || c == '+') {
            buf[n++] = c;
        } else {
            break;
        }
    }
    if (n == 0U) {
        return false;
    }
    buf[n] = '\0';
    char *ep = NULL;
    long long v = strtoll(buf, &ep, 10);
    if (ep == NULL || *ep != '\0') {
        return false;
    }
    *out = (int64_t)v;
    return true;
}

static bool cli_json_parse_f64(const char *p, const char *end, double *out) {
    if (p == NULL || out == NULL) {
        return false;
    }
    p = cli_json_skip_ws(p, end);
    if (p >= end) {
        return false;
    }
    char buf[64];
    size_t n = 0U;
    while (p + n < end && n + 1U < sizeof(buf)) {
        char c = p[n];
        if ((c >= '0' && c <= '9') || c == '-' || c == '+' || c == '.' || c == 'e' || c == 'E') {
            buf[n++] = c;
        } else {
            break;
        }
    }
    if (n == 0U) {
        return false;
    }
    buf[n] = '\0';
    char *ep = NULL;
    double v = strtod(buf, &ep);
    if (ep == NULL || *ep != '\0') {
        return false;
    }
    *out = v;
    return true;
}

static uint32_t cli_parse_env_token(const char *p, const char *end) {
    if (p == NULL) {
        return UINT32_C(4);
    }
    p = cli_json_skip_ws(p, end);
    if (p >= end) {
        return UINT32_C(4);
    }
    if (*p != '"') {
        int64_t iv = 4;
        if (cli_json_parse_i64(p, end, &iv) && iv >= 0 && iv <= 4) {
            return (uint32_t)iv;
        }
        return UINT32_C(4);
    }
    const char *eq = cli_json_skip_str(p, end);
    size_t len = (eq > p + 1) ? (size_t)((eq - 1) - (p + 1)) : 0U;
    const char *s = p + 1;
    if (len == 7U && memcmp(s, "skyOpen", 7U) == 0) {
        return UINT32_C(0);
    }
    if (len == 11U && memcmp(s, "urbanFacade", 11U) == 0) {
        return UINT32_C(1);
    }
    if (len == 13U && memcmp(s, "groundSurface", 13U) == 0) {
        return UINT32_C(2);
    }
    if (len == 12U && memcmp(s, "roadCorridor", 12U) == 0) {
        return UINT32_C(3);
    }
    return UINT32_C(4);
}

static uint32_t cli_parse_beh_token(const char *p, const char *end) {
    if (p == NULL) {
        return UINT32_C(0);
    }
    p = cli_json_skip_ws(p, end);
    if (p >= end) {
        return UINT32_C(0);
    }
    if (*p != '"') {
        int64_t iv = 0;
        if (cli_json_parse_i64(p, end, &iv) && iv >= 0 && iv <= 5) {
            return (uint32_t)iv;
        }
        return UINT32_C(0);
    }
    const char *eq = cli_json_skip_str(p, end);
    size_t len = (eq > p + 1) ? (size_t)((eq - 1) - (p + 1)) : 0U;
    const char *s = p + 1;
    if (len == 13U && memcmp(s, "staticPerched", 13U) == 0) {
        return UINT32_C(0);
    }
    if (len == 8U && memcmp(s, "freeFall", 8U) == 0) {
        return UINT32_C(1);
    }
    if (len == 14U && memcmp(s, "cruisingMotion", 14U) == 0) {
        return UINT32_C(2);
    }
    if (len == 17U && memcmp(s, "approachingHazard", 17U) == 0) {
        return UINT32_C(3);
    }
    if (len == 15U && memcmp(s, "impactCollision", 15U) == 0) {
        return UINT32_C(4);
    }
    if (len == 12U && memcmp(s, "restOnGround", 12U) == 0) {
        return UINT32_C(5);
    }
    return UINT32_C(0);
}

static const char *cli_env_name(uint32_t env_id) {
    static const char *const k_names[5] = {"skyOpen", "urbanFacade", "groundSurface",
                                           "roadCorridor", "indoorStatic"};
    return (env_id < 5U) ? k_names[env_id] : "unknown";
}

static const char *cli_beh_name(uint32_t beh_id) {
    static const char *const k_names[6] = {"staticPerched",     "freeFall",        "cruisingMotion",
                                           "approachingHazard", "impactCollision", "restOnGround"};
    return (beh_id < 6U) ? k_names[beh_id] : "unknown";
}

static int64_t cli_f64_to_q16(double x) {
    double scaled = x * 65536.0;
    if (scaled > 2147483647.0) {
        scaled = 2147483647.0;
    } else if (scaled < -2147483648.0) {
        scaled = -2147483648.0;
    }
    return (int64_t)scaled;
}

static int info_cmd_distill_spec(int argc, char **argv) {
    const char *in_p = argv[2];
    const char *pen_s = info_parse_opt(argc, argv, 3, "--penalty-bits");
    const char *nov_s = info_parse_opt(argc, argv, 3, "--novel-thresh-bits");
    const char *out_json = info_parse_opt(argc, argv, 3, "--out-json");

    uint64_t penalty_bits = UINT64_C(12);
    uint64_t novel_bits = UINT64_C(2048);
    if (pen_s != NULL && !info_parse_u64(pen_s, &penalty_bits)) {
        (void)fprintf(stderr, "ERROR: invalid --penalty-bits\n");
        return 1;
    }
    if (nov_s != NULL && !info_parse_u64(nov_s, &novel_bits)) {
        (void)fprintf(stderr, "ERROR: invalid --novel-thresh-bits\n");
        return 1;
    }

    size_t len = 0U;
    if (!info_read_file(in_p, g_buf_a, INFO_CLI_MAX_BYTES, &len)) {
        (void)fprintf(stderr, "ERROR: cannot read %s\n", in_p);
        return 1;
    }
    const char *root = (const char *)g_buf_a;
    const char *end = root + len;
    const char *frames_arr = cli_json_obj_get(root, end, "frames");
    bool is_frames = (frames_arr != NULL && *frames_arr == '[');
    const char *arr = is_frames ? frames_arr : cli_json_obj_get(root, end, "samples");
    if (arr == NULL || *arr != '[') {
        (void)fprintf(stderr, "ERROR: missing 'frames' or 'samples' array in %s\n", in_p);
        return 1;
    }

    uint32_t count = UINT32_C(0);
    const char *arr_end = cli_json_skip_val(arr, end);
    const char *cur = arr + 1;
    while (cur < arr_end && count < (uint32_t)(sizeof(g_mdl_samples) / sizeof(g_mdl_samples[0]))) {
        cur = cli_json_skip_ws(cur, arr_end);
        if (cur >= arr_end || *cur == ']') {
            break;
        }
        if (*cur == ',') {
            cur++;
            continue;
        }
        if (*cur != '{') {
            break;
        }
        const char *obj_end = cli_json_skip_val(cur, arr_end);
        info_mdl_sample_t *sm = &g_mdl_samples[count];
        memset(sm, 0, sizeof(*sm));
        if (is_frames) {
            int64_t fidx = (int64_t)count;
            (void)cli_json_parse_i64(cli_json_obj_get(cur, obj_end, "frame_idx"), obj_end, &fidx);
            uint32_t env_id = cli_parse_env_token(cli_json_obj_get(cur, obj_end, "env"), obj_end);
            uint32_t beh_id =
                cli_parse_beh_token(cli_json_obj_get(cur, obj_end, "behavior"), obj_end);
            double wvy = 0.0;
            double arms = 0.0;
            (void)cli_json_parse_f64(cli_json_obj_get(cur, obj_end, "world_vy"), obj_end, &wvy);
            (void)cli_json_parse_f64(cli_json_obj_get(cur, obj_end, "audio_rms"), obj_end, &arms);
            sm->idx = (fidx >= 0) ? (uint32_t)fidx : count;
            sm->regime = (env_id & UINT32_C(0xFF)) | ((beh_id & UINT32_C(0xFF)) << 8U);
            sm->signal_q16 = cli_f64_to_q16(wvy);
            sm->aux_q16 = cli_f64_to_q16(arms);
        } else {
            int64_t idx = (int64_t)count;
            int64_t reg = 0;
            (void)cli_json_parse_i64(cli_json_obj_get(cur, obj_end, "idx"), obj_end, &idx);
            (void)cli_json_parse_i64(cli_json_obj_get(cur, obj_end, "regime"), obj_end, &reg);
            (void)cli_json_parse_i64(cli_json_obj_get(cur, obj_end, "signal_q16"), obj_end,
                                     &sm->signal_q16);
            (void)cli_json_parse_i64(cli_json_obj_get(cur, obj_end, "aux_q16"), obj_end,
                                     &sm->aux_q16);
            sm->idx = (idx >= 0) ? (uint32_t)idx : count;
            sm->regime = (reg >= 0) ? (uint32_t)reg : UINT32_C(0);
        }
        count++;
        cur = obj_end;
    }
    if (count == UINT32_C(0)) {
        (void)fprintf(stderr, "ERROR: empty sample array in %s\n", in_p);
        return 1;
    }

    info_distill_mdl_spec(g_mdl_samples, count, penalty_bits << 12U, novel_bits << 12U,
                          &g_mdl_spec);

    double raw_b = (double)g_mdl_spec.raw_bits_q12 / 4096.0;
    double dist_b = (double)g_mdl_spec.distilled_bits_q12 / 4096.0;
    double gain_b = (double)g_mdl_spec.mdl_gain_bits_q12 / 4096.0;
    double res_b = (double)g_mdl_spec.residual_bits_q12 / 4096.0;
    double comp_ratio = (g_mdl_spec.num_events > 0U)
                            ? ((double)g_mdl_spec.raw_samples / (double)g_mdl_spec.num_events)
                            : 1.0;

    if (out_json != NULL) {
        FILE *fp = fopen(out_json, "wb");
        if (fp == NULL) {
            (void)fprintf(stderr, "ERROR: cannot write %s\n", out_json);
            return 1;
        }
        fprintf(fp,
                "{\n"
                "  \"raw_samples\": %u,\n"
                "  \"num_events\": %u,\n"
                "  \"regime_switches\": %u,\n"
                "  \"compression_ratio\": %.2f,\n"
                "  \"raw_bits\": %.2f,\n"
                "  \"distilled_bits\": %.2f,\n"
                "  \"mdl_gain_bits\": %.2f,\n"
                "  \"mdl_gain_bits_q12\": %lld,\n"
                "  \"residual_bits\": %.2f,\n"
                "  \"residual_bits_q12\": %llu,\n"
                "  \"novel_residual\": %s,\n"
                "  \"spec_merkle\": \"0x%016llx\",\n"
                "  \"events\": [\n",
                (unsigned)g_mdl_spec.raw_samples, (unsigned)g_mdl_spec.num_events,
                (unsigned)g_mdl_spec.regime_switches, comp_ratio, raw_b, dist_b, gain_b,
                (long long)g_mdl_spec.mdl_gain_bits_q12, res_b,
                (unsigned long long)g_mdl_spec.residual_bits_q12,
                (g_mdl_spec.novel_residual != UINT32_C(0)) ? "true" : "false",
                (unsigned long long)g_mdl_spec.spec_merkle);
        for (uint32_t e = UINT32_C(0); e < g_mdl_spec.num_events; e++) {
            const info_mdl_event_t *ev = &g_mdl_spec.events[e];
            uint32_t env_id = ev->regime & UINT32_C(0xFF);
            uint32_t beh_id = (ev->regime >> 8U) & UINT32_C(0xFF);
            fprintf(fp,
                    "    {\"start_idx\": %u, \"end_idx\": %u, \"count\": %u, \"regime\": %u, "
                    "\"env_id\": %u, \"behavior_id\": %u, \"env\": \"%s\", \"behavior\": \"%s\", "
                    "\"peak_signal_q16\": %lld, \"peak_aux_q16\": %lld, "
                    "\"segment_bits\": %.2f, \"surprise_bits\": %.2f}%s\n",
                    (unsigned)ev->start_idx, (unsigned)ev->end_idx, (unsigned)ev->count,
                    (unsigned)ev->regime, (unsigned)env_id, (unsigned)beh_id, cli_env_name(env_id),
                    cli_beh_name(beh_id), (long long)ev->peak_signal_q16,
                    (long long)ev->peak_aux_q16, (double)ev->segment_bits_q12 / 4096.0,
                    (double)ev->surprise_bits_q12 / 4096.0,
                    (e + 1U < g_mdl_spec.num_events) ? "," : "");
        }
        fprintf(fp, "  ]\n}\n");
        if (fclose(fp) != 0) {
            return 1;
        }
    }

    printf("[distill-spec] samples=%u -> events=%u (%.2fx) switches=%u raw=%.1fb "
           "distilled=%.1fb gain=%.1fb residual=%.1fb novel=%u merkle=0x%016llx\n",
           (unsigned)g_mdl_spec.raw_samples, (unsigned)g_mdl_spec.num_events, comp_ratio,
           (unsigned)g_mdl_spec.regime_switches, raw_b, dist_b, gain_b, res_b,
           (unsigned)g_mdl_spec.novel_residual, (unsigned long long)g_mdl_spec.spec_merkle);
    return 0;
}

int main(int argc, char **argv) {
    bool is_help = (argc >= 2 && (info_cstr_eq(argv[1], "-h") || info_cstr_eq(argv[1], "--help")));
    if (argc < 2 || is_help) {
        (void)fprintf(
            is_help ? stdout : stderr,
            "Usage:\n  info selftest\n  info compress <in> <out.inf> [--no-alg]\n"
            "  info decompress <in.inf> <out>\n"
            "  info eval-bpb <in> [--no-alg] [--fast] [--out-json <p>]\n"
            "  info eval-numeric <in_i64_bin> [--fast] [--out-json <p>]\n"
            "  info ncd <file_a> <file_b> [--out-json <p>]\n"
            "  info alpha-canon <in> <out> [--lang raw|c|lean|py|expr]\n"
            "  info alpha-ncd <file_a> <file_b> [--lang raw|c|lean|py|expr] [--out-json <p>]\n"
            "  info eval-mdl-group [--alpha] [--lang raw|c|lean|py|expr] [--shared <m>] "
            "[--out-json <p>] <f1> ...\n"
            "  info causal-mdl <x_file> <y_file> [--out-json <p>]\n"
            "  info classify-<ctw|separation|delsarte|causal> [--out-json <p>]\n"
            "  info superpos-audit [--out-json <p>]\n"
            "  info dualbasis-encode <in_i16_bin> <out.isp1> [--out-json <p>]\n"
            "  info dualbasis-decode <in.isp1> <out_i16_bin>\n"
            "  info codebook-encode <in_i16_bin> <out.isc1> [--seed <u64>] [--stages <1..8>] "
            "[--log2-m <0..4>] [--out-json <p>]\n"
            "  info codebook-decode <in.isc1> <out_i16_bin>\n"
            "  info distill-spec <in.json> [--penalty-bits <u64>] [--novel-thresh-bits <u64>] "
            "[--out-json <p>]\n"
            "  info hunt <alg-blindspot|ctw-switch|delsarte-gap|balke-pearl|causal-mdl> "
            "[--seed <u64>] [--out-lean <p>] [--out-fir <p>] [--out-json <p>]\n");
        return is_help ? 0 : 1;
    }
    if (info_cstr_eq(argv[1], "selftest")) {
        return info_cmd_selftest();
    }
    if (info_cstr_eq(argv[1], "compress") && argc >= 4) {
        return info_cmd_compress(argc, argv);
    }
    if (info_cstr_eq(argv[1], "decompress") && argc >= 4) {
        return info_cmd_decompress(argv[2], argv[3]);
    }
    if (info_cstr_eq(argv[1], "eval-bpb") && argc >= 3) {
        return info_cmd_eval_bpb(argc, argv);
    }
    if (info_cstr_eq(argv[1], "eval-numeric") && argc >= 3) {
        return info_cmd_eval_numeric(argc, argv);
    }
    if (info_cstr_eq(argv[1], "ncd") && argc >= 4) {
        return info_cmd_ncd(argc, argv);
    }
    if (info_cstr_eq(argv[1], "alpha-canon") && argc >= 4) {
        return info_cmd_alpha_canon(argc, argv);
    }
    if (info_cstr_eq(argv[1], "alpha-ncd") && argc >= 4) {
        return info_cmd_alpha_ncd(argc, argv);
    }
    if (info_cstr_eq(argv[1], "eval-mdl-group") && argc >= 3) {
        return info_cmd_eval_mdl_group(argc, argv);
    }
    if (info_cstr_eq(argv[1], "causal-mdl") && argc >= 4) {
        return info_cmd_causal_mdl(argc, argv);
    }
    if (info_cstr_eq(argv[1], "classify-ctw")) {
        return info_cmd_classify_ctw(info_parse_opt(argc, argv, 2, "--out-json"));
    }
    if (info_cstr_eq(argv[1], "classify-separation")) {
        return info_cmd_classify_separation(info_parse_opt(argc, argv, 2, "--out-json"));
    }
    if (info_cstr_eq(argv[1], "classify-delsarte")) {
        return info_cmd_classify_delsarte(info_parse_opt(argc, argv, 2, "--out-json"));
    }
    if (info_cstr_eq(argv[1], "classify-causal")) {
        return info_cmd_classify_causal(info_parse_opt(argc, argv, 2, "--out-json"));
    }
    if (info_cstr_eq(argv[1], "superpos-audit")) {
        return info_cmd_superpos_audit(argc, argv);
    }
    if (info_cstr_eq(argv[1], "dualbasis-encode") && argc >= 4) {
        return info_cmd_dualbasis_encode(argc, argv);
    }
    if (info_cstr_eq(argv[1], "dualbasis-decode") && argc >= 4) {
        return info_cmd_dualbasis_decode(argv[2], argv[3]);
    }
    if (info_cstr_eq(argv[1], "codebook-encode") && argc >= 4) {
        return info_cmd_codebook_encode(argc, argv);
    }
    if (info_cstr_eq(argv[1], "codebook-decode") && argc >= 4) {
        return info_cmd_codebook_decode(argv[2], argv[3]);
    }
    if (info_cstr_eq(argv[1], "distill-spec") && argc >= 3) {
        return info_cmd_distill_spec(argc, argv);
    }
    if (info_cstr_eq(argv[1], "hunt") && argc >= 3) {
        return info_cmd_hunt(argc, argv);
    }
    (void)fprintf(stderr, "ERROR: invalid arguments\n");
    return 1;
}
