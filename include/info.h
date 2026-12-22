#ifndef INFO_H
#define INFO_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

/* ============================================================================
 * INFO v1.0.0 — Pure Algorithmic Information, Hutter Context-Mixing & Causal MDL
 * ============================================================================
 * Freestanding Ring-0 Pure-GPR C17 API (0 heap, 0 FPU/SIMD, 0 udiv/sdiv, 0 blr).
 * ============================================================================ */

#define INFO_INF1_MAGIC        UINT32_C(0x31464E49) /* "INF1" LE */
#define INFO_INF1_HEADER_BYTES UINT32_C(16)
#define INFO_CODEC_FLAG_ALG    UINT32_C(1)
#define INFO_LANG_RAW          UINT32_C(0)
#define INFO_LANG_C            UINT32_C(1)
#define INFO_LANG_LEAN         UINT32_C(2)
#define INFO_LANG_PY           UINT32_C(3)
#define INFO_LANG_LEAN_EXPR    UINT32_C(4)
#define INFO_LANG_C_STRICT     UINT32_C(5)
#define INFO_ALPHA_HT_SIZE     UINT32_C(8192)
#define INFO_ALPHA_MAX_IDS     UINT32_C(4096)
#define INFO_FNV1A_OFFSET      UINT64_C(0xCBF29CE484222325)
#define INFO_FNV1A_PRIME       UINT64_C(0x00000100000001B3)

#ifdef INFO_WASM_COMPACT_WS
/* Opt-in compact workspace for browser WASM online evaluation (<= 12 KiB streams, ~1.5 MiB BSS).
 * Must be defined identically for info_ring0.c and caller; NOT wire-compatible with standard INF1.
 */
#define INFO_WS_ORD2_SIZE     UINT32_C(32768)
#define INFO_WS_ORD3_SIZE     UINT32_C(65536)
#define INFO_WS_ORD4_SIZE     UINT32_C(65536)
#define INFO_WS_ORD6_SIZE     UINT32_C(65536)
#define INFO_WS_SPARSE_SIZE   UINT32_C(32768)
#define INFO_WS_WORD_SIZE     UINT32_C(65536)
#define INFO_WS_RING_SIZE     UINT32_C(32768)
#define INFO_WS_MATCH_HT_SIZE UINT32_C(16384)
#else
#define INFO_WS_ORD2_SIZE     UINT32_C(262144)
#define INFO_WS_ORD3_SIZE     UINT32_C(524288)
#define INFO_WS_ORD4_SIZE     UINT32_C(524288)
#define INFO_WS_ORD6_SIZE     UINT32_C(524288)
#define INFO_WS_SPARSE_SIZE   UINT32_C(262144)
#define INFO_WS_WORD_SIZE     UINT32_C(524288)
#define INFO_WS_RING_SIZE     UINT32_C(1048576)
#define INFO_WS_MATCH_HT_SIZE UINT32_C(262144)
#endif
#define INFO_WS_MIX_CTX     UINT32_C(512)
#define INFO_WS_NUM_EXPERTS UINT32_C(10)
#define INFO_SSE_CTX        UINT32_C(256)
#define INFO_SSE_BINS       UINT32_C(33)

typedef struct {
    uint16_t ord0[256];
    uint16_t ord1[65536];
    uint32_t ord2[INFO_WS_ORD2_SIZE];
    uint32_t ord3[INFO_WS_ORD3_SIZE];
    uint32_t ord4[INFO_WS_ORD4_SIZE];
    uint32_t ord6[INFO_WS_ORD6_SIZE];
    uint32_t sparse[INFO_WS_SPARSE_SIZE];
    uint32_t word_tbl[INFO_WS_WORD_SIZE];
    uint8_t ring[INFO_WS_RING_SIZE];
    uint32_t match_ht[INFO_WS_MATCH_HT_SIZE];
    int32_t mix_w[INFO_WS_MIX_CTX][INFO_WS_NUM_EXPERTS];
    uint16_t sse[INFO_SSE_CTX][INFO_SSE_BINS];
} info_codec_ws_t;

typedef struct {
    uint64_t orig_bytes;
    uint64_t total_bits_q12;
    uint64_t alg_hits;
    uint64_t match_hits;
    uint64_t max_surprise_q12;
    uint64_t spike_offset;
    uint64_t f0_bits_q12;
    uint64_t f1_bits_q12;
    uint64_t payload_fnv;
} info_stream_eval_t;

typedef struct {
    uint64_t keys[INFO_ALPHA_HT_SIZE];
    uint16_t vals[INFO_ALPHA_HT_SIZE];
    uint32_t unique_ids;
    uint32_t vx_count;
} info_alpha_ws_t;

typedef struct {
    uint32_t count;
    uint64_t sum_indep_bits_q12;
    uint64_t seq_joint_bits_q12;
    uint64_t shared_bits_q12;
    uint64_t sum_cond_shared_bits_q12;
    int64_t joint_savings_bits_q12;
    int64_t extract_gain_bits_q12;
} info_joint_mdl_t;

typedef struct {
    uint64_t stationary_bytes;
    uint64_t kt_stat_bits_q12;
    uint64_t ctw_stat_bits_q12;
    uint64_t sw_ctw_stat_bits_q12;
    uint64_t switching_bytes;
    uint64_t kt_sw_bits_q12;
    uint64_t ctw_sw_bits_q12;
    uint64_t sw_ctw_sw_bits_q12;
    uint32_t kt_conservation_ok;
    uint32_t switching_dominates_ok;
} info_ctw_atlas_t;

typedef struct {
    uint64_t stream_bytes;
    uint64_t lfsr_ctx_bits;
    uint64_t lfsr_alg_bits;
    uint64_t lfsr_hits;
    uint32_t lfsr_roundtrip_ok;
    uint64_t ca_ctx_bits;
    uint64_t ca_alg_bits;
    uint64_t ca_hits;
    uint32_t ca_roundtrip_ok;
    uint64_t aff_ctx_bits;
    uint64_t aff_alg_bits;
    uint64_t aff_hits;
    uint32_t aff_roundtrip_ok;
} info_sep_atlas_t;

typedef struct {
    uint32_t n;
    uint32_t d;
    uint64_t searu_code_size;
    uint64_t singleton_ub;
    uint64_t hamming_ub;
    uint64_t plotkin_ub;
    uint64_t delsarte_ub_num;
    uint64_t delsarte_ub_den;
    uint32_t dual_verified;
    uint32_t tight;
} info_delsarte_row_t;

typedef struct {
    uint32_t num_rows;
    uint32_t all_dual_ok;
    info_delsarte_row_t rows[12];
} info_delsarte_atlas_t;

typedef struct {
    int64_t bp_low_num;
    int64_t bp_high_num;
    uint64_t bp_den;
    int64_t bp_true_num;
    uint32_t bp_sound;
    uint32_t obs_equiv_verified;
    uint32_t causal_mdl_pairs_tested;
    uint32_t causal_mdl_correct;
    uint32_t sym_joint_blind_count;
} info_causal_atlas_t;

typedef struct {
    uint64_t seed;
    uint64_t stream_bytes;
    uint64_t pure_ctx_bytes;
    uint64_t full_alg_bytes;
    uint64_t alg_hits;
    uint32_t law_kind;
    uint32_t lfsr_taps;
    uint16_t init_state;
    uint32_t roundtrip_ok;
    uint64_t merkle;
} info_hunt_alg_t;

typedef struct {
    uint64_t seed;
    uint64_t len;
    uint64_t switch_pos;
    uint64_t ctw_bits_q12;
    uint64_t sw_bits_q12;
    uint64_t reg_diff_q12;
    uint32_t sw_dominates;
    uint64_t merkle;
} info_hunt_ctw_t;

typedef struct {
    uint64_t seed;
    uint32_t n;
    uint32_t d;
    uint64_t searu_size;
    uint64_t delsarte_num;
    uint64_t delsarte_den;
    uint64_t hamming_ub;
    uint32_t dual_ok;
    uint64_t merkle;
    uint32_t codewords[32];
    int64_t dual_y[16];
} info_hunt_delsarte_t;

typedef struct {
    uint64_t seed;
    uint32_t counts_z0[4]; /* (x0,y0),(x0,y1),(x1,y0),(x1,y1) */
    uint32_t counts_z1[4];
    int64_t low_num;
    int64_t high_num;
    uint64_t den;
    int64_t true_num;
    uint32_t natural_bound_ok;
    uint32_t obs_equiv_ok;
    uint64_t merkle;
} info_hunt_bp_t;

typedef struct {
    uint64_t seed;
    uint64_t stream_bytes;
    uint64_t lx_bits_q12;
    uint64_t ly_bits_q12;
    uint64_t ly_given_x_bits_q12;
    uint64_t lx_given_y_bits_q12;
    uint64_t lxy_total_q12;
    uint64_t lyx_total_q12;
    uint32_t dir_recovered;
    uint64_t merkle;
} info_hunt_causal_mdl_t;

/* Core Ring-0 utilities */
void info_zero_bytes(void *dst, size_t n);
uint64_t info_fnv1a(const uint8_t *data, size_t n);
uint64_t info_fnv1a_u64(uint64_t h, uint64_t x);

/* Pure-integer 12-bit probability <-> logit <-> Q12 entropy LUT transforms (0 udiv, 0 floats) */
int32_t info_stretch(uint32_t p);
uint32_t info_squash(int32_t x);
uint32_t info_neg_log2_q12(uint32_t p);

/* 32-bit E1/E2/E3 Binary Arithmetic Coder raw self-test primitive */
size_t info_ac_test_roundtrip(const uint8_t *src, size_t len, uint8_t *scratch_cmp, size_t cap_cmp,
                              uint8_t *scratch_dec);

/* Hutter Context-Mixing + Algorithmic Law-Induction Codec ("INF1") */
void info_ws_reset(info_codec_ws_t *ws);
size_t info_compress(info_codec_ws_t *ws, const uint8_t *src, size_t len, uint8_t *dst,
                     size_t dst_cap, uint32_t flags);
size_t info_decompress(info_codec_ws_t *ws, const uint8_t *src, size_t src_len, uint8_t *dst,
                       size_t dst_cap);

/* Online predictor evaluation with optional conditional priming buffer */
void info_eval_stream_bits(info_codec_ws_t *ws, const uint8_t *prefix, size_t prefix_len,
                           const uint8_t *src, size_t len, uint32_t flags, info_stream_eval_t *out);

/* Structural α-canonicalization & Joint MDL abstraction gain evaluator */
size_t info_alpha_canonicalize(info_alpha_ws_t *aws, const uint8_t *src, size_t src_len,
                               uint32_t lang, uint8_t *dst, size_t dst_cap);
void info_eval_joint_mdl(info_codec_ws_t *ws, const uint8_t *const *streams, const size_t *lens,
                         uint32_t count, const uint8_t *shared_buf, size_t shared_len,
                         uint32_t flags, info_joint_mdl_t *out);

/* Pure-Theory Deterministic Stream Generators (used by separation classify & tests) */
void info_gen_lfsr16_stream(uint16_t init_state, uint8_t *dst, size_t len);
void info_gen_lfsr23_stream(uint32_t init_state, uint8_t *dst, size_t len);
void info_gen_ca_rule30_stream(uint8_t init_row, uint8_t *dst, size_t len);
void info_gen_ca32_rule30_stream(uint32_t init_row, uint8_t *dst, size_t len);
void info_gen_affine_mod256_stream(uint8_t a, uint8_t c, uint8_t x0, uint8_t *dst, size_t len);
void info_gen_affine16_stream(uint16_t a, uint16_t c, uint16_t x0, uint8_t *dst, size_t len);

/* Exact Krawtchouk & Delsarte Dual Verifier (0 udiv) */
int64_t info_krawtchouk_int(uint32_t n, uint32_t k, uint32_t x);
bool info_verify_delsarte_dual(uint32_t n, uint32_t d, uint64_t claimed_num, uint64_t claimed_den,
                               const int64_t *y_pos);
void info_balke_pearl_bounds(const uint32_t c0[4], const uint32_t c1[4], int64_t *low_num,
                             int64_t *high_num, uint64_t *den);

/* Four Ring-0 Theory Classifiers */
void info_classify_ctw(info_ctw_atlas_t *out);
void info_classify_separation(info_codec_ws_t *ws, uint8_t *buf_a, uint8_t *buf_cmp,
                              uint8_t *buf_dec, size_t buf_cap, info_sep_atlas_t *out);
void info_classify_delsarte(info_delsarte_atlas_t *out);
void info_classify_causal(info_codec_ws_t *ws, uint8_t *scratch_x, uint8_t *scratch_y,
                          info_causal_atlas_t *out);

/* Five Deterministic Hunt Witnesses */
void info_hunt_alg_blindspot(uint64_t seed, info_codec_ws_t *ws, uint8_t *buf_raw, uint8_t *buf_cmp,
                             uint8_t *buf_dec, size_t cap, info_hunt_alg_t *out);
void info_hunt_ctw_switch(uint64_t seed, info_hunt_ctw_t *out);
void info_hunt_delsarte_gap(uint64_t seed, info_hunt_delsarte_t *out);
void info_hunt_balke_pearl(uint64_t seed, info_hunt_bp_t *out);
void info_hunt_causal_mdl(uint64_t seed, info_codec_ws_t *ws, uint8_t *bx, uint8_t *by,
                          info_hunt_causal_mdl_t *out);

/* ============================================================================
 * INF2 Streaming Continuous-State Hutter Context-Mixing Engine (Ring-0)
 * ============================================================================ */

#define INFO_INF2_MAGIC         UINT32_C(0x32464E49) /* "INF2" LE */
#define INFO_INF2_HEADER_BYTES  UINT32_C(16)         /* magic[4], flags[4], orig_bytes[8] */
#define INFO_INF2_BLOCK_HDR     UINT32_C(8)          /* raw_len[4], cmp_len[4] */
#define INFO_INF2_TRAILER_BYTES UINT32_C(8)          /* fnv1a_64[8] */
#define INFO_INF2_BLOCK_MAX     UINT32_C(1048576)    /* 1 MiB streaming block */

#define INFO_HWS_ORD2_SIZE      (UINT32_C(1) << 20U)
#define INFO_HWS_ORD3_SIZE      (UINT32_C(1) << 22U)
#define INFO_HWS_ORD4_SIZE      (UINT32_C(1) << 22U)
#define INFO_HWS_ORD5_SIZE      (UINT32_C(1) << 22U)
#define INFO_HWS_ORD7_SIZE      (UINT32_C(1) << 22U)
#define INFO_HWS_SPARSE_SIZE    (UINT32_C(1) << 21U)
#define INFO_HWS_WORD_SIZE      (UINT32_C(1) << 22U)
#define INFO_HWS_ICM_SIZE       (UINT32_C(1) << 22U)
#define INFO_HWS_RING_SIZE      (UINT32_C(1) << 24U)
#define INFO_HWS_MATCH_HT_SIZE  (UINT32_C(1) << 22U)
#define INFO_HWS_MIX_CTX        UINT32_C(1024)
#define INFO_HWS_NUM_EXPERTS    UINT32_C(14)
#define INFO_HWS_APM_CTX        UINT32_C(256)
#define INFO_HWS_APM_BINS       UINT32_C(33)

typedef struct {
    uint32_t ord0[256];
    uint32_t ord1[65536];
    uint32_t ord2[INFO_HWS_ORD2_SIZE];
    uint32_t ord3[INFO_HWS_ORD3_SIZE];
    uint32_t ord4[INFO_HWS_ORD4_SIZE];
    uint32_t ord5[INFO_HWS_ORD5_SIZE];
    uint32_t ord7[INFO_HWS_ORD7_SIZE];
    uint32_t sparse13[INFO_HWS_SPARSE_SIZE];
    uint32_t sparse24[INFO_HWS_SPARSE_SIZE];
    uint32_t word1[INFO_HWS_WORD_SIZE];
    uint32_t word2[INFO_HWS_WORD_SIZE];
    uint8_t icm_ctx[INFO_HWS_ICM_SIZE];
    uint16_t icm_map[256][16];
    uint8_t ring[INFO_HWS_RING_SIZE];
    uint32_t match_ht4[INFO_HWS_MATCH_HT_SIZE];
    uint32_t match_ht8[INFO_HWS_MATCH_HT_SIZE];
    int32_t mix_a[INFO_HWS_MIX_CTX][INFO_HWS_NUM_EXPERTS];
    int32_t mix_b[INFO_HWS_MIX_CTX][INFO_HWS_NUM_EXPERTS];
    uint16_t apm1[INFO_HWS_APM_CTX][INFO_HWS_APM_BINS];
    uint16_t apm2[INFO_HWS_APM_CTX][INFO_HWS_APM_BINS];
} info_hutter_ws_t;

typedef struct {
    uint8_t b1;
    uint8_t b2;
    uint8_t b3;
    uint8_t b4;
    uint8_t b5;
    uint8_t b6;
    uint8_t b7;
    uint8_t b8;
    uint32_t c0;
    uint32_t bit_pos;
    uint32_t word_h;
    uint32_t prev_word_h;
    uint32_t prev2_word_h;
    uint64_t total_bytes;
    uint64_t fnv64;

    uint32_t match_pos;
    uint32_t match_len;

    uint64_t bit_hist64;
    uint64_t bm_c;
    uint64_t bm_b;
    uint32_t bm_l;
    uint32_t bm_m;
    uint32_t bm_n;
    uint32_t bm_streak;

    uint8_t aff_a;
    uint8_t aff_c;
    uint8_t aff_pred_byte;
    uint32_t aff_streak;
    bool aff_valid;
    uint16_t aff16_a;
    uint16_t aff16_c;
    uint16_t aff16_pred_word;
    uint32_t aff16_streak;
    bool aff16_valid;

    uint8_t ca_rule_mask;
    uint8_t ca_known_mask;
    uint8_t ca_pred_byte;
    uint8_t ca_known_byte;
    uint32_t ca_streak;
    uint8_t ca32_rule_mask;
    uint8_t ca32_known_mask;
    uint32_t ca32_pred_word;
    uint32_t ca32_known_word;
    uint32_t ca32_streak;

    uint32_t h_ord2;
    uint32_t h_ord3;
    uint32_t h_ord4;
    uint32_t h_ord5;
    uint32_t h_ord7;
    uint32_t h_sparse13;
    uint32_t h_sparse24;
    uint32_t h_word1;
    uint32_t h_word2;

    uint32_t idx_ord2;
    uint32_t idx_ord3;
    uint32_t idx_ord4;
    uint32_t idx_ord5;
    uint32_t idx_ord7;
    uint32_t idx_sparse13;
    uint32_t idx_sparse24;
    uint32_t idx_word1;
    uint32_t idx_word2;

    uint16_t tag_ord2;
    uint16_t tag_ord3;
    uint16_t tag_ord4;
    uint16_t tag_ord5;
    uint16_t tag_ord7;
    uint16_t tag_sparse13;
    uint16_t tag_sparse24;
    uint16_t tag_word1;
    uint16_t tag_word2;

    uint32_t icm_idx;
    uint8_t icm_state;
    uint32_t icm_grp;

    int32_t logits[INFO_HWS_NUM_EXPERTS];
    uint32_t mix_ctx_a;
    uint32_t mix_ctx_b;
    uint32_t p_mix;
    uint32_t p_apm1;
    uint32_t apm1_ctx;
    uint32_t apm1_bin;
    uint32_t apm1_rem;
    uint32_t apm2_ctx;
    uint32_t apm2_bin;
    uint32_t apm2_rem;
    uint32_t apm_on;
    uint32_t last_alg_locked;
    uint32_t flags;
    uint64_t alg_hits;
    uint64_t match_hits;
} info_hutter_state_t;

void info_hutter_ws_reset(info_hutter_ws_t *ws);
void info_hutter_stream_begin(info_hutter_ws_t *ws, info_hutter_state_t *st, uint32_t flags);
size_t info_hutter_encode_block(info_hutter_ws_t *ws, info_hutter_state_t *st, const uint8_t *src,
                                size_t len, uint8_t *dst, size_t dst_cap);
size_t info_hutter_decode_block(info_hutter_ws_t *ws, info_hutter_state_t *st, const uint8_t *src,
                                size_t src_len, uint8_t *dst, size_t raw_len);
uint64_t info_hutter_stream_fnv64(const info_hutter_state_t *st);
void info_inf2_write_header(uint8_t dst[INFO_INF2_HEADER_BYTES], uint32_t flags,
                            uint64_t orig_bytes);
bool info_inf2_parse_header(const uint8_t src[INFO_INF2_HEADER_BYTES], uint32_t *out_flags,
                            uint64_t *out_orig_bytes);
void info_inf2_write_block_hdr(uint8_t dst[INFO_INF2_BLOCK_HDR], uint32_t raw_len,
                               uint32_t cmp_len);
void info_inf2_parse_block_hdr(const uint8_t src[INFO_INF2_BLOCK_HDR], uint32_t *out_raw_len,
                               uint32_t *out_cmp_len);
void info_put_u64_le_pub(uint8_t dst[8], uint64_t v);
uint64_t info_get_u64_le_pub(const uint8_t src[8]);

/* ============================================================================
 * Fast-MDL (3-context ord0/ord1/ord2) & Reversible Numeric/Timeseries MDL
 * ============================================================================ */

#define INFO_NUM_DELTA_MAGIC UINT32_C(0x32444E49) /* "IND2" LE */
#define INFO_NUM_DELTA_HDR   UINT32_C(16)         /* magic[4], flags[4], n_elems[8] */

typedef struct {
    uint64_t orig_bytes;
    uint64_t total_bits_q12;
    uint64_t payload_fnv;
} info_fast_mdl_t;

void info_eval_fast_mdl(info_codec_ws_t *ws, const uint8_t *src, size_t len, info_fast_mdl_t *out);

size_t info_numeric_delta_encode(const int64_t *vals, size_t n, uint8_t *dst, size_t dst_cap);
size_t info_numeric_delta_decode(const uint8_t *src, size_t src_len, int64_t *dst, size_t dst_cap);
void info_eval_numeric_mdl(info_codec_ws_t *ws, const int64_t *vals, size_t n, uint32_t fast_mode,
                           uint8_t *scratch, size_t scratch_cap, info_stream_eval_t *out);

/* ============================================================================
 * Domain-Agnostic Ring-0 MDL Change-Point Spec Distiller
 * ============================================================================ */

#define INFO_MDL_SPEC_MAX_EVENTS UINT32_C(64)

typedef struct {
    uint32_t idx;
    uint32_t regime;
    int64_t signal_q16;
    int64_t aux_q16;
} info_mdl_sample_t;

typedef struct {
    uint32_t start_idx;
    uint32_t end_idx;
    uint32_t count;
    uint32_t regime;
    int64_t peak_signal_q16;
    int64_t peak_aux_q16;
    uint64_t segment_bits_q12;
    uint64_t surprise_bits_q12;
} info_mdl_event_t;

typedef struct {
    uint32_t raw_samples;
    uint32_t num_events;
    uint32_t regime_switches;
    uint32_t novel_residual;
    uint64_t raw_bits_q12;
    uint64_t distilled_bits_q12;
    int64_t mdl_gain_bits_q12;
    uint64_t residual_bits_q12;
    uint64_t spec_merkle;
    info_mdl_event_t events[INFO_MDL_SPEC_MAX_EVENTS];
} info_mdl_spec_t;

void info_distill_mdl_spec(const info_mdl_sample_t *samples, uint32_t count,
                           uint64_t switch_penalty_q12, uint64_t novel_thresh_q12,
                           info_mdl_spec_t *out);

#ifdef __cplusplus
}
#endif

#endif /* INFO_H */
