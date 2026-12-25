/* SPDX-License-Identifier: MIT */
#include "info.h"
#include "info_superpos_ring0.h"
#include "info_wasm_abi.h"

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>

#define ORACLE_MAX_RAW  16384U
#define ORACLE_MAX_CMP  (ORACLE_MAX_RAW + 4096U)
#define ORACLE_MAX_SAMP 1024U

static info_codec_ws_t g_ws;
static info_hutter_ws_t g_hutter_ws;
static info_hutter_state_t g_hutter_st;
static uint8_t g_raw[ORACLE_MAX_RAW];
static uint8_t g_cmp[ORACLE_MAX_CMP];
static uint8_t g_dec[ORACLE_MAX_RAW];
static int16_t g_s_in[ORACLE_MAX_SAMP];
static int16_t g_s_out[ORACLE_MAX_SAMP];

static int check(bool cond, const char *msg) {
    if (!cond) {
        fprintf(stderr, "INFO_ORACLE_FAIL: %s\n", msg);
        return 1;
    }
    return 0;
}

static uint64_t xorshift64(uint64_t x) {
    x ^= (x << 13U);
    x ^= (x >> 7U);
    x ^= (x << 17U);
    return x;
}

static int test_inf1_oracle(void) {
    /* 1. Edge lengths + structured text + algorithmic LFSR-23 + pseudorandom */
    static const size_t k_edge_lens[6] = {0U, 1U, 2U, 3U, 19U, 257U};
    for (size_t li = 0U; li < 6U; li++) {
        size_t n = k_edge_lens[li];
        for (size_t i = 0U; i < n; i++) {
            g_raw[i] = (uint8_t)(((i * 37U + 11U) ^ (i >> 2U)) & UINT32_C(0xFF));
        }
        size_t cl = info_compress(&g_ws, g_raw, n, g_cmp, sizeof(g_cmp), INFO_CODEC_FLAG_ALG);
        size_t dl = info_decompress(&g_ws, g_cmp, cl, g_dec, sizeof(g_dec));
        if (check(cl >= INFO_INF1_HEADER_BYTES && dl == n &&
                      (n == 0U || memcmp(g_raw, g_dec, n) == 0),
                  "INF1 edge-length roundtrip")) {
            return 1;
        }
        /* Reject bad magic */
        g_cmp[0] ^= UINT8_C(0xFF);
        if (check(info_decompress(&g_ws, g_cmp, cl, g_dec, sizeof(g_dec)) == SIZE_MAX,
                  "INF1 reject bad magic")) {
            return 1;
        }
        g_cmp[0] ^= UINT8_C(0xFF);

        /* Reject truncated header or truncated payload */
        if (check(info_decompress(&g_ws, g_cmp, INFO_INF1_HEADER_BYTES - 1U, g_dec,
                                  sizeof(g_dec)) == SIZE_MAX,
                  "INF1 reject truncated header")) {
            return 1;
        }
        if (n > 0U) {
            /* Reject FNV-32 checksum tamper */
            g_cmp[12] ^= UINT8_C(0x01);
            if (check(info_decompress(&g_ws, g_cmp, cl, g_dec, sizeof(g_dec)) == SIZE_MAX,
                      "INF1 reject FNV tamper")) {
                return 1;
            }
            g_cmp[12] ^= UINT8_C(0x01);

            /* Reject payload bitflip in active arithmetic-coded stream */
            if (cl > INFO_INF1_HEADER_BYTES) {
                g_cmp[INFO_INF1_HEADER_BYTES] ^= UINT8_C(0x80);
                if (check(info_decompress(&g_ws, g_cmp, cl, g_dec, sizeof(g_dec)) == SIZE_MAX,
                          "INF1 reject payload tamper")) {
                    return 1;
                }
                g_cmp[INFO_INF1_HEADER_BYTES] ^= UINT8_C(0x80);
            }

            /* Reject insufficient output capacity */
            if (check(info_decompress(&g_ws, g_cmp, cl, g_dec, n - 1U) == SIZE_MAX,
                      "INF1 reject short dst_cap")) {
                return 1;
            }
        }
    }

    /* 2. Structured text compresses cleanly & roundtrips */
    static const char k_phrase[] =
        "INFO Ring-0 Pure-GPR Hutter context-mixing oracle verification payload.\n";
    size_t plen = strlen(k_phrase);
    size_t n_txt = 0U;
    while (n_txt + plen <= 4096U) {
        memcpy(g_raw + n_txt, k_phrase, plen);
        n_txt += plen;
    }
    size_t cl_txt = info_compress(&g_ws, g_raw, n_txt, g_cmp, sizeof(g_cmp), INFO_CODEC_FLAG_ALG);
    size_t dl_txt = info_decompress(&g_ws, g_cmp, cl_txt, g_dec, sizeof(g_dec));
    if (check(cl_txt >= INFO_INF1_HEADER_BYTES && cl_txt * 4U < n_txt && dl_txt == n_txt &&
                  memcmp(g_raw, g_dec, n_txt) == 0,
              "INF1 structured text compression & roundtrip")) {
        return 1;
    }

    /* 3. LFSR-23 algorithmic law induction compresses < 0.2 bpb & roundtrips */
    info_gen_lfsr23_stream(UINT32_C(0x5ACE1), g_raw, 4096U);
    size_t cl_alg = info_compress(&g_ws, g_raw, 4096U, g_cmp, sizeof(g_cmp), INFO_CODEC_FLAG_ALG);
    size_t dl_alg = info_decompress(&g_ws, g_cmp, cl_alg, g_dec, sizeof(g_dec));
    if (check(cl_alg >= INFO_INF1_HEADER_BYTES && cl_alg < 128U && dl_alg == 4096U &&
                  memcmp(g_raw, g_dec, 4096U) == 0,
              "INF1 LFSR-23 algebraic induction roundtrip")) {
        return 1;
    }

    /* 4. Pseudorandom stream roundtrip + truncation rejection */
    uint64_t xr = UINT64_C(0x9E3779B97F4A7C15);
    for (size_t i = 0U; i < 2048U; i++) {
        xr = xorshift64(xr);
        g_raw[i] = (uint8_t)(xr & UINT64_C(0xFF));
    }
    size_t cl_rnd = info_compress(&g_ws, g_raw, 2048U, g_cmp, sizeof(g_cmp), INFO_CODEC_FLAG_ALG);
    size_t dl_rnd = info_decompress(&g_ws, g_cmp, cl_rnd, g_dec, sizeof(g_dec));
    if (check(cl_rnd > INFO_INF1_HEADER_BYTES && dl_rnd == 2048U &&
                  memcmp(g_raw, g_dec, 2048U) == 0,
              "INF1 pseudorandom roundtrip")) {
        return 1;
    }
    if (check(info_decompress(&g_ws, g_cmp, cl_rnd - 8U, g_dec, sizeof(g_dec)) == SIZE_MAX,
              "INF1 reject truncated random stream")) {
        return 1;
    }
    printf("  [PASS] O1 INF1 roundtrip + tamper/truncation/magic rejection\n");
    return 0;
}

static int test_inf2_oracle(void) {
    static const char k_blk[] =
        "INF2 continuous streaming context-mixing multi-block verification oracle.\n";
    const size_t total_len = 6144U;
    size_t plen = strlen(k_blk);
    size_t pos = 0U;
    while (pos < 4096U) {
        size_t chunk = (4096U - pos < plen) ? (4096U - pos) : plen;
        memcpy(g_raw + pos, k_blk, chunk);
        pos += chunk;
    }
    info_gen_lfsr23_stream(UINT32_C(0x13579), g_raw + 4096U, 2048U);

    /* Header roundtrip & bad-magic rejection */
    uint8_t hdr[INFO_INF2_HEADER_BYTES];
    uint32_t p_flags = 0U;
    uint64_t p_orig = 0ULL;
    info_inf2_write_header(hdr, INFO_CODEC_FLAG_ALG, (uint64_t)total_len);
    if (check(info_inf2_parse_header(hdr, &p_flags, &p_orig) && p_flags == INFO_CODEC_FLAG_ALG &&
                  p_orig == (uint64_t)total_len,
              "INF2 header write/parse")) {
        return 1;
    }
    hdr[3] ^= UINT8_C(0x01);
    if (check(!info_inf2_parse_header(hdr, &p_flags, &p_orig), "INF2 reject bad header magic")) {
        return 1;
    }

    /* Multi-block continuous stream encode/decode + FNV64 trailer verification */
    static const size_t k_blks[3] = {2048U, 2048U, 2048U};
    size_t cmp_lens[3] = {0U, 0U, 0U};
    size_t raw_off = 0U;
    size_t cmp_off = 0U;
    info_hutter_stream_begin(&g_hutter_ws, &g_hutter_st, INFO_CODEC_FLAG_ALG);
    for (uint32_t b = 0U; b < 3U; b++) {
        size_t cl = info_hutter_encode_block(&g_hutter_ws, &g_hutter_st, g_raw + raw_off, k_blks[b],
                                             g_cmp + cmp_off, sizeof(g_cmp) - cmp_off);
        if (check(cl > 0U, "INF2 encode block")) {
            return 1;
        }
        cmp_lens[b] = cl;
        raw_off += k_blks[b];
        cmp_off += cl;
    }
    uint64_t fnv_enc = info_hutter_stream_fnv64(&g_hutter_st);
    if (check(cmp_off < 600U && g_hutter_st.total_bytes == (uint64_t)total_len,
              "INF2 multi-block compression & byte accounting")) {
        return 1;
    }

    /* Block header write/parse */
    uint8_t bhdr[INFO_INF2_BLOCK_HDR];
    uint32_t br = 0U;
    uint32_t bc = 0U;
    info_inf2_write_block_hdr(bhdr, (uint32_t)k_blks[0], (uint32_t)cmp_lens[0]);
    info_inf2_parse_block_hdr(bhdr, &br, &bc);
    if (check(br == (uint32_t)k_blks[0] && bc == (uint32_t)cmp_lens[0],
              "INF2 block hdr roundtrip")) {
        return 1;
    }

    /* Exact decode roundtrip */
    info_hutter_stream_begin(&g_hutter_ws, &g_hutter_st, INFO_CODEC_FLAG_ALG);
    raw_off = 0U;
    cmp_off = 0U;
    for (uint32_t b = 0U; b < 3U; b++) {
        size_t dl = info_hutter_decode_block(&g_hutter_ws, &g_hutter_st, g_cmp + cmp_off,
                                             cmp_lens[b], g_dec + raw_off, k_blks[b]);
        if (check(dl == k_blks[b], "INF2 decode block")) {
            return 1;
        }
        raw_off += k_blks[b];
        cmp_off += cmp_lens[b];
    }
    if (check(info_hutter_stream_fnv64(&g_hutter_st) == fnv_enc &&
                  memcmp(g_raw, g_dec, total_len) == 0,
              "INF2 multi-block bit-exact roundtrip & FNV64 trailer")) {
        return 1;
    }

    /* Tampering a payload byte must change the decoded stream FNV64 trailer */
    g_cmp[cmp_lens[0] / 2U] ^= UINT8_C(0x40);
    info_hutter_stream_begin(&g_hutter_ws, &g_hutter_st, INFO_CODEC_FLAG_ALG);
    raw_off = 0U;
    cmp_off = 0U;
    for (uint32_t b = 0U; b < 3U; b++) {
        (void)info_hutter_decode_block(&g_hutter_ws, &g_hutter_st, g_cmp + cmp_off, cmp_lens[b],
                                       g_dec + raw_off, k_blks[b]);
        raw_off += k_blks[b];
        cmp_off += cmp_lens[b];
    }
    if (check(info_hutter_stream_fnv64(&g_hutter_st) != fnv_enc,
              "INF2 payload tamper breaks FNV64 trailer")) {
        return 1;
    }

    printf("  [PASS] O2 INF2 streaming roundtrip + bad-magic/tamper detection\n");
    return 0;
}

static int test_superpos_oracle(void) {
    /* 1. ISP1 dual-basis roundtrip on Walsh-sparse signal + tamper/truncation/magic rejection */
    const size_t n_samp = 512U;
    for (size_t b = 0U; b < n_samp; b += INFO_ISP1_BLOCK_N) {
        for (size_t i = 0U; i < INFO_ISP1_BLOCK_N; i++) {
            /* Single Walsh basis vector (constant + alternating sign) */
            int32_t v = ((i & 1U) == 0U) ? 1200 : -1200;
            g_s_in[b + i] = (int16_t)v;
        }
    }
    info_dualbasis_stats_t db_st;
    memset(&db_st, 0, sizeof(db_st));
    size_t cl_isp = info_dualbasis_encode(g_s_in, n_samp, g_cmp, sizeof(g_cmp), &db_st);
    size_t dl_isp = info_dualbasis_decode(g_cmp, cl_isp, g_s_out, ORACLE_MAX_SAMP);
    if (check(cl_isp >= INFO_ISP1_HEADER_BYTES && cl_isp < n_samp && dl_isp == n_samp &&
                  db_st.blocks_walsh > 0U && memcmp(g_s_in, g_s_out, n_samp * sizeof(int16_t)) == 0,
              "ISP1 Walsh-sparse roundtrip & basis selection")) {
        return 1;
    }

    /* ISP1 bad magic, reserved-field tamper, truncation, and payload tamper rejection */
    g_cmp[0] ^= UINT8_C(0xFF);
    if (check(info_dualbasis_decode(g_cmp, cl_isp, g_s_out, ORACLE_MAX_SAMP) == 0U,
              "ISP1 reject bad magic")) {
        return 1;
    }
    g_cmp[0] ^= UINT8_C(0xFF);
    g_cmp[4] ^= UINT8_C(0x01);
    if (check(info_dualbasis_decode(g_cmp, cl_isp, g_s_out, ORACLE_MAX_SAMP) == 0U,
              "ISP1 reject nonzero reserved field")) {
        return 1;
    }
    g_cmp[4] ^= UINT8_C(0x01);
    if (check(info_dualbasis_decode(g_cmp, INFO_ISP1_HEADER_BYTES - 1U, g_s_out, ORACLE_MAX_SAMP) ==
                      0U &&
                  info_dualbasis_decode(g_cmp, cl_isp - 1U, g_s_out, ORACLE_MAX_SAMP) == 0U,
              "ISP1 reject truncated stream")) {
        return 1;
    }
    g_cmp[cl_isp - 1U] ^= UINT8_C(0x01);
    if (check(info_dualbasis_decode(g_cmp, cl_isp, g_s_out, ORACLE_MAX_SAMP) == 0U ||
                  memcmp(g_s_in, g_s_out, n_samp * sizeof(int16_t)) != 0,
              "ISP1 payload tamper rejected or detected")) {
        return 1;
    }
    g_cmp[cl_isp - 1U] ^= UINT8_C(0x01);
    /* Short output buffer rejected */
    if (check(info_dualbasis_decode(g_cmp, cl_isp, g_s_out, n_samp - 1U) == 0U,
              "ISP1 reject short output buffer")) {
        return 1;
    }

    /* 2. ISP1 random noise lossless roundtrip */
    uint64_t xr = UINT64_C(0xCAFEBABE12345678);
    for (size_t i = 0U; i < n_samp; i++) {
        xr = xorshift64(xr);
        g_s_in[i] = (int16_t)(uint16_t)(xr & UINT64_C(0xFFFF));
    }
    size_t cl_rnd = info_dualbasis_encode(g_s_in, n_samp, g_cmp, sizeof(g_cmp), &db_st);
    size_t dl_rnd = info_dualbasis_decode(g_cmp, cl_rnd, g_s_out, ORACLE_MAX_SAMP);
    if (check(cl_rnd >= INFO_ISP1_HEADER_BYTES && dl_rnd == n_samp &&
                  memcmp(g_s_in, g_s_out, n_samp * sizeof(int16_t)) == 0,
              "ISP1 random noise lossless roundtrip")) {
        return 1;
    }

    /* 3. ISC1 seeded FWHT-OMP codebook roundtrip + monotone energy + bad-magic/truncation rejection
     */
    for (size_t b = 0U; b < n_samp; b += INFO_ISC1_BLOCK_N) {
        for (size_t i = 0U; i < INFO_ISC1_BLOCK_N; i++) {
            int32_t w1 = ((i & 2U) == 0U) ? 800 : -800;
            int32_t w2 = ((i & 4U) == 0U) ? 400 : -400;
            g_s_in[b + i] = (int16_t)(w1 + w2);
        }
    }
    info_codebook_stats_t cb_st;
    memset(&cb_st, 0, sizeof(cb_st));
    size_t cl_isc = info_codebook_encode(g_s_in, n_samp, UINT64_C(0x5EED1234), 4U, 3U, g_cmp,
                                         sizeof(g_cmp), &cb_st);
    size_t dl_isc = info_codebook_decode(g_cmp, cl_isc, g_s_out, ORACLE_MAX_SAMP);
    if (check(cl_isc >= INFO_ISC1_HEADER_BYTES && dl_isc == n_samp && cb_st.energy_monotone_ok &&
                  cb_st.resid_energy_l2 < cb_st.raw_energy_l2 && cb_st.active_stages > 0U,
              "ISC1 codebook encode/decode + monotone energy decay")) {
        return 1;
    }
    /* Deterministic re-decode produces identical output */
    int16_t second_dec[ORACLE_MAX_SAMP];
    size_t dl_isc2 = info_codebook_decode(g_cmp, cl_isc, second_dec, ORACLE_MAX_SAMP);
    if (check(dl_isc2 == n_samp && memcmp(g_s_out, second_dec, n_samp * sizeof(int16_t)) == 0,
              "ISC1 deterministic decode")) {
        return 1;
    }
    /* ISC1 bad magic, reserved-field tamper, truncation, and short dst_cap rejection */
    g_cmp[0] ^= UINT8_C(0xFF);
    if (check(info_codebook_decode(g_cmp, cl_isc, g_s_out, ORACLE_MAX_SAMP) == 0U,
              "ISC1 reject bad magic")) {
        return 1;
    }
    g_cmp[0] ^= UINT8_C(0xFF);
    g_cmp[18] ^= UINT8_C(0x01);
    if (check(info_codebook_decode(g_cmp, cl_isc, g_s_out, ORACLE_MAX_SAMP) == 0U,
              "ISC1 reject nonzero reserved byte")) {
        return 1;
    }
    g_cmp[18] ^= UINT8_C(0x01);
    if (check(info_codebook_decode(g_cmp, INFO_ISC1_HEADER_BYTES - 1U, g_s_out, ORACLE_MAX_SAMP) ==
                      0U &&
                  info_codebook_decode(g_cmp, cl_isc - 1U, g_s_out, ORACLE_MAX_SAMP) == 0U &&
                  info_codebook_decode(g_cmp, cl_isc, g_s_out, n_samp - 1U) == 0U,
              "ISC1 reject truncation & short dst_cap")) {
        return 1;
    }

    printf("  [PASS] O3 ISP1/ISC1 superposition roundtrip + tamper/truncation/magic rejection\n");
    return 0;
}

static int test_wasm_abi_oracle(void) {
    uint64_t recomposed =
        ((uint64_t)INFO_WASM_ABI_HASH_HI << 32U) | (uint64_t)INFO_WASM_ABI_HASH_LO;
    if (check(sizeof(info_eval_result_t) == 32U && INFO_EVAL_RESULT_SIZE == 32U &&
                  offsetof(info_eval_result_t, cur_bits_q12) == 0U &&
                  offsetof(info_eval_result_t, cond_bits_q12) == 8U &&
                  offsetof(info_eval_result_t, max_surprise_q12) == 16U &&
                  offsetof(info_eval_result_t, alg_hits) == 24U &&
                  offsetof(info_eval_result_t, match_hits) == 28U &&
                  INFO_WASM_ABI_HASH != UINT64_C(0) && recomposed == INFO_WASM_ABI_HASH,
              "INFO_WASM_ABI layout & 64-bit hash split sanity")) {
        return 1;
    }
    printf("  [PASS] O4 INFO_WASM_ABI layout (32B, hash=0x%016llX)\n",
           (unsigned long long)INFO_WASM_ABI_HASH);
    return 0;
}

static int test_sroute_vm_and_lift_oracle(void) {
    /* A. Multi-hop zero-BLR superposed routed VM execution
     * Single-slot erasure recovers exact integers via nearest-rounding whenever
     * |slot[e].re|, |slot[e].im| < N/2 = 32. */
    info_sframe_t sf;
    info_sframe_t sf_e;
    if (check(info_sframe_init(&sf, 6U) && info_sroute_bind(&sf, 0U, 9U, 10) &&
                  info_sroute_bind(&sf, 9U, 2U, 7) && info_sroute_bind(&sf, 2U, 11U, -5) &&
                  info_sroute_bind(&sf, 11U, 11U, 9),
              "sroute_vm init & bind")) {
        return 1;
    }
    sf_e = sf;
    info_sroute_vm_state_t st_clean;
    if (check(info_sroute_vm_run(&sf, 0U, 8U, false, &st_clean) && st_clean.halted &&
                  st_clean.steps == 4U && st_clean.terminal_key == 11U && st_clean.reg[0] == 16 &&
                  st_clean.reg[1] == 10 && st_clean.reg[2] == 5 && st_clean.reg[3] == 0,
              "sroute_vm clean execution trace")) {
        return 1;
    }

    /* B. Single-slot erasure fault tolerance preserves 100% identical VM state */
    info_sroute_vm_state_t st_erased;
    if (check(info_sframe_erase_slot(&sf_e, 19U) &&
                  info_sroute_vm_run(&sf_e, 0U, 8U, true, &st_erased) && st_erased.halted &&
                  st_erased.steps == st_clean.steps &&
                  st_erased.terminal_key == st_clean.terminal_key,
              "sroute_vm erased run completes")) {
        return 1;
    }
    for (int r = 0; r < 8; ++r) {
        if (check(st_erased.reg[r] == st_clean.reg[r], "sroute_vm erased reg bit-exact")) {
            return 1;
        }
    }

    /* C. Pure additive hot-patch reroutes live graph from node 2 -> 19 (instead of 11) */
    info_sframe_t sf_p = sf;
    info_sroute_vm_state_t st_patch;
    if (check(info_sroute_patch_add(&sf_p, 2U, 8, 5) && info_sroute_bind(&sf_p, 19U, 19U, -11) &&
                  info_sroute_vm_run(&sf_p, 0U, 8U, false, &st_patch) && st_patch.halted &&
                  st_patch.terminal_key == 19U && st_patch.reg[2] == 10 && st_patch.reg[0] == -4 &&
                  st_patch.reg[1] == 10,
              "sroute_vm additive hot-patch reroute")) {
        return 1;
    }

    /* D. Exact-invertible 3-shear integer lifting Givens roundtrip */
    int32_t orig[16];
    int32_t work[16];
    for (int i = 0; i < 16; ++i) {
        orig[i] = (int32_t)((i * 137) - 900);
        work[i] = orig[i];
    }
    const info_lift_op_t ops[4] = {
        {0U, 1U, -819, 1575},
        {2U, 5U, 1200, -2100},
        {1U, 7U, -500, 980},
        {3U, 15U, 1696, -2896},
    };
    if (check(info_lift_apply_fwd(work, 16U, ops, 4U) && info_lift_apply_inv(work, 16U, ops, 4U),
              "info_lift_apply fwd/inv")) {
        return 1;
    }
    for (int i = 0; i < 16; ++i) {
        if (check(work[i] == orig[i], "info_lift exact lossless roundtrip")) {
            return 1;
        }
    }

    printf("  [PASS] O5 sroute_vm (zero-BLR + erasure + additive patch) & lift_givens roundtrip\n");
    return 0;
}

/* ---- O6: Deterministic Unfolding-Inversion Acceptance Test ---- */

static uint32_t floor_log2_u32(uint32_t x) {
    uint32_t r = 0U;
    while (x > 1U) {
        x >>= 1U;
        r++;
    }
    return r;
}

/* Exact 2D Z-buffer renderer: 4x4 viewport (16 pixels), objects sorted by depth.
 * Smaller depth wins; visible pixel stores (color_bit + 1) in 2 bits per pixel. */
static uint64_t render_zbuf_sig(uint32_t scene_mask, uint32_t n_objs, const uint8_t *obj_px,
                                const uint8_t *obj_z) {
    uint8_t best_z[16];
    uint8_t color[16];
    for (uint32_t p = 0U; p < 16U; p++) {
        best_z[p] = 255U;
        color[p] = 0U;
    }
    for (uint32_t i = 0U; i < n_objs; i++) {
        uint8_t p = obj_px[i];
        uint8_t z = obj_z[i];
        if (z < best_z[p]) {
            best_z[p] = z;
            uint32_t bit = (scene_mask >> i) & 1U;
            color[p] = (uint8_t)(bit + 1U);
        }
    }
    uint64_t sig = 0ULL;
    for (uint32_t p = 0U; p < 16U; p++) {
        sig |= ((uint64_t)color[p] << (p * 2U));
    }
    return sig;
}

typedef struct {
    uint32_t distinct_imgs;
    uint32_t max_fiber;
    uint32_t ambig_bits;
} zbuf_stats_t;

static zbuf_stats_t measure_zbuf_ambiguity(uint32_t n_objs, uint32_t n_visible) {
    static uint64_t sig_table[256];
    static uint32_t fib_count[256];
    uint8_t obj_px[8];
    uint8_t obj_z[8];
    for (uint32_t i = 0U; i < n_objs; i++) {
        if (i < n_visible) {
            obj_px[i] = (uint8_t)i;
            obj_z[i] = 1U;
        } else {
            /* Occluded behind pixel 0 at strictly deeper Z. */
            obj_px[i] = 0U;
            obj_z[i] = (uint8_t)(i - n_visible + 2U);
        }
    }
    uint32_t total = 1U << n_objs;
    uint32_t n_dist = 0U;
    uint32_t max_fib = 0U;
    for (uint32_t s = 0U; s < total; s++) {
        uint64_t sig = render_zbuf_sig(s, n_objs, obj_px, obj_z);
        uint32_t found = n_dist;
        for (uint32_t k = 0U; k < n_dist; k++) {
            if (sig_table[k] == sig) {
                found = k;
                break;
            }
        }
        if (found == n_dist) {
            sig_table[n_dist] = sig;
            fib_count[n_dist] = 1U;
            n_dist++;
        } else {
            fib_count[found]++;
        }
        if (fib_count[found] > max_fib) {
            max_fib = fib_count[found];
        }
    }
    zbuf_stats_t st = {n_dist, max_fib, floor_log2_u32(max_fib)};
    return st;
}

static uint32_t int_dist_abs(int32_t a, int32_t b) {
    int64_t diff = (int64_t)a - (int64_t)b;
    return (uint32_t)(diff < 0 ? -diff : diff);
}

/* Minimal deterministic DPLL-style CNF solver with unit propagation.
 * Literals: positive (v + 1) means x[v] == true; negative -(v + 1) means x[v] == false. */
#define O6_MAX_VARS    32U
#define O6_MAX_CLAUSES 128U
#define O6_MAX_LITS    6U

typedef struct {
    int8_t lits[O6_MAX_LITS];
    uint8_t len;
} o6_clause_t;

typedef struct {
    uint32_t n_vars;
    uint32_t n_clauses;
    o6_clause_t clauses[O6_MAX_CLAUSES];
} o6_cnf_t;

typedef struct {
    uint64_t decisions;
    uint64_t backtracks;
    uint32_t solutions;
    bool enumerate_all;
    uint32_t max_solutions;
} o6_solver_stats_t;

static bool o6_unit_propagate(const o6_cnf_t *cnf, int8_t *assign, uint32_t *trail,
                              uint32_t *trail_len) {
    bool changed = true;
    while (changed) {
        changed = false;
        for (uint32_t ci = 0U; ci < cnf->n_clauses; ci++) {
            const o6_clause_t *cl = &cnf->clauses[ci];
            bool sat = false;
            uint32_t unassigned = 0U;
            int8_t last_lit = 0;
            for (uint32_t li = 0U; li < cl->len; li++) {
                int8_t lit = cl->lits[li];
                uint32_t v = (uint32_t)(lit < 0 ? -lit : lit) - 1U;
                int8_t want = (lit > 0) ? 1 : 0;
                if (assign[v] == want) {
                    sat = true;
                    break;
                }
                if (assign[v] == -1) {
                    unassigned++;
                    last_lit = lit;
                }
            }
            if (sat) {
                continue;
            }
            if (unassigned == 0U) {
                return false;
            }
            if (unassigned == 1U) {
                uint32_t v = (uint32_t)(last_lit < 0 ? -last_lit : last_lit) - 1U;
                assign[v] = (last_lit > 0) ? 1 : 0;
                trail[*trail_len] = v;
                (*trail_len)++;
                changed = true;
            }
        }
    }
    return true;
}

static bool o6_dpll_rec(const o6_cnf_t *cnf, int8_t *assign, uint32_t *trail, uint32_t *trail_len,
                        o6_solver_stats_t *st) {
    uint32_t save = *trail_len;
    if (!o6_unit_propagate(cnf, assign, trail, trail_len)) {
        while (*trail_len > save) {
            (*trail_len)--;
            assign[trail[*trail_len]] = -1;
        }
        st->backtracks++;
        return false;
    }

    uint32_t pick = cnf->n_vars;
    for (uint32_t v = 0U; v < cnf->n_vars; v++) {
        if (assign[v] == -1) {
            pick = v;
            break;
        }
    }
    if (pick == cnf->n_vars) {
        st->solutions++;
        bool stop = (!st->enumerate_all) || (st->solutions >= st->max_solutions);
        if (!stop) {
            while (*trail_len > save) {
                (*trail_len)--;
                assign[trail[*trail_len]] = -1;
            }
        }
        return stop;
    }

    st->decisions++;
    for (int8_t val = 0; val <= 1; val++) {
        uint32_t branch_save = *trail_len;
        assign[pick] = val;
        trail[*trail_len] = pick;
        (*trail_len)++;
        if (o6_dpll_rec(cnf, assign, trail, trail_len, st)) {
            return true;
        }
        while (*trail_len > branch_save) {
            (*trail_len)--;
            assign[trail[*trail_len]] = -1;
        }
    }

    while (*trail_len > save) {
        (*trail_len)--;
        assign[trail[*trail_len]] = -1;
    }
    return false;
}

static void o6_solve_cnf(const o6_cnf_t *cnf, bool enumerate_all, uint32_t max_solutions,
                         o6_solver_stats_t *st) {
    int8_t assign[O6_MAX_VARS];
    uint32_t trail[O6_MAX_VARS];
    uint32_t trail_len = 0U;
    for (uint32_t v = 0U; v < cnf->n_vars; v++) {
        assign[v] = -1;
    }
    st->decisions = 0ULL;
    st->backtracks = 0ULL;
    st->solutions = 0U;
    st->enumerate_all = enumerate_all;
    st->max_solutions = max_solutions;
    (void)o6_dpll_rec(cnf, assign, trail, &trail_len, st);
}

static void o6_add_clause1(o6_cnf_t *cnf, int8_t a) {
    o6_clause_t *cl = &cnf->clauses[cnf->n_clauses++];
    cl->lits[0] = a;
    cl->len = 1U;
}

static void o6_add_clause2(o6_cnf_t *cnf, int8_t a, int8_t b) {
    o6_clause_t *cl = &cnf->clauses[cnf->n_clauses++];
    cl->lits[0] = a;
    cl->lits[1] = b;
    cl->len = 2U;
}

/* Acyclic stratified negation chain (anchored at x[0] = 0):
 * x[i+1] = !x[i] encoded as (x[i] v x[i+1]) & (!x[i] v !x[i+1]). */
static void o6_build_stratified(o6_cnf_t *cnf, uint32_t n_vars, bool anchor) {
    cnf->n_vars = n_vars;
    cnf->n_clauses = 0U;
    if (anchor) {
        o6_add_clause1(cnf, -1);
    }
    for (uint32_t i = 0U; i + 1U < n_vars; i++) {
        int8_t a = (int8_t)(i + 1U);
        int8_t b = (int8_t)(i + 2U);
        o6_add_clause2(cnf, a, b);
        o6_add_clause2(cnf, (int8_t)(-a), (int8_t)(-b));
    }
}

/* Cyclic negation ring: stratified chain + closing back-edge x[0] = !x[n-1]. */
static void o6_build_neg_cycle(o6_cnf_t *cnf, uint32_t n_vars) {
    o6_build_stratified(cnf, n_vars, false);
    int8_t a = (int8_t)n_vars;
    int8_t b = 1;
    o6_add_clause2(cnf, a, b);
    o6_add_clause2(cnf, (int8_t)(-a), (int8_t)(-b));
}

/* Cyclic mutual-exclusion cross-referenced clauses: PHP(holes+1, holes).
 * Every pigeon must occupy at least one hole; every hole cross-references all
 * pairs of pigeons (unstratified cyclic coupling). */
static void o6_build_cyclic_php(o6_cnf_t *cnf, uint32_t holes) {
    uint32_t pigeons = holes + 1U;
    cnf->n_vars = pigeons * holes;
    cnf->n_clauses = 0U;
    for (uint32_t p = 0U; p < pigeons; p++) {
        o6_clause_t *cl = &cnf->clauses[cnf->n_clauses++];
        cl->len = (uint8_t)holes;
        for (uint32_t h = 0U; h < holes; h++) {
            cl->lits[h] = (int8_t)(p * holes + h + 1U);
        }
    }
    for (uint32_t h = 0U; h < holes; h++) {
        for (uint32_t p1 = 0U; p1 < pigeons; p1++) {
            for (uint32_t p2 = p1 + 1U; p2 < pigeons; p2++) {
                int8_t a = (int8_t)-(int32_t)(p1 * holes + h + 1U);
                int8_t b = (int8_t)-(int32_t)(p2 * holes + h + 1U);
                o6_add_clause2(cnf, a, b);
            }
        }
    }
}

static int test_unfolding_inversion_oracle(void) {
    /* (i) 2D Z-buffer occlusion vs disjoint spatial layout ambiguity bits (K=8 objects) */
    zbuf_stats_t s_disj = measure_zbuf_ambiguity(8U, 8U);
    zbuf_stats_t s_occ3 = measure_zbuf_ambiguity(8U, 5U);
    zbuf_stats_t s_occ6 = measure_zbuf_ambiguity(8U, 2U);
    zbuf_stats_t s_occ7 = measure_zbuf_ambiguity(8U, 1U);
    if (check(s_disj.distinct_imgs == 256U && s_disj.max_fiber == 1U && s_disj.ambig_bits == 0U &&
                  s_occ3.distinct_imgs == 32U && s_occ3.max_fiber == 8U &&
                  s_occ3.ambig_bits == 3U && s_occ6.distinct_imgs == 4U &&
                  s_occ6.max_fiber == 64U && s_occ6.ambig_bits == 6U &&
                  s_occ7.distinct_imgs == 2U && s_occ7.max_fiber == 128U &&
                  s_occ7.ambig_bits == 7U && s_disj.ambig_bits < s_occ3.ambig_bits &&
                  s_occ3.ambig_bits < s_occ6.ambig_bits && s_occ6.ambig_bits < s_occ7.ambig_bits,
              "O6 Z-buffer occlusion strictly increases ambiguity bits vs disjoint layout")) {
        return 1;
    }

    /* Rate-distortion drift-brittleness check: zero-slack vs slack=2, margin=5 */
    static const int32_t k_targets[4] = {0, 5, 10, 15};
    const uint32_t eps = 2U;
    for (uint32_t ti = 0U; ti < 4U; ti++) {
        for (int32_t d = -2; d <= 2; d++) {
            int32_t obs = k_targets[ti] + d;
            bool exact_hit = (obs == k_targets[ti]);
            bool slack_hit = (int_dist_abs(obs, k_targets[ti]) <= eps);
            if (check(slack_hit && (d == 0 ? exact_hit : !exact_hit),
                      "O6 zero-slack rejects nonzero drift while slack=2 accepts")) {
                return 1;
            }
            for (uint32_t tj = 0U; tj < 4U; tj++) {
                if (tj != ti && check(int_dist_abs(obs, k_targets[tj]) > eps,
                                      "O6 margin=5 preserves unique classification under drift")) {
                    return 1;
                }
            }
        }
        if (check(int_dist_abs(k_targets[ti] + 3, k_targets[ti]) > eps,
                  "O6 slack=2 threshold is sharp at |drift|=3")) {
            return 1;
        }
    }
    /* Overlapping targets (gap=2 <= 2*eps) confuse slack=2 matcher */
    if (check(int_dist_abs(2, 0) <= eps && int_dist_abs(2, 2) <= eps,
              "O6 compressed spacing<=2*eps induces slack confusion")) {
        return 1;
    }

    /* (ii) Cyclic cross-referenced clauses vs acyclic stratified clauses backtrack counts */
    o6_cnf_t cnf;
    o6_solver_stats_t st_strat;
    o6_solver_stats_t st_even;
    o6_solver_stats_t st_odd;

    /* Acyclic stratified anchored chain (n=12): 0 backtracks, 0 decisions, unique solution */
    o6_build_stratified(&cnf, 12U, true);
    o6_solve_cnf(&cnf, true, 16U, &st_strat);
    if (check(st_strat.solutions == 1U && st_strat.decisions == 0ULL && st_strat.backtracks == 0ULL,
              "O6 acyclic stratified chain resolves with 0 backtracks & unique solution")) {
        return 1;
    }

    /* Even cyclic negation ring (n=8): ambiguous (exact 2 distinct solutions) */
    o6_build_neg_cycle(&cnf, 8U);
    o6_solve_cnf(&cnf, true, 16U, &st_even);
    if (check(st_even.solutions == 2U && st_even.decisions > 0ULL,
              "O6 even negation cycle is ambiguous (2 valid assignments)")) {
        return 1;
    }

    /* Odd cyclic negation ring (n=9): unsatisfiable contradiction */
    o6_build_neg_cycle(&cnf, 9U);
    o6_solve_cnf(&cnf, true, 16U, &st_odd);
    if (check(st_odd.solutions == 0U && st_odd.backtracks >= 2ULL,
              "O6 odd negation cycle is UNSAT with nonzero backtracks")) {
        return 1;
    }

    /* Matched-size cyclic PHP(holes+1, holes) vs acyclic stratified DAG (holes=3,4,5) */
    uint64_t prev_bt = 0ULL;
    uint64_t php_bt[3] = {0ULL, 0ULL, 0ULL};
    for (uint32_t idx = 0U; idx < 3U; idx++) {
        uint32_t holes = idx + 3U;
        uint32_t n_vars = (holes + 1U) * holes;
        o6_solver_stats_t s_ac;
        o6_solver_stats_t s_cy;

        o6_build_stratified(&cnf, n_vars, true);
        o6_solve_cnf(&cnf, false, 1U, &s_ac);
        o6_build_cyclic_php(&cnf, holes);
        o6_solve_cnf(&cnf, false, 1U, &s_cy);
        php_bt[idx] = s_cy.backtracks;
        if (check(s_ac.solutions == 1U && s_ac.backtracks == 0ULL && s_cy.solutions == 0U &&
                      s_cy.backtracks > prev_bt && s_cy.backtracks > s_ac.backtracks,
                  "O6 cyclic cross-ref backtracks strictly grow vs 0-backtrack stratified")) {
            return 1;
        }
        prev_bt = s_cy.backtracks;
    }

    printf("  [PASS] O6 unfolding inversion: zbuf bits [0,3,6,7], drift slack=2, "
           "strat=0 bt vs cyclic PHP bt [%llu,%llu,%llu]\n",
           (unsigned long long)php_bt[0], (unsigned long long)php_bt[1],
           (unsigned long long)php_bt[2]);
    return 0;
}

int main(void) {
    printf("Running INFO pure-C17 Gate 5 Oracle...\n");
    if (test_inf1_oracle() != 0 || test_inf2_oracle() != 0 || test_superpos_oracle() != 0 ||
        test_wasm_abi_oracle() != 0 || test_sroute_vm_and_lift_oracle() != 0 ||
        test_unfolding_inversion_oracle() != 0) {
        return 1;
    }
    printf("INFO_ORACLE_PASS (6/6)\n");
    return 0;
}
