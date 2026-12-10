/* SPDX-License-Identifier: MIT */
#include "info_superpos_ring0.h"

/* ============================================================================
 * Internal Pure-GPR Helpers (Zero heap, zero libc, zero sdiv/udiv, zero NSW)
 * ============================================================================ */

static inline uint32_t sp_mod6(uint32_t x) {
    while (x >= 6U) {
        x -= 6U;
    }
    return x;
}

static inline uint32_t sp_parity6(uint32_t v) {
    uint32_t x = v & UINT32_C(0x3F);
    x ^= (x >> 4U);
    x ^= (x >> 2U);
    x ^= (x >> 1U);
    return x & UINT32_C(1);
}

static inline uint32_t sp_get_u32_le(const uint8_t p[4]) {
    return (uint32_t)p[0] | ((uint32_t)p[1] << 8U) | ((uint32_t)p[2] << 16U) |
           ((uint32_t)p[3] << 24U);
}

static inline void sp_put_u32_le(uint8_t p[4], uint32_t v) {
    p[0] = (uint8_t)(v & UINT32_C(0xFF));
    p[1] = (uint8_t)((v >> 8U) & UINT32_C(0xFF));
    p[2] = (uint8_t)((v >> 16U) & UINT32_C(0xFF));
    p[3] = (uint8_t)((v >> 24U) & UINT32_C(0xFF));
}

static inline int16_t sp_get_i16_le(const uint8_t p[2]) {
    uint32_t u = (uint32_t)p[0] | ((uint32_t)p[1] << 8U);
    return (int16_t)(uint16_t)u;
}

static inline void sp_put_i16_le(uint8_t p[2], int16_t v) {
    uint32_t u = (uint32_t)(uint16_t)v;
    p[0] = (uint8_t)(u & UINT32_C(0xFF));
    p[1] = (uint8_t)((u >> 8U) & UINT32_C(0xFF));
}

static inline bool sp_i128_to_i64(flow_u_i128 x, int64_t *out) {
    if (out == NULL || x < (flow_u_i128)INT64_MIN || x > (flow_u_i128)INT64_MAX) {
        return false;
    }
    *out = (int64_t)x;
    return true;
}

static bool sp_div_pow2_round_nearest_i64(int64_t v, uint32_t shift, int64_t *out_q,
                                          int64_t *out_abs_rem) {
    if (out_q == NULL || out_abs_rem == NULL || shift == 0U || shift > 62U) {
        return false;
    }
    uint32_t sh = shift & UINT32_C(63);
    uint64_t u = (v < 0) ? (UINT64_C(0) - (uint64_t)v) : (uint64_t)v;
    uint64_t n = UINT64_C(1) << sh;
    uint64_t mask = n - UINT64_C(1);
    uint64_t half = UINT64_C(1) << ((sh - 1U) & UINT32_C(63));
    uint64_t rem = u & mask;
    uint64_t q = u >> sh;
    uint64_t abs_err = rem;
    if (rem > half || (rem == half && (q & UINT64_C(1)) != UINT64_C(0))) {
        q += UINT64_C(1);
        abs_err = n - rem;
    }
    if (v < 0) {
        uint64_t min_abs = UINT64_C(1) << 63U;
        if (q > min_abs) {
            return false;
        }
        *out_q = (q == min_abs) ? INT64_MIN : (int64_t)(UINT64_C(0) - q);
    } else {
        if (q > (uint64_t)INT64_MAX) {
            return false;
        }
        *out_q = (int64_t)q;
    }
    *out_abs_rem = (int64_t)abs_err;
    return true;
}

/* ============================================================================
 * 1. Superposed Interference Frame Store
 * ============================================================================ */

static inline uint32_t sp_pow2_sframe(uint32_t log2_n) {
    static const uint32_t k_tbl[7] = {1U, 2U, 4U, 8U, 16U, 32U, 64U};
    return (log2_n <= 6U) ? k_tbl[log2_n] : 0U;
}

bool info_sframe_init(info_sframe_t *sf, uint32_t log2_n) {
    if (sf == NULL || log2_n == 0U || log2_n > 6U) {
        return false;
    }
    sf->log2_n = log2_n;
    sf->n = sp_pow2_sframe(log2_n);
    for (uint32_t i = 0U; i < INFO_SFRAME_MAX_N; ++i) {
        sf->slots[i].re = 0;
        sf->slots[i].im = 0;
    }
    return true;
}

bool info_sframe_superpose(info_sframe_t *sf, uint32_t key, flow_gint_t val) {
    if (sf == NULL || sf->log2_n == 0U || sf->log2_n > 6U || sf->n != sp_pow2_sframe(sf->log2_n) ||
        key >= sf->n) {
        return false;
    }
    for (uint32_t s = 0U; s < sf->n; ++s) {
        if (sp_parity6(key & s) != 0U) {
            sf->slots[s] = flow_gint_sub(sf->slots[s], val);
        } else {
            sf->slots[s] = flow_gint_add(sf->slots[s], val);
        }
    }
    return true;
}

static bool sp_sframe_inner(const info_sframe_t *sf, uint32_t key, int64_t *out_re,
                            int64_t *out_im) {
    if (sf == NULL || out_re == NULL || out_im == NULL || sf->log2_n == 0U || sf->log2_n > 6U ||
        sf->n != sp_pow2_sframe(sf->log2_n) || key >= sf->n) {
        return false;
    }
    flow_u_i128 acc_re = 0;
    flow_u_i128 acc_im = 0;
    for (uint32_t s = 0U; s < sf->n; ++s) {
        flow_u_i128 vr = (flow_u_i128)sf->slots[s].re;
        flow_u_i128 vi = (flow_u_i128)sf->slots[s].im;
        if (sp_parity6(key & s) != 0U) {
            acc_re = flow_u_sub_i128(acc_re, vr);
            acc_im = flow_u_sub_i128(acc_im, vi);
        } else {
            acc_re = flow_u_add_i128(acc_re, vr);
            acc_im = flow_u_add_i128(acc_im, vi);
        }
    }
    return sp_i128_to_i64(acc_re, out_re) && sp_i128_to_i64(acc_im, out_im);
}

bool info_sframe_project(const info_sframe_t *sf, uint32_t key, flow_gint_t *out_val) {
    if (out_val == NULL) {
        return false;
    }
    int64_t raw_re = 0;
    int64_t raw_im = 0;
    if (!sp_sframe_inner(sf, key, &raw_re, &raw_im)) {
        return false;
    }
    return flow_div_pow2_exact_i64(raw_re, sf->log2_n, &out_val->re) &&
           flow_div_pow2_exact_i64(raw_im, sf->log2_n, &out_val->im);
}

bool info_sframe_project_nearest(const info_sframe_t *sf, uint32_t key, flow_gint_t *out_val,
                                 int64_t *out_max_rem) {
    if (out_val == NULL) {
        return false;
    }
    int64_t raw_re = 0;
    int64_t raw_im = 0;
    if (!sp_sframe_inner(sf, key, &raw_re, &raw_im)) {
        return false;
    }
    int64_t err_re = 0;
    int64_t err_im = 0;
    if (!sp_div_pow2_round_nearest_i64(raw_re, sf->log2_n, &out_val->re, &err_re) ||
        !sp_div_pow2_round_nearest_i64(raw_im, sf->log2_n, &out_val->im, &err_im)) {
        return false;
    }
    if (out_max_rem != NULL) {
        *out_max_rem = (err_re > err_im) ? err_re : err_im;
    }
    return true;
}

bool info_sframe_erase_slot(info_sframe_t *sf, uint32_t slot_idx) {
    if (sf == NULL || sf->n == 0U || sf->n > INFO_SFRAME_MAX_N || slot_idx >= sf->n) {
        return false;
    }
    sf->slots[slot_idx].re = 0;
    sf->slots[slot_idx].im = 0;
    return true;
}

bool info_sframe_parseval_verify(const info_sframe_t *sf, uint64_t *out_time_e_lo,
                                 uint64_t *out_freq_e_lo) {
    if (sf == NULL || sf->log2_n == 0U || sf->log2_n > 6U || sf->n != sp_pow2_sframe(sf->log2_n)) {
        return false;
    }
    flow_gint_t tmp[INFO_SFRAME_MAX_N];
    for (uint32_t i = 0U; i < INFO_SFRAME_MAX_N; ++i) {
        tmp[i].re = 0;
        tmp[i].im = 0;
    }
    flow_u_u128 time_e = 0;
    for (uint32_t i = 0U; i < sf->n; ++i) {
        tmp[i] = sf->slots[i];
        time_e += flow_gint_norm_sq_u128(tmp[i]);
    }
    if (!flow_fwht_gint(tmp, sf->log2_n)) {
        return false;
    }
    flow_u_u128 freq_e = 0;
    for (uint32_t i = 0U; i < sf->n; ++i) {
        freq_e += flow_gint_norm_sq_u128(tmp[i]);
    }
    if (out_time_e_lo != NULL) {
        *out_time_e_lo = (uint64_t)time_e;
    }
    if (out_freq_e_lo != NULL) {
        *out_freq_e_lo = (uint64_t)freq_e;
    }
    return freq_e == (time_e * (flow_u_u128)sf->n);
}

bool info_sroute_bind(info_sframe_t *sf, uint32_t key, uint32_t next_hop, int64_t payload) {
    if (sf == NULL || sf->n == 0U || sf->n > INFO_SFRAME_MAX_N || key >= sf->n ||
        next_hop >= sf->n) {
        return false;
    }
    flow_gint_t v = {(int64_t)next_hop, payload};
    return info_sframe_superpose(sf, key, v);
}

bool info_sroute_hop(const info_sframe_t *sf, uint32_t start_key, uint32_t max_hops,
                     bool fault_tolerant, info_sroute_res_t *out) {
    if (sf == NULL || out == NULL || sf->n == 0U || sf->n > INFO_SFRAME_MAX_N ||
        start_key >= sf->n || max_hops == 0U) {
        return false;
    }
    uint32_t curr = start_key;
    for (uint32_t hops = 0U; hops <= max_hops; ++hops) {
        flow_gint_t val = {0, 0};
        int64_t rem = 0;
        bool ok = fault_tolerant ? info_sframe_project_nearest(sf, curr, &val, &rem)
                                 : info_sframe_project(sf, curr, &val);
        if (!ok || val.re < 0 || (uint64_t)val.re >= (uint64_t)sf->n) {
            return false;
        }
        uint32_t next_k = (uint32_t)val.re;
        if (next_k == curr) {
            out->terminal_key = curr;
            out->payload = val.im;
            out->hops = hops;
            out->terminated = true;
            return true;
        }
        if (hops == max_hops) {
            out->terminal_key = curr;
            out->payload = val.im;
            out->hops = hops;
            out->terminated = false;
            return true;
        }
        curr = next_k;
    }
    return false;
}

/* ============================================================================
 * 2. Dual-Basis Unitary MDL Lossless Codec ("ISP1")
 * ============================================================================ */

static inline uint64_t sp_zigzag_encode_i64(int64_t v) {
    uint64_t sign = (v < 0) ? UINT64_MAX : UINT64_C(0);
    return (((uint64_t)v) << 1U) ^ sign;
}

static inline int64_t sp_zigzag_decode_i64(uint64_t zz) {
    uint64_t mask = UINT64_C(0) - (zz & UINT64_C(1));
    return (int64_t)((zz >> 1U) ^ mask);
}

static uint32_t sp_varint_u64_size(uint64_t v) {
    uint32_t n = 1U;
    while (v >= UINT64_C(0x80)) {
        v >>= 7U;
        ++n;
    }
    return n;
}

static uint32_t sp_varint_u64_write(uint8_t *dst, size_t dst_cap, size_t pos, uint64_t v) {
    uint32_t written = 0U;
    for (;;) {
        if (pos + (size_t)written >= dst_cap) {
            return 0U;
        }
        uint8_t byte = (uint8_t)(v & UINT64_C(0x7F));
        v >>= 7U;
        if (v != UINT64_C(0)) {
            byte = (uint8_t)(byte | UINT8_C(0x80));
        }
        dst[pos + (size_t)written] = byte;
        ++written;
        if (v == UINT64_C(0)) {
            break;
        }
    }
    return written;
}

static bool sp_varint_u64_read(const uint8_t *src, size_t src_len, size_t *io_pos, uint64_t *out) {
    if (src == NULL || io_pos == NULL || out == NULL) {
        return false;
    }
    uint64_t acc = UINT64_C(0);
    uint32_t shift = 0U;
    size_t pos = *io_pos;
    for (uint32_t i = 0U; i < 10U; ++i) {
        if (pos >= src_len) {
            return false;
        }
        uint8_t b = src[pos++];
        if (i == 9U && b > UINT8_C(1)) {
            return false;
        }
        acc |= ((uint64_t)(b & UINT8_C(0x7F))) << shift;
        if ((b & UINT8_C(0x80)) == UINT8_C(0)) {
            *io_pos = pos;
            *out = acc;
            return true;
        }
        shift += 7U;
    }
    return false;
}

static uint32_t sp_sparse_block_bytes(const int64_t vec[INFO_ISP1_BLOCK_N], uint32_t *out_nnz) {
    uint32_t nnz = 0U;
    uint32_t bytes = 2U; /* 1B mode + 1B nnz */
    for (uint32_t k = 0U; k < INFO_ISP1_BLOCK_N; ++k) {
        if (vec[k] != 0) {
            ++nnz;
            bytes += 1U + sp_varint_u64_size(sp_zigzag_encode_i64(vec[k]));
        }
    }
    if (out_nnz != NULL) {
        *out_nnz = nnz;
    }
    return bytes;
}

static bool sp_write_sparse_block(uint8_t *dst, size_t dst_cap, size_t *io_pos, uint8_t mode,
                                  const int64_t vec[INFO_ISP1_BLOCK_N], uint32_t nnz) {
    size_t pos = *io_pos;
    if (pos + 2U > dst_cap || nnz > INFO_ISP1_BLOCK_N) {
        return false;
    }
    dst[pos++] = mode;
    dst[pos++] = (uint8_t)nnz;
    for (uint32_t k = 0U; k < INFO_ISP1_BLOCK_N; ++k) {
        if (vec[k] != 0) {
            if (pos >= dst_cap) {
                return false;
            }
            dst[pos++] = (uint8_t)k;
            uint32_t w = sp_varint_u64_write(dst, dst_cap, pos, sp_zigzag_encode_i64(vec[k]));
            if (w == 0U) {
                return false;
            }
            pos += (size_t)w;
        }
    }
    *io_pos = pos;
    return true;
}

static void sp_transform_gint_block(int64_t vec[INFO_ISP1_BLOCK_N], bool inverse) {
    for (uint32_t m = 0U; m < 16U; ++m) {
        uint32_t base = m << 2U;
        flow_gint_t x = {vec[base], vec[base + 1U]};
        flow_gint_t y = {vec[base + 2U], vec[base + 3U]};
        if (inverse) {
            (void)flow_gint_butterfly2_adj(&x, &y);
        } else {
            (void)flow_gint_butterfly2(&x, &y);
        }
        vec[base] = x.re;
        vec[base + 1U] = x.im;
        vec[base + 2U] = y.re;
        vec[base + 3U] = y.im;
    }
}

size_t info_dualbasis_encode(const int16_t *samples, size_t n_samples, uint8_t *dst, size_t dst_cap,
                             info_dualbasis_stats_t *out_stats) {
    if (samples == NULL || dst == NULL || n_samples == 0U || (n_samples & 63U) != 0U ||
        n_samples > (size_t)UINT32_MAX || dst_cap < (size_t)INFO_ISP1_HEADER_BYTES) {
        return 0U;
    }
    info_dualbasis_stats_t st;
    st.n_blocks = (uint32_t)(n_samples >> 6U);
    st.raw_bytes = (uint32_t)(n_samples << 1U);
    st.time_bytes = INFO_ISP1_HEADER_BYTES;
    st.walsh_bytes = INFO_ISP1_HEADER_BYTES;
    st.gint_bytes = INFO_ISP1_HEADER_BYTES;
    st.encoded_bytes = 0U;
    st.blocks_time = 0U;
    st.blocks_walsh = 0U;
    st.blocks_gint = 0U;
    st.blocks_raw = 0U;

    sp_put_u32_le(dst, INFO_ISP1_MAGIC);
    sp_put_u32_le(dst + 4U, UINT32_C(0));
    sp_put_u32_le(dst + 8U, (uint32_t)n_samples);
    size_t pos = (size_t)INFO_ISP1_HEADER_BYTES;

    for (uint32_t blk = 0U; blk < st.n_blocks; ++blk) {
        size_t base = (size_t)blk << 6U;
        int64_t t_vec[INFO_ISP1_BLOCK_N];
        int64_t w_vec[INFO_ISP1_BLOCK_N];
        int64_t g_vec[INFO_ISP1_BLOCK_N];
        for (uint32_t k = 0U; k < INFO_ISP1_BLOCK_N; ++k) {
            int64_t sv = (int64_t)samples[base + (size_t)k];
            t_vec[k] = sv;
            w_vec[k] = sv;
            g_vec[k] = sv;
        }
        (void)flow_fwht_i64(w_vec, 6U);
        sp_transform_gint_block(g_vec, false);

        uint32_t nnz_t = 0U;
        uint32_t nnz_w = 0U;
        uint32_t nnz_g = 0U;
        uint32_t sz_t = sp_sparse_block_bytes(t_vec, &nnz_t);
        uint32_t sz_w = sp_sparse_block_bytes(w_vec, &nnz_w);
        uint32_t sz_g = sp_sparse_block_bytes(g_vec, &nnz_g);
        st.time_bytes += sz_t;
        st.walsh_bytes += sz_w;
        st.gint_bytes += sz_g;

        uint32_t best_mode = INFO_BASIS_TIME;
        uint32_t best_sz = sz_t;
        if (sz_w < best_sz) {
            best_mode = INFO_BASIS_WALSH;
            best_sz = sz_w;
        }
        if (sz_g < best_sz) {
            best_mode = INFO_BASIS_GINT_V;
            best_sz = sz_g;
        }
        if (129U <= best_sz) {
            best_mode = INFO_BASIS_RAW;
        }

        if (best_mode == INFO_BASIS_TIME) {
            if (!sp_write_sparse_block(dst, dst_cap, &pos, (uint8_t)INFO_BASIS_TIME, t_vec,
                                       nnz_t)) {
                return 0U;
            }
            st.blocks_time++;
        } else if (best_mode == INFO_BASIS_WALSH) {
            if (!sp_write_sparse_block(dst, dst_cap, &pos, (uint8_t)INFO_BASIS_WALSH, w_vec,
                                       nnz_w)) {
                return 0U;
            }
            st.blocks_walsh++;
        } else if (best_mode == INFO_BASIS_GINT_V) {
            if (!sp_write_sparse_block(dst, dst_cap, &pos, (uint8_t)INFO_BASIS_GINT_V, g_vec,
                                       nnz_g)) {
                return 0U;
            }
            st.blocks_gint++;
        } else {
            if (pos + 129U > dst_cap) {
                return 0U;
            }
            dst[pos++] = (uint8_t)INFO_BASIS_RAW;
            for (uint32_t k = 0U; k < INFO_ISP1_BLOCK_N; ++k) {
                sp_put_i16_le(dst + pos, samples[base + (size_t)k]);
                pos += 2U;
            }
            st.blocks_raw++;
        }
    }

    st.encoded_bytes = (uint32_t)pos;
    if (out_stats != NULL) {
        *out_stats = st;
    }
    return pos;
}

size_t info_dualbasis_decode(const uint8_t *src, size_t src_len, int16_t *dst,
                             size_t dst_cap_samples) {
    if (src == NULL || dst == NULL || src_len < (size_t)INFO_ISP1_HEADER_BYTES) {
        return 0U;
    }
    if (sp_get_u32_le(src) != INFO_ISP1_MAGIC || sp_get_u32_le(src + 4U) != UINT32_C(0)) {
        return 0U;
    }
    uint32_t n_samples = sp_get_u32_le(src + 8U);
    if (n_samples == 0U || (n_samples & 63U) != 0U || (size_t)n_samples > dst_cap_samples) {
        return 0U;
    }

    size_t pos = (size_t)INFO_ISP1_HEADER_BYTES;
    uint32_t n_blocks = n_samples >> 6U;
    for (uint32_t blk = 0U; blk < n_blocks; ++blk) {
        if (pos >= src_len) {
            return 0U;
        }
        uint8_t mode = src[pos++];
        size_t base = (size_t)blk << 6U;
        if (mode == (uint8_t)INFO_BASIS_RAW) {
            if (pos + 128U > src_len) {
                return 0U;
            }
            for (uint32_t k = 0U; k < INFO_ISP1_BLOCK_N; ++k) {
                dst[base + (size_t)k] = sp_get_i16_le(src + pos);
                pos += 2U;
            }
            continue;
        }
        if (mode > (uint8_t)INFO_BASIS_GINT_V || pos >= src_len) {
            return 0U;
        }
        uint32_t nnz = (uint32_t)src[pos++];
        if (nnz > INFO_ISP1_BLOCK_N) {
            return 0U;
        }
        int64_t vec[INFO_ISP1_BLOCK_N];
        for (uint32_t k = 0U; k < INFO_ISP1_BLOCK_N; ++k) {
            vec[k] = 0;
        }
        for (uint32_t t = 0U; t < nnz; ++t) {
            if (pos >= src_len) {
                return 0U;
            }
            uint32_t idx = (uint32_t)src[pos++];
            uint64_t zz = UINT64_C(0);
            if (idx >= INFO_ISP1_BLOCK_N || !sp_varint_u64_read(src, src_len, &pos, &zz)) {
                return 0U;
            }
            vec[idx] = sp_zigzag_decode_i64(zz);
        }
        if (mode == (uint8_t)INFO_BASIS_WALSH) {
            if (!flow_fwht_i64(vec, 6U)) {
                return 0U;
            }
            for (uint32_t k = 0U; k < INFO_ISP1_BLOCK_N; ++k) {
                if (!flow_div_pow2_exact_i64(vec[k], 6U, &vec[k])) {
                    return 0U;
                }
            }
        } else if (mode == (uint8_t)INFO_BASIS_GINT_V) {
            sp_transform_gint_block(vec, true);
            for (uint32_t k = 0U; k < INFO_ISP1_BLOCK_N; ++k) {
                if (!flow_div_pow2_exact_i64(vec[k], 2U, &vec[k])) {
                    return 0U;
                }
            }
        }
        for (uint32_t k = 0U; k < INFO_ISP1_BLOCK_N; ++k) {
            if (vec[k] < (int64_t)INT16_MIN || vec[k] > (int64_t)INT16_MAX) {
                return 0U;
            }
            dst[base + (size_t)k] = (int16_t)vec[k];
        }
    }
    if (pos != src_len) {
        return 0U;
    }
    return (size_t)n_samples;
}

/* ============================================================================
 * 3. Holographic AME(4,6) [[3, 1, 2]]_6 Eisenstein Z[omega] Erasure Storage
 * ============================================================================ */

static const int8_t k_ame46_ublock[6][6][6][2] = {
    {
        {{3, 0}, {1, -1}, {0, 0}, {1, 2}, {-3, -3}, {4, 2}},
        {{-1, 1}, {-3, 0}, {2, -2}, {-3, -3}, {-1, -2}, {0, 0}},
        {{-3, -3}, {1, -1}, {0, 0}, {1, -1}, {-3, -3}, {-2, 2}},
        {{-1, -2}, {3, 3}, {2, -2}, {3, 0}, {-1, 1}, {0, 0}},
        {{-3, -3}, {1, 2}, {0, 0}, {1, -1}, {3, 0}, {4, 2}},
        {{-1, 1}, {3, 3}, {2, 4}, {-3, -3}, {-1, 1}, {0, 0}},
    },
    {
        {{1, -1}, {0, 0}, {1, 2}, {-3, -3}, {4, 2}, {3, 0}},
        {{-3, 0}, {2, -2}, {-3, -3}, {-1, -2}, {0, 0}, {-1, 1}},
        {{1, -1}, {0, 0}, {1, -1}, {-3, -3}, {-2, 2}, {-3, -3}},
        {{3, 3}, {2, -2}, {3, 0}, {-1, 1}, {0, 0}, {-1, -2}},
        {{1, 2}, {0, 0}, {1, -1}, {3, 0}, {4, 2}, {-3, -3}},
        {{3, 3}, {2, 4}, {-3, -3}, {-1, 1}, {0, 0}, {-1, 1}},
    },
    {
        {{0, 0}, {1, 2}, {-3, -3}, {4, 2}, {3, 0}, {1, -1}},
        {{2, -2}, {-3, -3}, {-1, -2}, {0, 0}, {-1, 1}, {-3, 0}},
        {{0, 0}, {1, -1}, {-3, -3}, {-2, 2}, {-3, -3}, {1, -1}},
        {{2, -2}, {3, 0}, {-1, 1}, {0, 0}, {-1, -2}, {3, 3}},
        {{0, 0}, {1, -1}, {3, 0}, {4, 2}, {-3, -3}, {1, 2}},
        {{2, 4}, {-3, -3}, {-1, 1}, {0, 0}, {-1, 1}, {3, 3}},
    },
    {
        {{1, 2}, {-3, -3}, {4, 2}, {3, 0}, {1, -1}, {0, 0}},
        {{-3, -3}, {-1, -2}, {0, 0}, {-1, 1}, {-3, 0}, {2, -2}},
        {{1, -1}, {-3, -3}, {-2, 2}, {-3, -3}, {1, -1}, {0, 0}},
        {{3, 0}, {-1, 1}, {0, 0}, {-1, -2}, {3, 3}, {2, -2}},
        {{1, -1}, {3, 0}, {4, 2}, {-3, -3}, {1, 2}, {0, 0}},
        {{-3, -3}, {-1, 1}, {0, 0}, {-1, 1}, {3, 3}, {2, 4}},
    },
    {
        {{-3, -3}, {4, 2}, {3, 0}, {1, -1}, {0, 0}, {1, 2}},
        {{-1, -2}, {0, 0}, {-1, 1}, {-3, 0}, {2, -2}, {-3, -3}},
        {{-3, -3}, {-2, 2}, {-3, -3}, {1, -1}, {0, 0}, {1, -1}},
        {{-1, 1}, {0, 0}, {-1, -2}, {3, 3}, {2, -2}, {3, 0}},
        {{3, 0}, {4, 2}, {-3, -3}, {1, 2}, {0, 0}, {1, -1}},
        {{-1, 1}, {0, 0}, {-1, 1}, {3, 3}, {2, 4}, {-3, -3}},
    },
    {
        {{4, 2}, {3, 0}, {1, -1}, {0, 0}, {1, 2}, {-3, -3}},
        {{0, 0}, {-1, 1}, {-3, 0}, {2, -2}, {-3, -3}, {-1, -2}},
        {{-2, 2}, {-3, -3}, {1, -1}, {0, 0}, {1, -1}, {-3, -3}},
        {{0, 0}, {-1, -2}, {3, 3}, {2, -2}, {3, 0}, {-1, 1}},
        {{4, 2}, {-3, -3}, {1, 2}, {0, 0}, {1, -1}, {3, 0}},
        {{0, 0}, {-1, 1}, {3, 3}, {2, 4}, {-3, -3}, {-1, 1}},
    },
};

static inline flow_eint_t sp_ame46_entry(uint32_t a, uint32_t b, uint32_t g, uint32_t h) {
    if (h != sp_mod6(a + b + g)) {
        flow_eint_t z = {0, 0};
        return z;
    }
    uint32_t f = sp_mod6(a + b);
    flow_eint_t r = {(int64_t)k_ame46_ublock[a][f][g][0], (int64_t)k_ame46_ublock[a][f][g][1]};
    return r;
}

static inline size_t sp_psi_idx(uint32_t b, uint32_t g, uint32_t h) {
    return ((size_t)b * 36U) + ((size_t)g * 6U) + (size_t)h;
}

static inline void sp_eint_mac_i128(flow_eint_t x, flow_eint_t y, flow_u_i128 *acc_re,
                                    flow_u_i128 *acc_om) {
    flow_u_i128 rr = flow_u_mul_i128(x.re, y.re);
    flow_u_i128 oo = flow_u_mul_i128(x.om, y.om);
    flow_u_i128 ro = flow_u_mul_i128(x.re, y.om);
    flow_u_i128 o_r = flow_u_mul_i128(x.om, y.re);
    *acc_re = flow_u_add_i128(*acc_re, flow_u_sub_i128(rr, oo));
    *acc_om = flow_u_add_i128(*acc_om, flow_u_sub_i128(flow_u_add_i128(ro, o_r), oo));
}

bool info_holo_ame46_encode(const flow_eint_t logical[6], info_holo_ame46_t *out_store) {
    if (logical == NULL || out_store == NULL) {
        return false;
    }
    for (uint32_t b = 0U; b < 6U; ++b) {
        for (uint32_t g = 0U; g < 6U; ++g) {
            uint32_t bg = sp_mod6(b + g);
            for (uint32_t h = 0U; h < 6U; ++h) {
                uint32_t a = sp_mod6(6U + h - bg);
                flow_eint_t t = sp_ame46_entry(a, b, g, h);
                flow_eint_t prod = {0, 0};
                if (!flow_eint_mul(logical[a], t, &prod)) {
                    return false;
                }
                out_store->psi[sp_psi_idx(b, g, h)] = prod;
            }
        }
    }
    return true;
}

bool info_holo_ame46_check_zero_leakage(const info_holo_ame46_t *store, uint32_t shard_id,
                                        uint64_t *out_diag_norm) {
    if (store == NULL || shard_id > INFO_HOLO_SHARD_H) {
        return false;
    }
    int64_t diag_re = 0;
    for (uint32_t i = 0U; i < 6U; ++i) {
        for (uint32_t j = 0U; j < 6U; ++j) {
            flow_u_i128 acc_re = 0;
            flow_u_i128 acc_om = 0;
            for (uint32_t u = 0U; u < 6U; ++u) {
                for (uint32_t v = 0U; v < 6U; ++v) {
                    size_t idx1 = 0U;
                    size_t idx2 = 0U;
                    if (shard_id == INFO_HOLO_SHARD_B) {
                        idx1 = sp_psi_idx(i, u, v);
                        idx2 = sp_psi_idx(j, u, v);
                    } else if (shard_id == INFO_HOLO_SHARD_G) {
                        idx1 = sp_psi_idx(u, i, v);
                        idx2 = sp_psi_idx(u, j, v);
                    } else {
                        idx1 = sp_psi_idx(u, v, i);
                        idx2 = sp_psi_idx(u, v, j);
                    }
                    sp_eint_mac_i128(store->psi[idx1], flow_eint_conj(store->psi[idx2]), &acc_re,
                                     &acc_om);
                }
            }
            int64_t r_re = 0;
            int64_t r_om = 0;
            if (!sp_i128_to_i64(acc_re, &r_re) || !sp_i128_to_i64(acc_om, &r_om)) {
                return false;
            }
            if (i == j) {
                if (r_om != 0 || r_re < 0) {
                    return false;
                }
                if (i == 0U) {
                    diag_re = r_re;
                } else if (r_re != diag_re) {
                    return false;
                }
            } else {
                if (r_re != 0 || r_om != 0) {
                    return false;
                }
            }
        }
    }
    if (out_diag_norm != NULL) {
        *out_diag_norm = (uint64_t)diag_re;
    }
    return true;
}

bool info_holo_ame46_recover_2of3(const info_holo_ame46_t *store, uint32_t erased_shard,
                                  uint32_t env_slice, flow_eint_t out_logical[6]) {
    if (store == NULL || out_logical == NULL || erased_shard > INFO_HOLO_SHARD_H ||
        env_slice >= 6U) {
        return false;
    }
    for (uint32_t a = 0U; a < 6U; ++a) {
        flow_u_i128 acc_re = 0;
        flow_u_i128 acc_om = 0;
        for (uint32_t u = 0U; u < 6U; ++u) {
            for (uint32_t v = 0U; v < 6U; ++v) {
                flow_eint_t t = {0, 0};
                flow_eint_t p = {0, 0};
                if (erased_shard == INFO_HOLO_SHARD_B) {
                    t = sp_ame46_entry(a, env_slice, u, v);
                    p = store->psi[sp_psi_idx(env_slice, u, v)];
                } else if (erased_shard == INFO_HOLO_SHARD_G) {
                    t = sp_ame46_entry(a, u, env_slice, v);
                    p = store->psi[sp_psi_idx(u, env_slice, v)];
                } else {
                    t = sp_ame46_entry(a, u, v, env_slice);
                    p = store->psi[sp_psi_idx(u, v, env_slice)];
                }
                sp_eint_mac_i128(flow_eint_conj(t), p, &acc_re, &acc_om);
            }
        }
        int64_t r_re = 0;
        int64_t r_om = 0;
        if (!sp_i128_to_i64(acc_re, &r_re) || !sp_i128_to_i64(acc_om, &r_om) ||
            !flow_div36_exact_i64(r_re, &out_logical[a].re) ||
            !flow_div36_exact_i64(r_om, &out_logical[a].om)) {
            return false;
        }
    }
    return true;
}

bool info_holo_ame46_partial_trace_2of3(const info_holo_ame46_t *store, uint32_t erased_shard,
                                        flow_eint_t out_rho_surv[1296]) {
    if (store == NULL || out_rho_surv == NULL || erased_shard > INFO_HOLO_SHARD_H) {
        return false;
    }
    for (uint32_t s1 = 0U; s1 < 6U; ++s1) {
        for (uint32_t t1 = 0U; t1 < 6U; ++t1) {
            size_t row = ((size_t)s1 * 6U) + (size_t)t1;
            for (uint32_t s2 = 0U; s2 < 6U; ++s2) {
                for (uint32_t t2 = 0U; t2 < 6U; ++t2) {
                    size_t col = ((size_t)s2 * 6U) + (size_t)t2;
                    flow_u_i128 acc_re = 0;
                    flow_u_i128 acc_om = 0;
                    for (uint32_t e = 0U; e < 6U; ++e) {
                        size_t i1 = 0U;
                        size_t i2 = 0U;
                        if (erased_shard == INFO_HOLO_SHARD_B) {
                            i1 = sp_psi_idx(e, s1, t1);
                            i2 = sp_psi_idx(e, s2, t2);
                        } else if (erased_shard == INFO_HOLO_SHARD_G) {
                            i1 = sp_psi_idx(s1, e, t1);
                            i2 = sp_psi_idx(s2, e, t2);
                        } else {
                            i1 = sp_psi_idx(s1, t1, e);
                            i2 = sp_psi_idx(s2, t2, e);
                        }
                        sp_eint_mac_i128(store->psi[i1], flow_eint_conj(store->psi[i2]), &acc_re,
                                         &acc_om);
                    }
                    size_t dst_idx = (row * 36U) + col;
                    if (!sp_i128_to_i64(acc_re, &out_rho_surv[dst_idx].re) ||
                        !sp_i128_to_i64(acc_om, &out_rho_surv[dst_idx].om)) {
                        return false;
                    }
                }
            }
        }
    }
    return true;
}

static bool sp_div6_exact_i64(int64_t v, int64_t *out) {
    if (out == NULL) {
        return false;
    }
    uint64_t u = (v < 0) ? (UINT64_C(0) - (uint64_t)v) : (uint64_t)v;
    if ((u & UINT64_C(1)) != UINT64_C(0)) {
        return false;
    }
    uint64_t u2 = u >> 1U;
    uint64_t q = u2 * UINT64_C(0xAAAAAAAAAAAAAAAB);
    if (q > (UINT64_MAX / UINT64_C(3)) || (q * UINT64_C(3)) != u2) {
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

bool info_holo_ame46_recover_from_rho(const flow_eint_t rho_surv[1296], uint32_t erased_shard,
                                      flow_eint_t out_logical_rho[36]) {
    if (rho_surv == NULL || out_logical_rho == NULL || erased_shard > INFO_HOLO_SHARD_H) {
        return false;
    }
    for (uint32_t a1 = 0U; a1 < 6U; ++a1) {
        for (uint32_t a2 = 0U; a2 < 6U; ++a2) {
            flow_u_i128 acc_re = 0;
            flow_u_i128 acc_om = 0;
            for (uint32_t env = 0U; env < 6U; ++env) {
                for (uint32_t u1 = 0U; u1 < 6U; ++u1) {
                    flow_eint_t d1 = {0, 0};
                    size_t row = 0U;
                    if (erased_shard == INFO_HOLO_SHARD_B) {
                        uint32_t h1 = sp_mod6(a1 + env + u1);
                        d1 = flow_eint_conj(sp_ame46_entry(a1, env, u1, h1));
                        row = ((size_t)u1 * 6U) + (size_t)h1;
                    } else if (erased_shard == INFO_HOLO_SHARD_G) {
                        uint32_t h1 = sp_mod6(a1 + u1 + env);
                        d1 = flow_eint_conj(sp_ame46_entry(a1, u1, env, h1));
                        row = ((size_t)u1 * 6U) + (size_t)h1;
                    } else {
                        uint32_t g1 = sp_mod6(6U + env - sp_mod6(a1 + u1));
                        d1 = flow_eint_conj(sp_ame46_entry(a1, u1, g1, env));
                        row = ((size_t)u1 * 6U) + (size_t)g1;
                    }
                    for (uint32_t u2 = 0U; u2 < 6U; ++u2) {
                        flow_eint_t d2 = {0, 0};
                        size_t col = 0U;
                        if (erased_shard == INFO_HOLO_SHARD_B) {
                            uint32_t h2 = sp_mod6(a2 + env + u2);
                            d2 = sp_ame46_entry(a2, env, u2, h2);
                            col = ((size_t)u2 * 6U) + (size_t)h2;
                        } else if (erased_shard == INFO_HOLO_SHARD_G) {
                            uint32_t h2 = sp_mod6(a2 + u2 + env);
                            d2 = sp_ame46_entry(a2, u2, env, h2);
                            col = ((size_t)u2 * 6U) + (size_t)h2;
                        } else {
                            uint32_t g2 = sp_mod6(6U + env - sp_mod6(a2 + u2));
                            d2 = sp_ame46_entry(a2, u2, g2, env);
                            col = ((size_t)u2 * 6U) + (size_t)g2;
                        }
                        flow_eint_t rho_ij = rho_surv[(row * 36U) + col];
                        flow_eint_t left = {0, 0};
                        if (!flow_eint_mul(d1, rho_ij, &left)) {
                            return false;
                        }
                        sp_eint_mac_i128(left, d2, &acc_re, &acc_om);
                    }
                }
            }
            int64_t r_re = 0;
            int64_t r_om = 0;
            int64_t q1_re = 0;
            int64_t q1_om = 0;
            int64_t q2_re = 0;
            int64_t q2_om = 0;
            size_t out_idx = ((size_t)a1 * 6U) + (size_t)a2;
            if (!sp_i128_to_i64(acc_re, &r_re) || !sp_i128_to_i64(acc_om, &r_om) ||
                !flow_div36_exact_i64(r_re, &q1_re) || !flow_div36_exact_i64(r_om, &q1_om) ||
                !flow_div36_exact_i64(q1_re, &q2_re) || !flow_div36_exact_i64(q1_om, &q2_om) ||
                !sp_div6_exact_i64(q2_re, &out_logical_rho[out_idx].re) ||
                !sp_div6_exact_i64(q2_om, &out_logical_rho[out_idx].om)) {
                return false;
            }
        }
    }
    return true;
}
