/* SPDX-License-Identifier: MIT */
#include "info_neural_codec_ring0.h"

typedef struct {
    uint8_t *buf;
    size_t cap;
    size_t byte_pos;
    uint32_t acc;
    uint32_t bits;
    bool overflow;
} nc_bitwriter_t;

typedef struct {
    const uint8_t *buf;
    size_t len;
    size_t byte_pos;
    uint32_t acc;
    uint32_t bits;
    bool underflow;
} nc_bitreader_t;

static void nc_bw_init(nc_bitwriter_t *bw, uint8_t *buf, size_t cap) {
    bw->buf = buf;
    bw->cap = cap;
    bw->byte_pos = 0u;
    bw->acc = 0u;
    bw->bits = 0u;
    bw->overflow = false;
}

static void nc_bw_write_bits(nc_bitwriter_t *bw, uint32_t val, uint32_t nbits) {
    if (bw->overflow || nbits == 0u) {
        return;
    }
    uint32_t mask = (nbits >= 32u) ? UINT32_C(0xFFFFFFFF) : ((UINT32_C(1) << nbits) - 1u);
    uint64_t combined = ((uint64_t)bw->acc) | (((uint64_t)(val & mask)) << bw->bits);
    uint32_t total = bw->bits + nbits;
    while (total >= 8u) {
        if (bw->byte_pos >= bw->cap) {
            bw->overflow = true;
            return;
        }
        bw->buf[bw->byte_pos++] = (uint8_t)(combined & UINT64_C(0xFF));
        combined >>= 8u;
        total -= 8u;
    }
    bw->acc = (uint32_t)combined;
    bw->bits = total;
}

static bool nc_bw_flush(nc_bitwriter_t *bw) {
    if (bw->overflow) {
        return false;
    }
    if (bw->bits > 0u) {
        if (bw->byte_pos >= bw->cap) {
            bw->overflow = true;
            return false;
        }
        bw->buf[bw->byte_pos++] = (uint8_t)(bw->acc & UINT32_C(0xFF));
        bw->acc = 0u;
        bw->bits = 0u;
    }
    return true;
}

static void nc_br_init(nc_bitreader_t *br, const uint8_t *buf, size_t len) {
    br->buf = buf;
    br->len = len;
    br->byte_pos = 0u;
    br->acc = 0u;
    br->bits = 0u;
    br->underflow = false;
}

static uint32_t nc_br_read_bits(nc_bitreader_t *br, uint32_t nbits) {
    if (br->underflow || nbits == 0u) {
        return 0u;
    }
    uint64_t combined = (uint64_t)br->acc;
    uint32_t total = br->bits;
    while (total < nbits) {
        if (br->byte_pos >= br->len) {
            br->underflow = true;
            return 0u;
        }
        combined |= ((uint64_t)br->buf[br->byte_pos++]) << total;
        total += 8u;
    }
    uint32_t mask = (nbits >= 32u) ? UINT32_C(0xFFFFFFFF) : ((UINT32_C(1) << nbits) - 1u);
    uint32_t out = (uint32_t)(combined & (uint64_t)mask);
    br->acc = (uint32_t)(combined >> nbits);
    br->bits = total - nbits;
    return out;
}

static uint32_t nc_read_u32_le(const uint8_t *p) {
    return ((uint32_t)p[0]) |
           (((uint32_t)p[1]) << 8u) |
           (((uint32_t)p[2]) << 16u) |
           (((uint32_t)p[3]) << 24u);
}

static void nc_write_u32_le(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & UINT32_C(0xFF));
    p[1] = (uint8_t)((v >> 8u) & UINT32_C(0xFF));
    p[2] = (uint8_t)((v >> 16u) & UINT32_C(0xFF));
    p[3] = (uint8_t)((v >> 24u) & UINT32_C(0xFF));
}

static uint32_t nc_zigzag(int32_t d) {
    return (d >= 0) ? (((uint32_t)d) << 1u) : ((((uint32_t)(-d)) << 1u) - 1u);
}

static int32_t nc_unzigzag(uint32_t u) {
    uint32_t half = u >> 1u;
    return ((u & 1u) != 0u) ? (-(int32_t)half - 1) : (int32_t)half;
}

static uint32_t nc_choose_k(uint32_t ema_u_q4) {
    uint32_t avg = ema_u_q4 >> 4u;
    uint32_t k = 0u;
    while (k < 12u && (UINT32_C(1) << k) < avg) {
        k += 1u;
    }
    return k;
}

static void nc_gr_encode_sample(nc_bitwriter_t *bw, uint32_t u, uint32_t *ema_u_q4) {
    uint32_t k = nc_choose_k(*ema_u_q4);
    uint32_t q = u >> k;
    if (q < 15u) {
        if (q > 0u) {
            nc_bw_write_bits(bw, (UINT32_C(1) << q) - 1u, q);
        }
        nc_bw_write_bits(bw, 0u, 1u);
        if (k > 0u) {
            nc_bw_write_bits(bw, u & ((UINT32_C(1) << k) - 1u), k);
        }
    } else {
        /* 15 one-bits escape + exact 17-bit zigzag value (covers full int16 delta range). */
        nc_bw_write_bits(bw, UINT32_C(0x7FFF), 15u);
        nc_bw_write_bits(bw, u, 17u);
    }
    uint32_t cur = *ema_u_q4;
    *ema_u_q4 = cur - (cur >> 4u) + u;
}

static uint32_t nc_gr_decode_sample(nc_bitreader_t *br, uint32_t *ema_u_q4) {
    uint32_t k = nc_choose_k(*ema_u_q4);
    uint32_t q = 0u;
    while (q < 15u) {
        uint32_t bit = nc_br_read_bits(br, 1u);
        if (br->underflow) {
            return 0u;
        }
        if (bit == 0u) {
            break;
        }
        q += 1u;
    }
    uint32_t u = 0u;
    if (q == 15u) {
        u = nc_br_read_bits(br, 17u);
    } else {
        uint32_t rem = (k > 0u) ? nc_br_read_bits(br, k) : 0u;
        u = (q << k) | rem;
    }
    uint32_t cur = *ema_u_q4;
    *ema_u_q4 = cur - (cur >> 4u) + u;
    return u;
}

static void nc_write_varint(nc_bitwriter_t *bw, uint32_t v) {
    uint32_t x = v;
    for (uint32_t step = 0u; step < 5u; ++step) {
        uint32_t low = x & UINT32_C(0x7F);
        x >>= 7u;
        if (x != 0u) {
            nc_bw_write_bits(bw, low | UINT32_C(0x80), 8u);
        } else {
            nc_bw_write_bits(bw, low, 8u);
            return;
        }
    }
}

static uint32_t nc_read_varint(nc_bitreader_t *br) {
    uint32_t val = 0u;
    uint32_t shift = 0u;
    for (uint32_t step = 0u; step < 5u; ++step) {
        uint32_t b = nc_br_read_bits(br, 8u);
        if (br->underflow) {
            return 0u;
        }
        val |= (b & UINT32_C(0x7F)) << shift;
        if ((b & UINT32_C(0x80)) == 0u) {
            return val;
        }
        shift += 7u;
    }
    return val;
}

size_t info_neural_lossless_encode(const int16_t *samples,
                                   size_t n_samples,
                                   uint8_t *out_buf,
                                   size_t out_cap) {
    if (out_buf == NULL || out_cap < 8u || (n_samples > 0u && samples == NULL)) {
        return 0u;
    }
    if (n_samples > UINT32_C(0xFFFFFFFF)) {
        return 0u;
    }
    nc_write_u32_le(out_buf, INFO_NEURAL_LOSSLESS_MAGIC);
    nc_write_u32_le(out_buf + 4u, (uint32_t)n_samples);
    if (n_samples == 0u) {
        return 8u;
    }

    nc_bitwriter_t bw;
    nc_bw_init(&bw, out_buf + 8u, out_cap - 8u);
    int32_t prev = 0;
    uint32_t ema_u_q4 = UINT32_C(64) << 4u;
    for (size_t i = 0u; i < n_samples; ++i) {
        int32_t cur = (int32_t)samples[i];
        int32_t delta = cur - prev;
        nc_gr_encode_sample(&bw, nc_zigzag(delta), &ema_u_q4);
        if (bw.overflow) {
            return 0u;
        }
        prev = cur;
    }
    if (!nc_bw_flush(&bw)) {
        return 0u;
    }
    return 8u + bw.byte_pos;
}

size_t info_neural_lossless_decode(const uint8_t *in_buf,
                                   size_t in_len,
                                   int16_t *out_samples,
                                   size_t max_samples) {
    if (in_buf == NULL || in_len < 8u) {
        return 0u;
    }
    if (nc_read_u32_le(in_buf) != INFO_NEURAL_LOSSLESS_MAGIC) {
        return 0u;
    }
    uint32_t n_samples = nc_read_u32_le(in_buf + 4u);
    if ((size_t)n_samples > max_samples) {
        return 0u;
    }
    if (n_samples == 0u) {
        return 0u;
    }
    if (out_samples == NULL) {
        return 0u;
    }

    nc_bitreader_t br;
    nc_br_init(&br, in_buf + 8u, in_len - 8u);
    int32_t prev = 0;
    uint32_t ema_u_q4 = UINT32_C(64) << 4u;
    for (uint32_t i = 0u; i < n_samples; ++i) {
        uint32_t u = nc_gr_decode_sample(&br, &ema_u_q4);
        if (br.underflow) {
            return 0u;
        }
        prev += nc_unzigzag(u);
        out_samples[i] = (int16_t)prev;
    }
    return (size_t)n_samples;
}

static uint32_t nc_abs_hp(const int16_t *samples, size_t idx) {
    if (idx == 0u) {
        int32_t v = (int32_t)samples[0];
        return (uint32_t)((v >= 0) ? v : -v);
    }
    int32_t d = (int32_t)samples[idx] - (int32_t)samples[idx - 1u];
    return (uint32_t)((d >= 0) ? d : -d);
}

static uint32_t nc_warmup_noise_ema(const int16_t *samples, size_t n_samples) {
    /* Seed EMA from minimum of initial 32-sample slice to avoid bias if slice 0 has a spike. */
    size_t warm = (n_samples < 64u) ? n_samples : 64u;
    if (warm == 0u) {
        return UINT32_C(1) << 7u;
    }
    uint32_t sum = 0u;
    for (size_t i = 0u; i < warm; ++i) {
        sum += nc_abs_hp(samples, i);
    }
    /* Approximate sum / 64 scaled up by 128 via sum << 1 when warm==64; safe loop for smaller n. */
    if (warm == 64u) {
        uint32_t seed = sum << 1u;
        return (seed < UINT32_C(128)) ? UINT32_C(128) : seed;
    }
    uint32_t seed = UINT32_C(128);
    for (size_t i = 0u; i < warm; ++i) {
        seed = seed - (seed >> 7u) + nc_abs_hp(samples, i);
    }
    return (seed < UINT32_C(128)) ? UINT32_C(128) : seed;
}

size_t info_neural_spike_rd_encode(const int16_t *samples,
                                   size_t n_samples,
                                   uint32_t thresh_q4,
                                   uint32_t pre_pad,
                                   uint32_t post_pad,
                                   uint8_t *out_buf,
                                   size_t out_cap,
                                   info_neural_rd_stats_t *out_stats) {
    if (out_buf == NULL || out_cap < 8u || (n_samples > 0u && samples == NULL)) {
        return 0u;
    }
    if (n_samples > UINT32_C(0xFFFFFFFF)) {
        return 0u;
    }

    nc_write_u32_le(out_buf, INFO_NEURAL_SPIKE_MAGIC);
    nc_write_u32_le(out_buf + 4u, (uint32_t)n_samples);

    info_neural_rd_stats_t st;
    st.total_samples = (uint32_t)n_samples;
    st.active_samples = 0u;
    st.spike_events = 0u;
    st.burst_count = 0u;
    st.encoded_bytes = 8u;
    st.est_noise_q4 = 0u;

    if (n_samples == 0u) {
        if (out_stats != NULL) {
            *out_stats = st;
        }
        return 8u;
    }

    nc_bitwriter_t bw;
    nc_bw_init(&bw, out_buf + 8u, out_cap - 8u);

    uint32_t ema_hp = nc_warmup_noise_ema(samples, n_samples);
    uint32_t ema_u_q4 = UINT32_C(64) << 4u;
    size_t pos = 0u;

    /* Streaming O(1)-memory interval coalescer over [pos, n_samples). */
    while (pos < n_samples) {
        size_t trig = n_samples;
        uint32_t cur_ema = ema_hp;
        for (size_t scan = pos; scan < n_samples; ++scan) {
            uint32_t hp = nc_abs_hp(samples, scan);
            uint32_t avg = cur_ema >> 7u;
            if (avg == 0u) {
                avg = 1u;
            }
            if ((hp << 4u) > (thresh_q4 * avg)) {
                trig = scan;
                ema_hp = cur_ema;
                break;
            }
            /* Only absorb non-spike background samples into noise floor estimate. */
            cur_ema = cur_ema - (cur_ema >> 7u) + hp;
            ema_hp = cur_ema;
        }

        if (trig >= n_samples) {
            /* Remaining tail is pure background noise -> flush trailing skip. */
            uint32_t skip = (uint32_t)(n_samples - pos);
            nc_write_varint(&bw, skip);
            nc_write_varint(&bw, 0u);
            pos = n_samples;
            break;
        }

        size_t b_start = (trig > (size_t)pre_pad) ? (trig - (size_t)pre_pad) : 0u;
        if (b_start < pos) {
            b_start = pos;
        }
        size_t b_end = trig + (size_t)post_pad + 1u;
        if (b_end > n_samples) {
            b_end = n_samples;
        }
        st.spike_events += 1u;

        /* Extend burst while subsequent spikes occur within [b_start, b_end + pre_pad]. */
        size_t merge_scan = trig + 1u;
        while (merge_scan < n_samples) {
            size_t look_limit = b_end + (size_t)pre_pad;
            if (look_limit > n_samples) {
                look_limit = n_samples;
            }
            if (merge_scan >= look_limit) {
                break;
            }
            uint32_t hp = nc_abs_hp(samples, merge_scan);
            uint32_t avg = ema_hp >> 7u;
            if (avg == 0u) {
                avg = 1u;
            }
            if ((hp << 4u) > (thresh_q4 * avg)) {
                st.spike_events += 1u;
                size_t cand_end = merge_scan + (size_t)post_pad + 1u;
                if (cand_end > n_samples) {
                    cand_end = n_samples;
                }
                if (cand_end > b_end) {
                    b_end = cand_end;
                }
            }
            merge_scan += 1u;
        }

        uint32_t skip_len = (uint32_t)(b_start - pos);
        uint32_t act_len = (uint32_t)(b_end - b_start);
        nc_write_varint(&bw, skip_len);
        nc_write_varint(&bw, act_len);

        int32_t prev = 0;
        for (size_t j = b_start; j < b_end; ++j) {
            int32_t cur = (int32_t)samples[j];
            nc_gr_encode_sample(&bw, nc_zigzag(cur - prev), &ema_u_q4);
            if (bw.overflow) {
                return 0u;
            }
            prev = cur;
        }

        st.burst_count += 1u;
        st.active_samples += act_len;
        pos = b_end;
    }

    if (!nc_bw_flush(&bw)) {
        return 0u;
    }

    st.encoded_bytes = (uint32_t)(8u + bw.byte_pos);
    st.est_noise_q4 = (ema_hp >> 3u); /* (ema_hp >> 7) << 4 */
    if (out_stats != NULL) {
        *out_stats = st;
    }
    return (size_t)st.encoded_bytes;
}

size_t info_neural_spike_rd_decode(const uint8_t *in_buf,
                                   size_t in_len,
                                   int16_t *out_samples,
                                   size_t max_samples) {
    if (in_buf == NULL || in_len < 8u) {
        return 0u;
    }
    if (nc_read_u32_le(in_buf) != INFO_NEURAL_SPIKE_MAGIC) {
        return 0u;
    }
    uint32_t n_samples = nc_read_u32_le(in_buf + 4u);
    if ((size_t)n_samples > max_samples) {
        return 0u;
    }
    if (n_samples == 0u) {
        return 0u;
    }
    if (out_samples == NULL) {
        return 0u;
    }

    nc_bitreader_t br;
    nc_br_init(&br, in_buf + 8u, in_len - 8u);
    uint32_t ema_u_q4 = UINT32_C(64) << 4u;
    size_t pos = 0u;

    while (pos < (size_t)n_samples) {
        uint32_t skip_len = nc_read_varint(&br);
        uint32_t act_len = nc_read_varint(&br);
        if (br.underflow || pos + (size_t)skip_len + (size_t)act_len > (size_t)n_samples) {
            return 0u;
        }
        for (uint32_t k = 0u; k < skip_len; ++k) {
            out_samples[pos++] = 0;
        }
        int32_t prev = 0;
        for (uint32_t k = 0u; k < act_len; ++k) {
            uint32_t u = nc_gr_decode_sample(&br, &ema_u_q4);
            if (br.underflow) {
                return 0u;
            }
            prev += nc_unzigzag(u);
            out_samples[pos++] = (int16_t)prev;
        }
    }
    return pos;
}

int info_neural_codec_ring0_selftest(void) {
    int16_t raw[64];
    int16_t dec[64];
    uint8_t wire[512];
    for (uint32_t i = 0u; i < 64u; ++i) {
        raw[i] = (i == 32u || i == 33u) ? (int16_t)420 : (int16_t)((int32_t)(i & 3u) - 1);
    }
    size_t enc_len = info_neural_lossless_encode(raw, 64u, wire, sizeof(wire));
    if (enc_len == 0u) {
        return 1;
    }
    if (info_neural_lossless_decode(wire, enc_len, dec, 64u) != 64u) {
        return 2;
    }
    for (uint32_t i = 0u; i < 64u; ++i) {
        if (raw[i] != dec[i]) {
            return 3;
        }
    }

    info_neural_rd_stats_t st;
    size_t rd_len = info_neural_spike_rd_encode(raw, 64u, UINT32_C(96), 4u, 8u, wire, sizeof(wire), &st);
    if (rd_len == 0u || st.spike_events == 0u) {
        return 4;
    }
    if (info_neural_spike_rd_decode(wire, rd_len, dec, 64u) != 64u) {
        return 5;
    }
    if (dec[32] != 420 || dec[33] != 420) {
        return 6;
    }
    return 0;
}
