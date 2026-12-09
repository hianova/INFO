/* SPDX-License-Identifier: MIT */
#ifndef INFO_NEURAL_CODEC_RING0_H
#define INFO_NEURAL_CODEC_RING0_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#define INFO_NEURAL_LOSSLESS_MAGIC UINT32_C(0x4E4C4C31) /* "NLL1" */
#define INFO_NEURAL_SPIKE_MAGIC    UINT32_C(0x4E535031) /* "NSP1" */

typedef struct {
    uint32_t total_samples;
    uint32_t active_samples;
    uint32_t spike_events;
    uint32_t burst_count;
    uint32_t encoded_bytes;
    uint32_t est_noise_q4;
} info_neural_rd_stats_t;

/* Bit-exact lossless AR(1) delta + adaptive Golomb-Rice encoder/decoder (Pure-GPR, zero-div). */
size_t info_neural_lossless_encode(const int16_t *samples,
                                   size_t n_samples,
                                   uint8_t *out_buf,
                                   size_t out_cap);

size_t info_neural_lossless_decode(const uint8_t *in_buf,
                                   size_t in_len,
                                   int16_t *out_samples,
                                   size_t max_samples);

/* Zero-float spike-preserving Rate-Distortion event encoder/decoder (Pure-GPR, O(1) RAM). */
size_t info_neural_spike_rd_encode(const int16_t *samples,
                                   size_t n_samples,
                                   uint32_t thresh_q4,
                                   uint32_t pre_pad,
                                   uint32_t post_pad,
                                   uint8_t *out_buf,
                                   size_t out_cap,
                                   info_neural_rd_stats_t *out_stats);

size_t info_neural_spike_rd_decode(const uint8_t *in_buf,
                                   size_t in_len,
                                   int16_t *out_samples,
                                   size_t max_samples);

int info_neural_codec_ring0_selftest(void);

#ifdef __cplusplus
}
#endif

#endif /* INFO_NEURAL_CODEC_RING0_H */
