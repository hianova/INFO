/* SPDX-License-Identifier: MIT */
#include "info_neural_codec_ring0.h"

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return ((uint64_t)ts.tv_sec * UINT64_C(1000000000)) + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage: %s <raw_int16_le.bin> [thresh_q4 ...]\n", argv[0]);
        return 2;
    }
    FILE *fp = fopen(argv[1], "rb");
    if (fp == NULL) {
        perror("fopen");
        return 1;
    }
    fseek(fp, 0L, SEEK_END);
    long fsz = ftell(fp);
    fseek(fp, 0L, SEEK_SET);
    if (fsz <= 0 || (fsz % 2L) != 0L) {
        fclose(fp);
        return 1;
    }
    size_t n_samples = (size_t)fsz / 2u;
    int16_t *samples = (int16_t *)malloc((size_t)fsz);
    int16_t *decoded = (int16_t *)malloc((size_t)fsz);
    size_t wire_cap = n_samples * 5u + 64u;
    uint8_t *wire = (uint8_t *)malloc(wire_cap);
    if (!samples || !decoded || !wire) {
        free(samples);
        free(decoded);
        free(wire);
        fclose(fp);
        return 1;
    }
    if (fread(samples, 2u, n_samples, fp) != n_samples) {
        free(samples);
        free(decoded);
        free(wire);
        fclose(fp);
        return 1;
    }
    fclose(fp);

    /* Lossless encode + roundtrip + timing (warm + measured) */
    size_t ll_bytes = info_neural_lossless_encode(samples, n_samples, wire, wire_cap);
    uint64_t t0 = now_ns();
    ll_bytes = info_neural_lossless_encode(samples, n_samples, wire, wire_cap);
    uint64_t t1 = now_ns();
    size_t ll_dec_n = info_neural_lossless_decode(wire, ll_bytes, decoded, n_samples);
    int ll_exact = (ll_dec_n == n_samples) ? 1 : 0;
    if (ll_exact) {
        for (size_t i = 0u; i < n_samples; ++i) {
            if (samples[i] != decoded[i]) {
                ll_exact = 0;
                break;
            }
        }
    }
    double ll_sec = (double)(t1 - t0) / 1e9;
    double ll_frame_ms = (ll_sec * 1000.0) * (20480.0 / (double)n_samples);

    printf("{\"n_samples\":%zu,\"lossless\":{\"bytes\":%zu,\"exact_roundtrip\":%d,\"frame_1024ch_1ms_ms\":%.4f},\"spike_rd\":[",
           n_samples, ll_bytes, ll_exact, ll_frame_ms);

    int n_thresh = argc - 2;
    uint32_t default_thresh[4] = {64u, 80u, 96u, 128u};
    int count = (n_thresh > 0) ? n_thresh : 4;
    for (int ti = 0; ti < count; ++ti) {
        uint32_t tq4 = (n_thresh > 0) ? (uint32_t)strtoul(argv[2 + ti], NULL, 10) : default_thresh[ti];
        info_neural_rd_stats_t st;
        uint64_t r0 = now_ns();
        size_t rbytes = info_neural_spike_rd_encode(samples, n_samples, tq4, 16u, 16u, wire, wire_cap, &st);
        uint64_t r1 = now_ns();
        size_t rdec = info_neural_spike_rd_decode(wire, rbytes, decoded, n_samples);
        int rd_ok = (rdec == n_samples && rbytes > 0u) ? 1 : 0;
        double rd_frame_ms = (((double)(r1 - r0) / 1e9) * 1000.0) * (20480.0 / (double)n_samples);
        printf("%s{\"thresh_q4\":%u,\"bytes\":%zu,\"active_samples\":%u,\"spike_events\":%u,\"burst_count\":%u,\"est_noise_q4\":%u,\"decode_ok\":%d,\"frame_1024ch_1ms_ms\":%.4f}",
               (ti > 0) ? "," : "", tq4, rbytes, st.active_samples, st.spike_events, st.burst_count, st.est_noise_q4, rd_ok, rd_frame_ms);
    }
    printf("]}\n");

    free(samples);
    free(decoded);
    free(wire);
    return ll_exact ? 0 : 1;
}
