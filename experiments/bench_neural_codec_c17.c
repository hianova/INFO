/* SPDX-License-Identifier: MIT */
#include "info_neural_codec_ring0.h"
#include "info_superpos_ring0.h"

#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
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
    printf("],\"isp1\":");
    {
        info_dualbasis_stats_t isp_st;
        memset(&isp_st, 0, sizeof(isp_st));
        size_t isp_bytes = info_dualbasis_encode(samples, n_samples, wire, wire_cap, &isp_st);
        uint64_t p0 = now_ns();
        isp_bytes = info_dualbasis_encode(samples, n_samples, wire, wire_cap, &isp_st);
        uint64_t p1 = now_ns();
        size_t isp_dec_n = info_dualbasis_decode(wire, isp_bytes, decoded, n_samples);
        int isp_exact = (isp_bytes > 0u && isp_dec_n == n_samples) ? 1 : 0;
        if (isp_exact) {
            for (size_t i = 0u; i < n_samples; ++i) {
                if (samples[i] != decoded[i]) {
                    isp_exact = 0;
                    break;
                }
            }
        }
        double isp_frame_ms = (((double)(p1 - p0) / 1e9) * 1000.0) * (20480.0 / (double)n_samples);
        printf("{\"bytes\":%zu,\"exact_roundtrip\":%d,\"blocks_total\":%u,\"blocks_time\":%u,\"blocks_walsh\":%u,\"blocks_gint\":%u,\"blocks_raw\":%u,\"blocks_comb\":%u,\"frame_1024ch_1ms_ms\":%.4f}",
               isp_bytes, isp_exact, isp_st.n_blocks, isp_st.blocks_time, isp_st.blocks_walsh,
               isp_st.blocks_gint, isp_st.blocks_raw, isp_st.blocks_comb, isp_frame_ms);
    }

    printf(",\"isc1\":[");
    {
        const uint32_t stage_cfgs[2] = {2u, 4u};
        for (int ci = 0; ci < 2; ++ci) {
            uint32_t n_stages = stage_cfgs[ci];
            uint32_t log2_m = 3u;
            info_codebook_stats_t cst;
            memset(&cst, 0, sizeof(cst));
            size_t cbytes = info_codebook_encode(samples, n_samples, UINT64_C(0x494E464F4E455552),
                                                 n_stages, log2_m, wire, wire_cap, &cst);
            uint64_t c0 = now_ns();
            cbytes = info_codebook_encode(samples, n_samples, UINT64_C(0x494E464F4E455552),
                                          n_stages, log2_m, wire, wire_cap, &cst);
            uint64_t c1 = now_ns();
            size_t cdec = info_codebook_decode(wire, cbytes, decoded, n_samples);
            int c_ok = (cbytes > 0u && cdec == n_samples) ? 1 : 0;
            double snr_db = 0.0;
            double rmse = 0.0;
            if (c_ok && n_samples > 0u) {
                double sig_e = 0.0;
                double err_e = 0.0;
                for (size_t i = 0u; i < n_samples; ++i) {
                    double s = (double)samples[i];
                    double e = (double)samples[i] - (double)decoded[i];
                    sig_e += s * s;
                    err_e += e * e;
                }
                rmse = sqrt(err_e / (double)n_samples);
                if (err_e > 0.0 && sig_e > 0.0) {
                    snr_db = 10.0 * log10(sig_e / err_e);
                } else if (err_e == 0.0 && sig_e > 0.0) {
                    snr_db = 99.99;
                }
            }
            double c_frame_ms = (((double)(c1 - c0) / 1e9) * 1000.0) * (20480.0 / (double)n_samples);
            printf("%s{\"stages\":%u,\"log2_m\":%u,\"bytes\":%zu,\"active_stages\":%u,\"raw_energy_l2\":%llu,\"resid_energy_l2\":%llu,\"energy_monotone_ok\":%d,\"decode_ok\":%d,\"rmse\":%.3f,\"snr_db\":%.2f,\"frame_1024ch_1ms_ms\":%.4f}",
                   (ci > 0) ? "," : "", n_stages, log2_m, cbytes, cst.active_stages,
                   (unsigned long long)cst.raw_energy_l2, (unsigned long long)cst.resid_energy_l2,
                   cst.energy_monotone_ok ? 1 : 0, c_ok, rmse, snr_db, c_frame_ms);
        }
    }
    printf("]}\n");

    free(samples);
    free(decoded);
    free(wire);
    return ll_exact ? 0 : 1;
}
