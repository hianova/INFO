/* SPDX-License-Identifier: MIT */
#include "info_neural_codec_ring0.h"

#include <assert.h>
#include <stdio.h>

int main(void) {
    assert(info_neural_codec_ring0_selftest() == 0);

    /* Null safety & capacity checks */
    uint8_t tiny[4];
    assert(info_neural_lossless_encode(NULL, 10u, tiny, sizeof(tiny)) == 0u);
    assert(info_neural_lossless_decode(NULL, 8u, NULL, 0u) == 0u);

    /* Bit-exact lossless edge cases (16-bit signed extremes & 10-bit step patterns) */
    int16_t edge_in[12] = {-32768, 32767, -32768, 0, 511, -512, 64, -64, 511, -512, 0, 123};
    uint8_t wire[256];
    int16_t edge_out[12];
    size_t elen = info_neural_lossless_encode(edge_in, 12u, wire, sizeof(wire));
    assert(elen > 8u);
    assert(info_neural_lossless_decode(wire, elen, edge_out, 12u) == 12u);
    for (size_t i = 0u; i < 12u; ++i) {
        assert(edge_in[i] == edge_out[i]);
    }

    /* Spike RD burst preservation + zero background */
    int16_t sig[256];
    int16_t dec[256];
    uint8_t swire[1024];
    for (size_t i = 0u; i < 256u; ++i) {
        sig[i] = (int16_t)((i % 2u == 0u) ? 2 : -2);
    }
    sig[120] = 350;
    sig[121] = -300;
    sig[122] = 180;

    info_neural_rd_stats_t st;
    size_t slen = info_neural_spike_rd_encode(sig, 256u, UINT32_C(80), 8u, 12u, swire, sizeof(swire), &st);
    assert(slen > 8u && slen < 128u);
    assert(st.burst_count == 1u);
    assert(info_neural_spike_rd_decode(swire, slen, dec, 256u) == 256u);
    for (size_t i = 112u; i <= 134u; ++i) {
        assert(dec[i] == sig[i]);
    }
    assert(dec[10] == 0 && dec[240] == 0);

    printf("  [INFO-NEURAL-CODEC-C17] PASS: lossless roundtrip + spike_rd event codec (Pure-GPR, zero-div)\n");
    return 0;
}
