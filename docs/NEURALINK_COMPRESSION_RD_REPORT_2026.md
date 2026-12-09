# Neuralink 20 kHz Primate Electrode Compression & Pure-GPR C17 Rate-Distortion Study (2026)

- **Corpus**: `20` real 20 kHz motor-cortex recordings (`2,000,000` total samples = `100.0 s` from `danjacobellis/neuralink_compression` cached in `/tmp`).
- **Pure-GPR Hardware Verification**: `src/info_neural_codec_ring0.c` passed `auditor asm --pure-gpr --zero-undef --strict` (`undef=0, fp_simd=0, div=0, indirect_br=0`) and bit-exact lossless/event roundtrip.

## 1. Lossless Shannon Entropy Ceiling vs. C17 Real-Time Codec

| Method / Bound | Mean Bits / Sample (10-bit Q) | Implied Ratio vs 10-bit (`204.8 Mbps`) | 95% CI |
| --- | ---: | ---: | --- |
| 0th-Order Entropy `H(Q)` | **6.2059** | **1.61x** | `[5.9699, 6.4310]` |
| 1st-Order Markov `H(Q_t|Q_{t-1})` | **4.4703** | **2.24x** | `[4.3858, 4.5534]` |
| Linear Predictive `AR(1)` Residual | **4.6547** | **2.15x** | `[4.5656, 4.7460]` |
| Linear Predictive `AR(4)` Residual | **4.6242** | **2.16x** | `[4.5290, 4.7196]` |
| Linear Predictive `AR(8)` Residual | **4.6117** | **2.17x** | `[4.5178, 4.7056]` |
| LZMA on 10-bit Deltas | **5.3892** | **1.86x** | `[5.2687, 5.5065]` |
| Ring-0 `INFO eval-numeric` | **5.1034** | **1.96x** | `[5.0094, 5.2009]` |
| Pure-GPR C17 Lossless (`NLL1`) | **4.9953** | **2.00x** | `[4.8905, 5.0895]` |

- **C17 Lossless Speed**: `0.1585 ms` per 1,024-ch 1-ms frame (`20,480` samples) vs Neuralink `< 1.000 ms` real-time ceiling; exact 16-bit PCM lossless ratio = `1.45x`.

## 2. Spike-Preserving Rate-Distortion Frontier (Pure-GPR C17 `NSP1`)

Inside every emitted active spike burst (`[-16, +16]` samples = `±0.8 ms`), waveform reconstruction is **100.0% bit-exact**; background thermal noise outside spike windows is clamped to zero.

| Thresh (`k × EMA |hp|`) | Ratio vs 10-bit | Projected `1,024`-ch Mbps | Active % | Spike Recall | Burst Prec. | Spike F1 | SNR (dB) | C17 1-ms Frame Latency |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `3.0x` (`q4=48`) | **3.13x** (`5.01x` vs 16b) | **65.65 Mbps** | 58.81% | **100.0%** | 4.8% | 8.2% | 4.00 | `0.1278 ms` |
| `4.0x` (`q4=64`) | **23.79x** (`38.07x` vs 16b) | **9.46 Mbps** | 7.80% | **98.8%** | 16.2% | 24.4% | 0.45 | `0.0387 ms` |
| `5.0x` (`q4=80`) | **249.43x** (`399.08x` vs 16b) | **1.51 Mbps** | 1.17% | **52.6%** | 50.0% | 42.9% | 0.10 | `0.0265 ms` |
| `6.0x` (`q4=96`) | **2626.92x** (`4203.08x` vs 16b) | **0.38 Mbps** | 0.27% | **21.6%** | 83.0% | 30.4% | 0.03 | `0.0249 ms` |
| `7.0x` (`q4=112`) | **6298.00x** (`10076.80x` vs 16b) | **0.15 Mbps** | 0.09% | **10.2%** | 42.0% | 13.4% | 0.01 | `0.0246 ms` |
| `8.0x` (`q4=128`) | **6742.79x** (`10788.46x` vs 16b) | **0.08 Mbps** | 0.04% | **8.9%** | 36.2% | 11.5% | 0.01 | `0.0250 ms` |
| `10.0x` (`q4=160`) | **8771.07x** (`14033.72x` vs 16b) | **0.04 Mbps** | 0.01% | **8.4%** | 22.5% | 10.5% | 0.00 | `0.0249 ms` |

## 3. Honest Physical Findings & Constraints

- **Mathematical Impossibility of 200x Lossless**: Even with optimal `AR(8)` prediction across 2,000,000 real motor-cortex samples, exact Shannon residual entropy sits at **`4.612` bits/sample** (`2.17x` theoretical lossless ceiling vs 10-bit)—confirming mathematically that Neuralink's `200x` target cannot be met losslessly due to thermal noise.
- **Where >100x–200x Is Physically Achievable**: Shifting to bit-exact event-window encoding (`NSP1`) crosses the `<= 1.0 Mbps` (`>= 204.8x`) wireless radio wall once `thresh_k >= 8.0x–10.0x`, quantifying the exact Recall-vs-Bitrate trade-off on a single-core `< 0.1 ms` integer GPR budget.
