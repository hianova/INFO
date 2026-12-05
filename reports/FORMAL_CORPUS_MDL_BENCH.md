# Formal Corpus Proof-DAG & MDL Benchmark

- Generated: `2026-12-05 21:48:39Z`
- Engines: `.infp v2` (Ring-0 `INF1` + `info_decomp` SHA-256 verified), `info_eval_fast_mdl` (`build/info eval-bpb --fast`), `info_lean_distill` (kernel `Expr` DAG + De Bruijn α-canonicalization), and `INF2` streaming (`build/info compress --stream` + `build/info_decomp`)
- Pure-Init vs Mathlib boundary: `INFO` / `nature` Lean modules have **0 Mathlib**, **0 sorry**, **0 axiom**, **0 native_decide**, whereas both external corpora are Mathlib-dependent source trees without precompiled `.olean` artifacts locally.

## 1. Executive Cross-Corpus Summary

| Corpus | TCB / Deps | Files | Source Bytes | Theorems / Defs | `sorry` / `axiom` | `info_eval_fast_mdl` (`bpb`, Speed) | α-Canon `fast_mdl` (`bpb`) | `gzip -9` | `lzma -9` | Kernel `.infp v2` / `INF2` |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| **`nature` (`Info.Theory`)** | Pure-Init (`0` Mathlib) | 6 | 107,594 | 164 / 73 | 0 / 0 | 34,032.0 B (`2.530`, `5.2 MB/s`) | 18,288.2 B (`1.360`) | 27,477 B | 24,960 B | `.infp v2` = **54,180 B** (`10.77x` vs JSON, SHA-256 OK) |
| **`nature` (11 compiled modules)** | Pure-Init (`0` Mathlib) | 33 | 675,944 | 914 / 821 | 0 / 0 | — | — | — | — | Σ `.infp v2` = **576,331 B** (`13.73x` vs 7,915,079 B JSON) |
| **DeepMind `PaperLib/KC`** | Mathlib (`51` imports, `0` `.olean`) | 27 | 1,266,442 | 1,495 / 287 | 0 / 0 | 332,925.1 B (`2.103`, `2.8 MB/s`) | 177,032.6 B (`1.118`) | 242,312 B | 177,572 B | `INF2` = **154,336 B** (`0.975` bpb, SHA-256 OK) |
| **OpenAI `SubexponentialSAT`** | Mathlib (`74` imports, `0` `.olean`) | 3,977 | 35,509,858 | 33,421 / 23,955 | 0 / 0 | 10,082,724.9 B (`2.271`, `5.2 MB/s`) | 6,148,569.6 B (`1.385`) | 6,749,606 B | 4,405,356 B | `Subexp INF2` = **469,105 B** (`0.937` bpb, SHA-256 OK) |

## 2. Local `nature` Pure-Init Lean Modules (`.infp v2` + `info_lean_distill` + `info_eval_fast_mdl`)

### 2a. Lossless `.infp v2` Kernel Proof-DAG Compression (`info_decomp` SHA-256 Exact)

| Module | `.olean` Family | Canonical DAG JSON | `gzip -9` | `lzma -9` | `.infp v1` | `.infp v2` | Hot Macros | Ratio vs JSON | vs `lzma -9` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Info.Theory` | 19,222,680 B | 583,769 B | 144,228 B | 103,340 B | 75,162 B | **54,180 B** | 1124 | `10.77x` | `+47.6%` |
| `Flow.Math` | 10,007,576 B | 601,162 B | 152,416 B | 108,604 B | 79,227 B | **54,205 B** | 1164 | `11.09x` | `+50.1%` |
| `Sound.Theory` | 11,915,816 B | 1,789,020 B | 419,182 B | 281,528 B | 213,356 B | **125,665 B** | 3145 | `14.24x` | `+55.4%` |
| `Phy.Noether` | 17,699,616 B | 2,582,552 B | 600,950 B | 371,932 B | 289,805 B | **132,723 B** | 5396 | `19.46x` | `+64.3%` |
| `Math.ProofComplexity` | 23,635,328 B | 1,161,282 B | 281,931 B | 200,564 B | 148,082 B | **98,457 B** | 1933 | `11.79x` | `+50.9%` |
| `VerifyCore` | 738,920 B | 95,378 B | 25,586 B | 18,360 B | 13,156 B | **9,846 B** | 230 | `9.69x` | `+46.4%` |
| `Meta.MetaKernel` | 2,711,216 B | 46,752 B | 13,603 B | 10,276 B | 7,322 B | **5,742 B** | 125 | `8.14x` | `+44.1%` |
| `Lex.LexSoundness` | 342,568 B | 38,703 B | 11,177 B | 8,544 B | 6,202 B | **4,903 B** | 97 | `7.89x` | `+42.6%` |
| `EleCert` | 1,762,328 B | 272,984 B | 74,758 B | 53,872 B | 36,956 B | **25,702 B** | 526 | `10.62x` | `+52.3%` |
| `EconCert` | 3,899,528 B | 586,433 B | 152,756 B | 108,284 B | 75,189 B | **50,015 B** | 1174 | `11.73x` | `+53.8%` |
| `ChemCert` | 1,317,896 B | 157,044 B | 43,075 B | 30,596 B | 20,964 B | **14,893 B** | 342 | `10.54x` | `+51.3%` |

### 2b. `info_lean_distill` Kernel Proof-DAG Audit & `info_eval_fast_mdl` Source Telemetry

| Module | Decls | Dead | Tree Nodes | DAG Nodes | Share Ratio | Raw Expr MDL | α-Expr MDL | Clones | Source Bytes | `fast_mdl` (`bpb`) | α-Canon `fast_mdl` (`bpb`) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Info.Theory` | 295 | 59 | 22,084,278 | 137,648 | `160.44x` | 125,384.8 B | 119,030.1 B | 7 | 107,600 B | 34,032.0 B (`2.530`) | 18,288.2 B (`1.360`) |
| `Flow.Math` | 299 | 65 | 4,929,325 | 89,627 | `55.00x` | 96,806.1 B | 91,217.2 B | 11 | 145,734 B | 46,319.1 B (`2.543`) | 24,356.3 B (`1.337`) |
| `Sound.Theory` | 662 | 192 | 16,465,758 | 119,868 | `137.37x` | 109,958.4 B | 102,528.3 B | 1 | 138,436 B | 43,458.8 B (`2.511`) | 20,830.7 B (`1.204`) |
| `Phy.Noether` | 316 | 30 | 8,712,407,284 | 203,680 | `42774.98x` | 92,687.5 B | 88,912.8 B | 13 | 165,928 B | 46,248.9 B (`2.230`) | 31,924.3 B (`1.539`) |
| `Math.ProofComplexity` | 568 | 105 | 17,045,022 | 157,617 | `108.14x` | 167,236.0 B | 160,164.1 B | 3 | 77,067 B | 23,365.2 B (`2.425`) | 14,979.4 B (`1.555`) |
| `VerifyCore` | 67 | 32 | 5,911,320 | 18,151 | `325.67x` | 14,272.6 B | 12,784.0 B | 1 | 11,847 B | 4,080.5 B (`2.755`) | 1,781.7 B (`1.203`) |
| `Meta.MetaKernel` | 33 | 0 | 953,598 | 9,390 | `101.55x` | 9,419.9 B | 8,205.9 B | 1 | 7,611 B | 2,678.6 B (`2.816`) | 1,379.8 B (`1.450`) |
| `Lex.LexSoundness` | 35 | 0 | 1,014,266 | 8,943 | `113.41x` | 9,061.0 B | 7,761.0 B | 0 | 6,748 B | 2,515.5 B (`2.982`) | 1,241.6 B (`1.472`) |
| `EleCert` | 50 | 4 | 3,876,905 | 47,332 | `81.91x` | 54,782.7 B | 51,912.7 B | 1 | 8,759 B | 3,020.1 B (`2.758`) | 1,419.2 B (`1.296`) |
| `EconCert` | 117 | 1 | 6,236,903 | 119,568 | `52.16x` | 130,849.1 B | 126,037.3 B | 2 | 6,247 B | 2,305.4 B (`2.952`) | 830.9 B (`1.064`) |
| `ChemCert` | 22 | 0 | 8,880,049 | 60,194 | `147.52x` | 64,570.2 B | 62,081.4 B | 0 | — | — | — |

## 3. Isolated Read-Only DeepMind `PaperLib/Computability/KolmogorovComplexity`

- Path: `/Users/kuangtalin/.gemini/antigravity/brain/c0908dfc-3688-4bf3-becc-07730a056433/scratch/formal_papers/PaperLib/Computability/KolmogorovComplexity`
- Precompiled `.olean` count: `0` (Mathlib-dependent source tree; `.infp v2` kernel DAG requires compiled `.olean`s, so Ring-0 `info_eval_fast_mdl`, full Hutter `eval-bpb`, `INF2` streaming, and `alpha-canon`/`alpha-ncd` are measured directly on all `27` Lean files).
- Full Hutter `eval-bpb`: `164,160.3 B` (`1.037 bpb` in `3281.1 ms`) vs `info_eval_fast_mdl`: `332,925.1 B` (`2.103 bpb` in `425.4 ms`, `7.7x` faster) vs `INF2`: `154,336 B` (`0.975 bpb`, `8.21x`, SHA-256 exact).

### 3a. Key Modules Breakdown (`info_eval_fast_mdl` + α-Canonicalization)

| File | Bytes | Lines | Theorems | Defs | `fast_mdl` Bytes | `fast_mdl` (`bpb`) | α-Canon `fast_mdl` (`bpb`) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `PointComplexity.lean` | 99,400 | 1,471 | 103 | 38 | 27,813.7 B | `2.239` | `1.430` |
| `OracleSymmetry.lean` | 81,290 | 1,444 | 54 | 20 | 22,166.0 B | `2.181` | `1.416` |
| `PointToSet.lean` | 77,175 | 1,351 | 42 | 2 | 21,382.7 B | `2.217` | `1.410` |
| `Symmetry.lean` | 57,898 | 1,151 | 69 | 17 | 17,214.0 B | `2.378` | `1.329` |
| `TotalComplexity.lean` | 57,284 | 1,079 | 93 | 1 | 14,408.1 B | `2.012` | `0.848` |
| `OraclePrefixBounds.lean` | 56,584 | 1,074 | 57 | 11 | 16,406.3 B | `2.320` | `1.236` |
| `PrefixUniversalCoding.lean` | 56,281 | 1,122 | 60 | 9 | 16,555.4 B | `2.353` | `1.205` |
| `OraclePrefix.lean` | 55,389 | 1,043 | 66 | 13 | 14,106.6 B | `2.037` | `1.198` |
| `LevinCoding.lean` | 54,591 | 940 | 56 | 10 | 15,485.3 B | `2.269` | `1.179` |
| `PrefixMachine.lean` | 52,763 | 951 | 76 | 14 | 13,373.9 B | `2.028` | `1.026` |
| `WordComplexity.lean` | 51,613 | 936 | 58 | 10 | 14,981.3 B | `2.322` | `1.209` |
| `ChainInequality.lean` | 51,372 | 898 | 46 | 6 | 13,351.7 B | `2.079` | `0.996` |

### 3b. Mirrored Module Pairs (`alpha-ncd --lang lean` & `eval-mdl-group --alpha`)

| Module A | Module B | Bytes (A / B) | `raw_NCD` | `alpha_NCD` | Joint Savings | Extract ΔMDL Gain |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| `CubeFunction.lean` | `OracleCubeFunction.lean` | 39,738 / 49,573 | `0.5933` | `0.8688` | +771.3 B | +706.5 B |
| `Symmetry.lean` | `OracleSymmetry.lean` | 57,898 / 81,290 | `0.8925` | `0.9460` | +546.2 B | +473.3 B |
| `PrefixMachine.lean` | `OraclePrefix.lean` | 52,763 / 55,389 | `0.7744` | `0.9215` | +384.6 B | +333.0 B |
| `PointComplexity.lean` | `OraclePrefixBounds.lean` | 99,400 / 56,584 | `0.8714` | `0.9590` | +464.5 B | +375.4 B |
| `Kraft.lean` | `PrefixCode.lean` | 19,213 / 45,294 | `0.9058` | `0.9342` | +299.0 B | +275.0 B |

## 4. Isolated Read-Only OpenAI `OAI/Algorithms/SubexponentialSAT`

- Path: `/Users/kuangtalin/.gemini/antigravity/brain/c0908dfc-3688-4bf3-becc-07730a056433/scratch/openai_math/lean/OAI/Algorithms/SubexponentialSAT`
- Precompiled `.olean` count: `0` (`3,977` Lean files, `35,509,858` B, `710,320` lines, `33,421` theorems/lemmas, `23,955` defs/structures, `0` `sorry`, `0` `axiom`, `0` `native_decide`, `0` `import all`).
- Full corpus `info_eval_fast_mdl` (`11` shards): **10,082,724.9 B** (`2.271 bpb` in `6455.6 ms`, `5.25 MB/s`).
- Full corpus α-canonicalized `fast_mdl`: **6,148,569.6 B** (`1.385 bpb`, `+39.0%` vs raw `fast_mdl`).
- `Subexp/` (`4,005,351 B`): full Hutter `eval-bpb` = `520,877.8 B` (`1.040 bpb`), Ring-0 `INF2` streaming = **469,105 B** (`0.937 bpb`, `8.54x`, `info_decomp` SHA-256 exact).

### 4a. Subdirectory Breakdown (`info_eval_fast_mdl` vs `gzip -9` / `lzma -9`)

| Subdirectory | Files | Source Bytes | Theorems | Defs | `fast_mdl` (`bpb`) | α-Canon `fast_mdl` (`bpb`) | `gzip -9` | `lzma -9` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `<root>` | 1,258 | 14,154,639 | 14,215 | 10,485 | 4,005,999.5 B (`2.264`) | 2,409,085.4 B (`1.361`) | 2,732,206 B | 1,820,244 B |
| `SqrtLog` | 2,004 | 11,275,306 | 10,212 | 7,683 | 3,207,917.7 B (`2.276`) | 2,018,263.8 B (`1.432`) | 2,096,575 B | 1,471,996 B |
| `SqrtLogSpace` | 327 | 6,074,949 | 5,294 | 2,365 | 1,749,004.8 B (`2.303`) | 1,048,505.3 B (`1.381`) | 1,167,587 B | 804,992 B |
| `Subexp` | 388 | 4,004,964 | 3,700 | 3,422 | 1,118,160.2 B (`2.233`) | 697,057.7 B (`1.392`) | 754,618 B | 537,200 B |

### 4b. Top Source-Level α-Clone Pairs (`alpha-ncd --lang lean` & `eval-mdl-group --alpha`)

| File A | File B | Bytes (A / B) | Shingle Jacc | `raw_NCD` | `alpha_NCD` | Joint Savings | Extract ΔMDL Gain |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `SubexpActualSparsify.lean` | `SubexpOrderedRawSparsify.lean` | 25,000 / 25,720 | `0.606` | `0.2527` | `0.8447` | +349.4 B | +322.8 B |
| `SubexpNodeMomentExecution.lean` | `SubexpNodeWideExecution.lean` | 22,984 / 23,002 | `0.586` | `0.1981` | `0.0155` | +2,990.5 B | +2,943.4 B |
| `CommandRegisterFrames.lean` | `CommandStackFrames.lean` | 12,582 / 13,300 | `0.447` | `0.3437` | `0.8017` | +362.7 B | +340.4 B |
