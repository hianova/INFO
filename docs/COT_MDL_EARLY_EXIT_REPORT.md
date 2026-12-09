# Zero-Invasion Black-Box CoT MDL Compression & Early-Exit Benchmark

> **Track**: `Time` Rank-4 (`language processing × problem solving`, `P=0.5867`, `cas=0`, `pair_pz=0.00`)
> **Inference**: Zero-invasion offline black-box MPS (`float16`, `greedy (do_sample=False, local_files_only=True)`), `N=30` items (`10` arithmetic, `10` logic, `10` constraint)
> **Ring-0 MDL Engine**: `build/info` (`eval-bpb --fast`, `ncd`, `causal-mdl`) + causal step-wise `lzma` marginal bpb
> **Statistics**: Exact paired & two-sample permutation tests (`n_perm=2000`, `seed=20261209`) + 95% bootstrap CIs (`n_boot=2000`)

## 1. Executive Summary & Unit Economics

| Model | Regime | Acc (%) | 95% CI | Mean Tok | Savings vs R1 | Tok / Correct |
|---|---|---:|---:|---:|---:|---:|
| `Qwen2.5-0.5B-Instruct` | `R0_Direct` | 30.0% (9/30) | [13.3%, 46.7%] | 4.9 | — | 16.4 |
| `Qwen2.5-0.5B-Instruct` | `R1_FullCoT` | 46.7% (14/30) | [30.0%, 63.3%] | 105.9 | — | 227.0 |
| `Qwen2.5-0.5B-Instruct` | `R2_Conservative` | 46.7% (14/30) | [30.0%, 63.3%] | 97.4 | +8.1% | 208.6 |
| `Qwen2.5-0.5B-Instruct` | `R2_Aggressive` | 36.7% (11/30) | [20.0%, 53.3%] | 73.5 | +30.6% | 200.5 |
| `TinyLlama-1.1B-Chat-v1.0` | `R0_Direct` | 26.7% (8/30) | [13.3%, 43.3%] | 15.6 | — | 58.4 |
| `TinyLlama-1.1B-Chat-v1.0` | `R1_FullCoT` | 26.7% (8/30) | [13.3%, 43.3%] | 165.8 | — | 621.9 |
| `TinyLlama-1.1B-Chat-v1.0` | `R2_Conservative` | 30.0% (9/30) | [13.3%, 46.7%] | 106.4 | +35.8% | 354.7 |
| `TinyLlama-1.1B-Chat-v1.0` | `R2_Aggressive` | 20.0% (6/30) | [6.7%, 33.3%] | 85.2 | +48.6% | 426.2 |

## 2. Category Breakdown (`arithmetic` / `logic` / `constraint`)

| Model | Regime | Arithmetic | Logic | Constraint |
|---|---|---:|---:|---:|
| `Qwen2.5-0.5B-Instruct` | `R0_Direct` | 0/10 (6t) | 5/10 (4t) | 4/10 (5t) |
| `Qwen2.5-0.5B-Instruct` | `R1_FullCoT` | 7/10 (118t) | 4/10 (64t) | 3/10 (136t) |
| `Qwen2.5-0.5B-Instruct` | `R2_Conservative` | 6/10 (98t) | 5/10 (58t) | 3/10 (137t) |
| `Qwen2.5-0.5B-Instruct` | `R2_Aggressive` | 2/10 (73t) | 5/10 (50t) | 4/10 (97t) |
| `TinyLlama-1.1B-Chat-v1.0` | `R0_Direct` | 0/10 (19t) | 4/10 (17t) | 4/10 (11t) |
| `TinyLlama-1.1B-Chat-v1.0` | `R1_FullCoT` | 0/10 (190t) | 6/10 (123t) | 2/10 (184t) |
| `TinyLlama-1.1B-Chat-v1.0` | `R2_Conservative` | 1/10 (133t) | 5/10 (86t) | 3/10 (100t) |
| `TinyLlama-1.1B-Chat-v1.0` | `R2_Aggressive` | 0/10 (104t) | 4/10 (66t) | 2/10 (86t) |

## 3. Ring-0 `INFO` CoT Information Density vs. Fluff

| Model | Mean CoT `bpb` | `Q->Ans` -> `Q+CoT->Ans` Δbits | `causal-mdl` Δbytes | Post-FINAL Fluff % | Low-Density Step % | Total Fluff Tok % |
|---|---:|---:|---:|---:|---:|---:|
| `Qwen2.5-0.5B-Instruct` | 3.9546 | +5.88 | +0.40 | 1.0% | 21.0% | 21.4% |
| `TinyLlama-1.1B-Chat-v1.0` | 3.0174 | +7.89 | -0.20 | 1.4% | 47.0% | 48.7% |

### Correct vs. Wrong CoT `INFO` Compression Diagnostics

**`Qwen2.5-0.5B-Instruct`**:
- CoT `bpb` (`Correct` vs `Wrong`): Correct=4.0025 (n=14), Wrong=3.9127 (n=16), diff=+0.0897 [-0.2999, +0.4947], `p=0.6692`
- `Q->Ans` MDL Δbits (`Correct` vs `Wrong`): Correct=9.1031 (n=14), Wrong=3.0534 (n=16), diff=+6.0497 [-0.5511, +12.7544], `p=0.1029`
- Fluff Token Fraction (`Correct` vs `Wrong`): Correct=0.1992 (n=14), Wrong=0.2274 (n=16), diff=-0.0282 [-0.1595, +0.1022], `p=0.6942`

**`TinyLlama-1.1B-Chat-v1.0`**:
- CoT `bpb` (`Correct` vs `Wrong`): Correct=3.3082 (n=8), Wrong=2.9117 (n=22), diff=+0.3965 [-0.2160, +1.0801], `p=0.2384`
- `Q->Ans` MDL Δbits (`Correct` vs `Wrong`): Correct=12.7044 (n=8), Wrong=6.1385 (n=22), diff=+6.5659 [-9.2493, +25.8477], `p=0.3738`
- Fluff Token Fraction (`Correct` vs `Wrong`): Correct=0.3969 (n=8), Wrong=0.5203 (n=22), diff=-0.1234 [-0.3357, +0.0692], `p=0.2749`

## 4. Paired Permutation Tests & Null/Negative Findings

| Model | Comparison | Mean Diff | 95% Bootstrap CI | Exact Perm `p` | Direction / Note |
|---|---|---:|---:|---:|---|
| `Qwen2.5-0.5B-Instruct` | R1 vs R0 Accuracy | +16.7% | [-13.3%, +43.3%] | `0.3423` | null (p>=0.05) |
| `Qwen2.5-0.5B-Instruct` | R1 vs R0 Tokens | +101.0t | [+83.7t, +121.0t] | `0.0005` | p<0.05 |
| `Qwen2.5-0.5B-Instruct` | R2_Cons vs R1 Accuracy | +0.0% | [-13.3%, +13.3%] | `1.0000` | null (p>=0.05) |
| `Qwen2.5-0.5B-Instruct` | R2_Cons vs R1 Tokens | -8.6t | [-18.0t, -2.0t] | `0.0050` | p<0.05 |
| `Qwen2.5-0.5B-Instruct` | R2_Aggr vs R1 Accuracy | -10.0% | [-30.0%, +10.0%] | `0.5317` | null (p>=0.05) |
| `Qwen2.5-0.5B-Instruct` | R2_Aggr vs R1 Tokens | -32.4t | [-47.1t, -18.7t] | `0.0005` | p<0.05 |
| `TinyLlama-1.1B-Chat-v1.0` | R1 vs R0 Accuracy | +0.0% | [-13.3%, +13.3%] | `1.0000` | null (p>=0.05) |
| `TinyLlama-1.1B-Chat-v1.0` | R1 vs R0 Tokens | +150.3t | [+128.7t, +171.1t] | `0.0005` | p<0.05 |
| `TinyLlama-1.1B-Chat-v1.0` | R2_Cons vs R1 Accuracy | +3.3% | [-10.0%, +20.0%] | `1.0000` | null (p>=0.05) |
| `TinyLlama-1.1B-Chat-v1.0` | R2_Cons vs R1 Tokens | -59.4t | [-77.4t, -41.7t] | `0.0005` | p<0.05 |
| `TinyLlama-1.1B-Chat-v1.0` | R2_Aggr vs R1 Accuracy | -6.7% | [-16.7%, +0.0%] | `0.4858` | null (p>=0.05) |
| `TinyLlama-1.1B-Chat-v1.0` | R2_Aggr vs R1 Tokens | -80.6t | [-100.5t, -61.1t] | `0.0005` | p<0.05 |

### R2 Early-Exit Stopping Triggers

- `Qwen2.5-0.5B-Instruct` Conservative: `{"final_emitted": 19, "mdl_consec_decay": 6, "redundancy_ncd": 1, "end_of_stream_no_final": 4}`
- `Qwen2.5-0.5B-Instruct` Aggressive: `{"final_emitted": 11, "mdl_floor_collapse": 12, "mdl_consec_decay": 6, "end_of_stream_no_final": 1}`
- `TinyLlama-1.1B-Chat-v1.0` Conservative: `{"final_emitted": 2, "mdl_consec_decay": 21, "end_of_stream_no_final": 6, "redundancy_ncd": 1}`
- `TinyLlama-1.1B-Chat-v1.0` Aggressive: `{"mdl_consec_decay": 12, "mdl_floor_collapse": 14, "end_of_stream_no_final": 4}`

## 5. Reproducibility

```bash
/usr/bin/python3 benchmarks/cot_mdl_early_exit/run_cot_mdl.py --selftest
/usr/bin/python3 benchmarks/cot_mdl_early_exit/run_cot_mdl.py
/usr/bin/python3 -m unittest tests/test_cot_mdl_early_exit.py -v
```
