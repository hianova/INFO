# INFO v1.2.0

**Certified Algorithmic Information Theory, Ring-0 Pure-GPR Hutter Context-Mixing & Law-Induction Codec (`INF1` / Streaming `INF2`), Causal MDL & Combinatorial Bounds**

`INFO v1.2.0` unifies algorithmic coding foundations, context-vs-induction separation, finite coding/channel bounds, causal identifiability, Lean 4 kernel Proof-DAG MDL distillation, information-theoretic superposition storage, and superposition orthogonal ML / Magic-bit probing on top of `../FLOW` (`v10.2.0`, `Flow.Schema` 256-slot `16,384B` ABI) plus local [`include/info_unitary_ring0.h`](include/info_unitary_ring0.h) across eight formally verified Lean 4 pillars (`210` theorems total, `0 sorryAx`, `0 Lean.ofReduceBool`):

1. **Algorithmic Coding, E1/E2/E3 Invariants, Anti-Gerrymandering & Structural α-MDL (`Info.Coding` — `45` theorems)**:
   - Pigeonhole incompressibility no-go, Kraft–McMillan prefix-tree inequality, constructive finite Kraft forward & converse (`kraft_prefix_free_sum_le`, `kraft_construct_prefix_code`), prefix-free MDL additivity & subadditivity (`prefixFree_pair_mdl_additive`, `prefixFree_list_mdl_additive`, `prefixFree_universal_pair_subadditivity`, `prefixFree_mdl_conditional_subadditivity`, `prefixFree_subadditive_mdl_triangle`), Solomonoff/Bayes mixture dominance, Krichevsky–Trofimov (KT) exact rational conservation recurrence, 32-bit `E1/E2/E3` binary arithmetic renormalization & `bv_decide` bit-recovery proofs, De Bruijn α-canonicalization idempotency/renaming invariance (`deBruijnCanon_idempotent`, `deBruijnCanon_map_inj`), Joint MDL refactoring breakeven (`mdl_no_free_abstraction`, `mdl_refactor_breakeven`, `mdl_asymmetric_hierarchy`), plus physical-cost anti-gerrymandering, Levin $Kt$, and law-discovery breakeven laws (`gerrymandering_no_free_lunch`, `two_part_no_free_gerrymandering`, `levin_kt_monotonicity`, `levin_kt_time_tradeoff_dominance`, `physics_law_mdl_breakeven`).
2. **Context Blindness No-Go, Law Induction & Regime Switching (`Info.Induction` — `18` theorems)**:
   - Depth-$k$ Markov/CTW statistical blindness no-go vs. online algebraic induction zero-residual `bv_decide` proofs (`LFSR-23`, `CA Rule-30` 32-bit periodic ring, and `Mod-65536` Affine 4-step Hensel inversion) plus non-stationary switching vs. static mixture dominance.
3. **Discrete DPI, Sphere Packing & Zero-FP Delsarte LP Duality (`Info.Bounds` — `10` theorems)**:
   - Exact $L_1$/Total-Variation Data Processing Inequality contractions, Singleton/Hamming perfect packing (`[7,4,3]`, `[23,12,7]`), and rational Krawtchouk bounds backed by shared `Flow.FiniteSum` LP weak duality (`lp_weak_duality_int`).
4. **Observational Equivalence, Balke–Pearl IV & Causal MDL (`Info.Causal` — `24` theorems)**:
   - Distinct interventional causal mechanisms with identical joint distributions, non-parametric Balke–Pearl 16-response-strata Instrumental Variable ACE bounds (`[4/32, 26/32]`), asymmetric interleaved Causal MDL under invariant Markov mechanisms, spectral-blindness classifier no-go (`spectral_blind_classifier_nogo`), temporal-folding deterministic forward vs multi-preimage reverse Causal MDL (`temporal_folding_causal_mdl_asymmetry`), Kolmogorov 3-cycle irreversibility (`detailed_balance_implies_kolmogorov_cycle`, `driven_ring3_irreversible_vs_symmetric_2pt`), plus strict causal partial-order asymmetry vs spacelike concurrency (`causal_poset_asymmetric_vs_spacelike_symmetric`), emergent relational metric from Strong Subadditivity + Monotonicity (`relational_metric_from_ssa_and_monotonicity`), quantum entanglement ER=EPR metric-violation witness (`quantum_entanglement_breaks_classical_metric_witness`), and 1D causal-cone vs wormhole shortcut (`causal_cone_non_signaling_vs_wormhole_shortcut`).
5. **Lean 4 Kernel Proof-DAG, `.infp` Codec & Cognitive MDL (`Info.ProofMDL` — `18` theorems)**:
   - Exponential tree-vs-DAG sharing (`exprDagSize_le_treeSize`, `dag_sharing_exponential_gap`), topological fuel-bounded hash-consed decoding completeness (`dag_wellformed_decodes`), soundness-preserving dead-lemma & dead-structure-field pruning monotonicity, proof-factoring / grammar macro Joint ΔMDL breakeven, columnar `.infp` container dominance, reflective kernel-decision dominance, α-renaming invariance, Dual-Layer Proof MDL & isolated Statement TCB soundness, and the `INFO × SOUND` Cognitive Transparency MDL bound.
6. **Quantum Bounds & Shor–Laflamme Delsarte LP (`Info.QuantumBounds` — `39` theorems)**:
   - Fine/CHSH (`|S| <= 2`) & Mermin-GHZ (`|M| <= 2`) classical polytope ceilings vs. exact `Z[i]` / `Z[zeta_8]` violation witnesses, quaternary Krawtchouk weak duality, and Rains-shadow LP bounds for `[[4,1,3]]`, `[[5,1,3]]`, and `((5,6,2))`.
   - Parity-Oblivious Multiplexing (`2 -> 1` & `3 -> 1`) strict 3-way separation (`Classical < Real Contextual < Complex Contextual with Imaginarity`: `pom2_classical_noncontextual_ceiling`, `pom2_real_qubit_beats_classical`, `pom3_real_qubit_equal_norm_ceiling_3_4`, `pom3_real_qubit_cannot_reach_complex_bound`, `pom3_complex_qubit_3way_separation`) and discrete Cayley Coherent Quantum Learning speed limits (`cayley_phase_kick_exact_unitary`, `cayley_phase_kick_deviation_le_angle_sq`, `cql_barren_plateau_action_lower_bound`, `cql_product_batch_variance_collapse`).
7. **Information-Theoretic Superposition Storage (`Info.SuperpositionStorage` — `44` theorems)**:
   - Holevo single-shot capacity ceiling (`holevo_single_shot_capacity_ceiling`) & conjugate `X/Z` isometric no-cloning obstruction (`conjugate_isometry_no_cloning`); exact Walsh-Hadamard Parseval equality (`fwht8_parseval_exact`), `Z[i]` `2x2` unitary butterfly (`gintButterfly2_unitary_scaled`, `gintButterfly2_norm_preserved`), and strict Dual-Basis MDL dominance (`dual_basis_mdl_strict_dominance`) paired with the Anti-Dual-Basis Bent-1 `0x0356` MDL floor (`anti_dual_basis_bent4_mdl_floor`); basis-symmetry specificity, complex imaginarity time-arrow & iso-spectral phase separation (`walsh4_not_cyclic_time_shift_invariant`, `dft4_gint_imaginarity_iff_time_asymmetry`, `dft4_gint_bispectrum_separates_isospectral_time_arrow`, `bent4_isospectral_orthogonal_phase_separation`, `isospectral_phase_fiber_capacity_exponential`); Hidden Matching cut-rank classical bit lower bound (`component_edges_le_cut_rank_tri`, `forest_root_projection_injective`, `hidden_matching_exact_classical_bit_lower_bound`), minimal-scale `q=3` (`n=8`) `13/14 < 1` separation (`hidden_matching_q3_classical_ceiling_13_14`), universal `q`-qubit phase exactness (`hidden_matching_quantum_phase_exact_universal`), and encoding description-length conservation (`superposition_encoding_description_lower_bound`); superposed interference frame projection, bounded perturbation tolerance, and routable multi-hop complex-phase interference index (`sroute8_exact_mux_projection`, `sroute8_two_hop_link_exact`, `sroute8_additive_route_update`); combinatorial-rank signed-subset capacity (`binom_le_pow2`, `turbo_ddcm_signed_subset_bound`), integer OMP monotonic/strict energy decay (`omp_signed_step_energy_monotone`, `omp_signed_step_strict_decrease`), generative-prior amortized Hutter/Levin-$Kt$ breakeven laws (`generative_prior_amortized_breakeven`, `generative_prior_levin_kt_amortized_bound`); and exact `Z[omega]` `AME(4,6)` `[[3,1,2]]_6` Depth-1 (`holo_ame46_zero_leakage_{B,G,H}`, `holo_ame46_recover_erase_{B,G,H}`) + Depth-2 9-shard concatenated holographic bounds (`holo2_ame46_recover_5_erasures_from_4_shards`, `holo2_ame46_zero_leakage_full_branch_B`, `holo2_ame46_zero_leakage_cross_3shards`).
8. **Superposition Orthogonal ML & Magic-Bit Firewall (`Info.SuperposOrthML` — `12` theorems)**:
   - Exact $4 \times 4$ Walsh–Hadamard orthogonality (`walsh4_row_orthogonality`), Parseval conservation (`walsh4_parseval_exact`), signed-diagonal norm invariance (`signed_diag_sq_invariant`), linear-layer additive closure vs. `bitXor` parity non-additivity (`xor_not_additive_witness`), Top-$k$ energy partitioning, 4-lane zero-crosstalk Walsh MoE multiplexing (`moe_walsh4_zero_crosstalk`), and exact Clifford-residual / stego-veto separation (`magic_resid_zero_iff_eq`, `stego_excess_bits_forces_veto`, `magic_cross_mul_monotone`).

## Empirical Validation ("Compression Is Intelligence")

Unlike toy evaluators, `INFO` is audited by a `7`-gate build pipeline (`make verify-all`) and `7` end-to-end empirical test suites (`make experiments`) with a **standalone zero-heap decompressor (`build/info_decomp`, `51,400 B`)** supporting both single-block `INF1` and continuous multi-block streaming `INF2` with **100% SHA-256 bit-exact roundtrip** across every compressed payload:

### 1. Compression Ladder & Hutter Self-Extracting Total Size (`64 KB` + Full `100 MB enwik8` Benchmarks)
Measured on real C17/Python/Markdown corpora, analytical depth-2 FSMX Markov source ($H^* = 5.001\text{ bpb}$), non-cycling algorithmic generators (period $> 64\text{ KB}$), and the official **`enwik8` (`100,000,000 B`) Hutter Prize corpus** (with **zero** Wikipedia-specific dictionary hacks):

| Corpus (`Size`) | `deflate -9` | `zstd -19` | `bzip2 -9` | `lzma -9` | `INFO` (`bpb`) | `INFO` Hutter Total (`payload + info_decomp`) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `docs_real` (`65,536 B`) | `3.161` | `3.051` | `2.958` | `2.989` | **`2.747`** | `73,903 B` |
| `code_real` (`65,536 B`) | `1.777` | `1.645` | `1.611` | `1.532` | **`1.415`** | `62,993 B` |
| `py_stdlib` (`65,536 B`) | `1.802` | `1.680` | `1.582` | `1.676` | **`1.498`** | `63,670 B` |
| `fsmx_exact` (`65,536 B`, $H^* = 5.001$) | `5.777` | `5.421` | `5.955` | `5.559` | **`5.231`** | `94,252 B` |
| `alg_lfsr23` (`65,536 B`) | `8.003` | `8.002` | `8.075` | `8.008` | **`0.006`** | **`51,449 B`** (`49 B` + `51,400 B`) |
| `alg_ca32_rule30` (`65,536 B`) | `8.003` | `8.002` | `8.077` | `8.008` | **`0.019`** | **`51,555 B`** (`155 B` + `51,400 B`) |
| `alg_affine16` (`65,536 B`) | `8.003` | `8.002` | `7.408` | `8.008` | **`0.017`** | **`51,539 B`** (`139 B` + `51,400 B`) |
| **`enwik8` (`100,000,000 B`, `INF2`)** | `2.918` | `2.156` | `2.321` | `1.989` | **`1.880`** | **`23,550,332 B`** (`23,498,932 B` + `51,400 B`, `1.8840 bpb`, SHA-256 OK) |

*(Note: on `enwik8`, pure Ring-0 Pure-GPR streaming `INF2` compresses `100,000,000 B` to `23,498,932 B` (`1.880 bpb`) and reconstructs bit-exact via `build/info_decomp` (`51,400 B`) for a Hutter Total of `23,550,332 B` (`1.8840 bpb`), beating `lzma -9` (`1.989 bpb`) by `> 1.31 MB` with `0` heap allocations and `0` corpus-specific rules; compress/decompress wall-clock `207.96s / 210.91s` (`0.46 / 0.45 MB/s`). On `alg_affine16`, `bzip2 -9` captures trivial mod-$2^k$ low-bit cycles $2,4,8,16$ at `7.408 bpb`, still exceeding `INFO` payload by $> 435\times$ and `INFO` Hutter Total by $> 9\text{ KB}$.)*

### 2. Downstream Intelligence, Switching Redundancy & Delsarte Atlas
- **Zero-Shot 5-Domain Temporal Holdout Classification**: `INFO` conditional compression achieves **`5/5` (`100.0%`)** across `C17`, `Lean4`, `English`, `LFSR23` (`0.0020 bpb`), and `CA32` (`0.0244 bpb`), where `deflate -9` gains `1.06%` on both algorithmic domains and misclassifies `CA32`.
- **Causal Direction & Spike Latency**: Interleaved `causal-mdl` recovers **`4/4` (`100.0%`)** non-invertible ICM causal directions (`X -> Y`) vs. permutation-blind symmetric `deflate`; online surprise tracker detects injected regime switch at **`+0 B` latency** (`0.00 b/B` clean peak vs. `19.05 b/B` spike).
- **CTW & Switching Redundancy**: Cross-checks Ring-0 KT conservation and multi-switch dominance across finite horizons `512..4096 B`.
- **Exact Rational Delsarte LP Atlas**: Solves Delsarte's primal LP using pure-Python `fractions.Fraction` Simplex with Bland's rule across `n = 4..10, d = 3..5`, verifying strong duality and `SEARU <= floor(A_LP)` on every row (`EXACT` match on `[7,3]=16`, `[7,4]=8`).
- **Structural α-Canonicalization & Ecosystem MDL Auditing (Unified in `Auditor`)**: De Bruijn α-invariance across C17/Lean4/Python (`raw_NCD = 0.542 -> alpha_NCD = 0.017`) is computed directly in `include/info.h` (`info_alpha_canonicalize`, `info_eval_fast_mdl`, `info_eval_joint_mdl`) and linked into [`../Auditor`](../Auditor) (`auditor mdl` / `auditor mdl --group` / `auditor mdl --history` / `auditor fleet --mdl`) for zero-Python cross-repo structural clone and Git history auditing.
- **Lean 4 Kernel Proof-DAG & Proof-Term MDL Distillation (`tools/lean_expr_export.lean`, `tools/info_lean_distill.py`)**: Exports memoized `Lean.Environment` kernel `Expr` DAGs (`--lang expr` `INFO_LANG_LEAN_EXPR` canonicalizer keeping dotted constants and `BV<n>`/`REF<n>`/`LV<n>` de Bruijn indices), compresses `BloatedDemo` (`decls=7, dead=2, clones=4, ΔMDL=+897.1 B, DAG=4,602, α-MDL=2,988.9 B`) -> `DistilledDemo` (`decls=2, dead=0, leanchecker PASS, DAG=1,868, α-MDL=2,100.1 B`), and audits live `.olean` kernel modules across `Info.Theory` (`166.76x` DAG/tree sharing, `12` clones), `Flow.Math` (`53.95x`, `14` clones), `Sound.Theory` (`132.09x`, `2` clones), `Phy.Noether` (`42,702.44x`), `EleCert` (`81.42x`), `EconCert` (`58.81x`), and `ChemCert` (`147.52x`, `0` dead, `0` clones).
- **Lossless `.infp` v2 Proof-DAG Codec, Chunked Container, Isolated TCB Contract Replay & Dual-Layer MDL (`tools/lean_expr_export.lean export-dag`/`verify-dag`/`verify-contract`, `tools/info_proof_codec.py`, `experiments/infp_transport_bench.py`)**: Transposes module-wide hash-consed kernel `Expr` DAGs into Tiered Hot-Node Macro tables (`local_k=32`, `hot_min=3`), specialized single-byte opcodes, tag-stratified sub-columns, and front-coded symbol pools; compresses `<= 2 MiB` chunks via Ring-0 `./build/info` (`INF1`) into `.infp v2` containers, and verifies **100% SHA-256 bit-exact reconstruction** strictly via standalone zero-heap `build/info_decomp` (`34,072 B`). Across all `7` live ecosystem libraries, `.infp v2` dominates `.infp v1`, `gzip -9`, `zstd -19`, and `lzma -9` on identical lossless canonical DAG JSON: `Info.Theory` (`542,433 B` -> `lzma9 95,476 B` / `v1 69,088 B` -> **`.infp v2 49,846 B`**, `10.88x`, `-47.8%` vs `lzma -9`), `Flow.Math` (`601,162 B` -> `lzma9 108,604 B` -> **`.infp v2 54,205 B`**, `11.09x`), `Sound.Theory` (`1,789,020 B` -> `lzma9 281,528 B` -> **`.infp v2 125,665 B`**, `14.24x`), `Phy.Noether` (`2,582,552 B` -> `lzma9 371,932 B` -> **`.infp v2 132,723 B`**, `19.46x`), `EleCert` (`25,702 B` vs `lzma9 53,872 B`), `EconCert` (`38,359 B` vs `lzma9 82,232 B`), and `ChemCert` (`14,909 B` vs `lzma9 30,580 B`), plus multi-chunk `Info.Theory` (`3` × `64 KiB` chunks = `50,663 B`, SHA-256 exact). With `--with-internal-deps`, decoded `.infp v2` payloads replay directly into `Lean.Kernel.Environment.addDecl` **with target `.olean` absent**: `Info.Causal` (`19,980 B .infp v2`, `1` induct / `24` defs / `32` thms in pure `Init` with `LEAN_PATH=""`) and `Info.ProofMDL` (`42,737 B .infp v2`, `4` inducts / `148` defs / `149` thms against `Info.Coding` alone) both pass C++ kernel verification with `0 sorryAx` and `0 Lean.ofReduceBool`, and `verify-contract` additionally checks `Expr.eqv` against an isolated `sorry`-only `Challenge` module + hygiene rules (rejecting `<` -> `≤` signature tampering and `attribute [simp]` TCB pollution). *(Note: `Info/Induction.olean` was also slimmed from `139 MB` -> `608 KB` by replacing bitvector-multiplication `bv_decide` proofs with algebraic `BitVec`/`Nat` proofs, eliminating compiler/LRAT bloat.)* Under the `INFO × SOUND` Cognitive Transparency bridge, fair contract `C_fair` (`1,443 B`, `C(C_fair|S)=441.2 B`, `NCD=0.6164`) stays tightly conditioned on plain-language summary `S` (`1,134 B`, `C(S)=610.5 B`), whereas labyrinthine predatory contract `C_pred` (`4,453 B`, `C(C_pred|S)=1,940.1 B`, `NCD=0.9132`) incurs sharp conditional MDL inflation.

### 3. Superposition Storage Benchmarks (`experiments/superposition_storage_bench.py`)
Falsifiable Ring-0 Pure-GPR comparison (`4096 B` / `2048 × int16_t` streams, 100% SHA-256 bit-exact roundtrip):

| Corpus (`Size`) | `INF1` | `ISP1` Dual-Basis | `ISP1 + INF1` | Blocks (`T/W/G/R/Comb`) | Behavior Proven |
| --- | ---: | ---: | ---: | --- | --- |
| `walsh_sparse_4k` (`4096 B`) | `401 B` | `268 B` | **`161 B`** | `0/32/0/0/0` | Conjugate Walsh sparsity + `INF1` (`-59.9%` vs `INF1`) |
| `walsh_m8_4k` (`4096 B`) | `1,200 B` | `748 B` | **`316 B`** | `0/32/0/0/32` | `M=8` Combinatorial Rank (`-73.7%` vs `INF1`) |
| `gint_v_coherent_4k` (`4096 B`) | `339 B` | `1,666 B` | `624 B` | `16/1/15/0/32` | Exact `Z[i]` butterfly + Combinatorial Rank (`-84.8%` vs raw) |
| `time_sparse_4k` (`4096 B`) | **`199 B`** | `265 B` | `207 B` | `32/0/0/0/0` | Adaptive fallback keeps pure time-sparse compact |
| `prng_noise_4k` (`4096 B`) | `4,151 B` | **`4,140 B`** | `4,192 B` | `0/0/0/32/0` | Holevo/Pigeonhole floor respected (`0` lossless bypass) |

Plus `ISC1` Seeded FWHT-OMP Signed-Superposition Residual Codebook on `walsh_m8_4k` (`4096 B -> 916 B`, `4.47x`, `92.64%` L2 energy drop, `SNR = 11.33 dB`, monotone `True`, deterministic roundtrip OK) and `info superpos-audit`: `64`-slot `Z[i]` Interference Frame (`Parseval=1`, `1`-slot erasure recovery `4/4`), Routable Interference Index (`info_sroute_bind` / `info_sroute_hop`: 2-hop multi-chain link jumping exact `1` & 1-slot erasure recovery `1`), Combinatorial Rank (`32/32` comb blocks, `m8=4096->748 B`), and `AME(4,6)` `[[3,1,2]]_6` Holographic Storage (`diag=2916`, `3/3` single-shard zero leakage, `3/3` coherent 2-of-3 recovery, `3/3` trace-out reduced-$\rho$ exact recovery).

## Architecture

- [`Info/Coding.lean`](Info/Coding.lean), [`Info/Induction.lean`](Info/Induction.lean), [`Info/Bounds.lean`](Info/Bounds.lean), [`Info/Causal.lean`](Info/Causal.lean), [`Info/ProofMDL.lean`](Info/ProofMDL.lean), [`Info/QuantumBounds.lean`](Info/QuantumBounds.lean), [`Info/SuperpositionStorage.lean`](Info/SuperpositionStorage.lean), [`Info/SuperposOrthML.lean`](Info/SuperposOrthML.lean), [`Info/Theory.lean`](Info/Theory.lean): Pure Lean 4 foundations (`45 + 18 + 10 + 24 + 18 + 39 + 44 + 12 = 210` theorems, `0 sorryAx`, `0 Lean.ofReduceBool`).
- [`Info.lean`](Info.lean): Pure `Flow.Schema` `256`-slot (`16,384 B`) ABI compiler emitting zero-`memcpy` `build/info_schema_abi.h` (`0` local theorems/lemmas/axioms).
- [`include/info.h`](include/info.h) & [`src/info_ring0.c`](src/info_ring0.c): Freestanding Ring-0 Pure-GPR C17 kernel (`0` undef symbols, `0` `udiv`/`sdiv`/FPU/SIMD/indirect calls, `C++20` header clean, `clang-tidy` `0` warnings). Implements the 10-expert `"INF1"` logistic mixer (`ord0`..`ord6`, `sparse`, `word_tbl`, `1 MiB` match, GF(2) BM + Hensel Affine-16 + CA32, SSE), plus the **unlimited-size continuous streaming `"INF2"` Hutter engine** (`14` experts across `ord0..ord7`/`sparse13`/`sparse24`/`word1`/`word2`/Indirect Context Model `ICM` + `16 MiB` dual 8B/4B match + online law inducers, Dual-Context Logistic Mixer, 2-stage cascaded APM, `64-bit` FNV-1a streaming trailer), Ring-0 De Bruijn α-canonicalizer (`info_alpha_canonicalize`, including `INFO_LANG_LEAN_EXPR`), Joint MDL evaluator, and Causal/CTW/Delsarte classifiers.
- [`include/info_superpos_ring0.h`](include/info_superpos_ring0.h), [`src/info_superpos_ring0.c`](src/info_superpos_ring0.c), [`include/info_superpos_ml_ring0.h`](include/info_superpos_ml_ring0.h) & [`src/info_superpos_ml_ring0.c`](src/info_superpos_ml_ring0.c): Freestanding Ring-0 Pure-GPR superposition storage, signed-diagonal FWHT Top-$k$ orthogonal ML layer, 15-expert zero-crosstalk Walsh MoE bus, and Non-Clifford Magic-Bit / Neuralese Firewall probe built on [`include/info_unitary_ring0.h`](include/info_unitary_ring0.h) (`0` undef, `0` div/FP/SIMD/blr, `0` NSW UB, `clang-tidy` `0` warnings).
- [`experiments/superpos_orth_ml/`](experiments/superpos_orth_ml/): Empirical CPU Pareto benchmarks, Colab T4 GPU Stage-2 verification, and Non-Clifford Magic-Bit / Neuralese Firewall probe (`d=64`).
- [`src/info_decomp_main.c`](src/info_decomp_main.c): Zero-heap standalone `"INF1"` + streaming `"INF2"` decompressor (`build/info_decomp`, `51,496 B`).
- [`src/info_cert.h`](src/info_cert.h) & [`src/info_cli.c`](src/info_cli.c): Zero-heap, zero-`leanshared` host CLI (`build/info`), `22`-suite `selftest` (`T1..T22`), `superpos-audit`, `dualbasis-encode`/`decode`, `codebook-encode`/`decode`, automatic `> 4 MiB` / `--stream` `"INF2"` streaming, and live `.lean` / `"FIR1"` certificate emitter.
- [`oracles/verify_info_oracle.py`](oracles/verify_info_oracle.py): Gate 5 independent exact-rational oracle (`7/7` `info_decomp` SHA-256 checks incl. `"INF2"` streaming + all `4` classifiers + `5/5` live `lean -DwarningAsError=true` & `leanchecker` cert replays + α-MDL invariance checks across `c`/`lean`/`py`/`expr` + physical-cost Levin $Kt$ & anti-gerrymandering check + `ISP1`/`ISC1`/`AME(4,6)` superposition checks).
- [`tools/info_physical_kt.py`](tools/info_physical_kt.py), [`tools/lean_expr_export.lean`](tools/lean_expr_export.lean), [`tools/info_lean_distill.py`](tools/info_lean_distill.py), [`tools/info_proof_codec.py`](tools/info_proof_codec.py): Physical-cost Levin $Kt$ / two-part Law-MDL / shared-generative-prior amortization evaluator (`prior-amortize`), Lean 4 kernel Proof-DAG distiller, lossless chunked `.infp` v1/v2 Proof-DAG codec (`pack` / `unpack` / `bench`), and target-`.olean`-free kernel re-typechecker (`verify-dag`). Spatial/group/history source-code α-MDL verification lives in `../Auditor` (`auditor mdl` linking `build/libinfo.a`). Spatial/group/history source-code α-MDL verification lives in `../Auditor` (`auditor mdl` linking `build/libinfo.a`).

## Build, 7-Gate Verification & CLI

```sh
make fmt && make clean && make -j verify-all && make experiments && make physical-kt
```

Standalone CLI & verification examples:

```sh
./build/info selftest
./build/info compress   <in> <out.inf> [--no-alg] [--stream]
./build/info decompress <in.inf> <out>
./build/info_decomp     <in.inf> <out>
./build/info eval-bpb   <in> [--no-alg] [--out-json build/eval.json]
python3 tools/info_physical_kt.py --selftest
python3 tools/info_physical_kt.py eval-kt <in> [--no-alg]
python3 tools/info_physical_kt.py law-mdl <raw> <law> <residual>
python3 tools/info_physical_kt.py prior-amortize --model-bytes 8000000000 --payload-bytes 5116 --decode-ns 320000000000 --base-model-bytes 10000000 --base-payload-bytes 2900000 --base-decode-ns 100000000 --side-info-bytes 256
make physical-kt
./build/info ncd        <a> <b> [--out-json build/ncd.json]
./build/info alpha-canon <in> <out> [--lang raw|c|lean|py|expr]
./build/info alpha-ncd  <a> <b> [--lang raw|c|lean|py|expr] [--out-json build/ancd.json]
./build/info eval-mdl-group [--alpha] [--lang raw|c|lean|py|expr] [--shared <m>] [--out-json build/mdl_grp.json] <f1> ...
./build/info causal-mdl <x> <y> [--out-json build/mdl.json]
auditor mdl ../FLOW ../ELE ../CHEM ../QUA ../ECON ../PHY ../SOUND . --strict
auditor mdl --history .
python3 tools/info_lean_distill.py --module Info.Theory --lean-path build/lean
LEAN_PATH=build/lean lean --run tools/lean_expr_export.lean export-dag --with-internal-deps Info.Causal Info.Causal build/causal_dag.json build/lean
python3 tools/info_proof_codec.py bench build/causal_dag.json --version 2
LEAN_PATH="" lean --run tools/lean_expr_export.lean verify-dag build/causal_dag.json Init

./build/info classify-ctw        --out-json build/certs/ctw.json
./build/info classify-separation --out-json build/certs/sep.json
./build/info classify-delsarte   --out-json build/certs/delsarte.json
./build/info classify-causal     --out-json build/certs/causal.json
./build/info superpos-audit      --out-json build/certs/superpos.json
./build/info dualbasis-encode    <in.i16> <out.isp1> [--out-json build/db.json]
./build/info dualbasis-decode    <in.isp1> <out.i16>
./build/info codebook-encode     <in.i16> <out.isc1> [--seed <u64>] [--stages <1..8>] [--log2-m <0..4>] [--out-json build/cb.json]
./build/info codebook-decode     <in.isc1> <out.i16>
./build/info distill-spec        <frames_or_samples.json> [--penalty-bits 12] [--novel-thresh-bits 2048] [--out-json build/mdl_spec.json]
python3 experiments/superposition_storage_bench.py

./build/info hunt alg-blindspot --seed 0x5ACE1   --out-lean build/certs/InfoHuntAlg.lean      --out-fir build/certs/alg.fir      --out-json build/certs/alg.json
./build/info hunt ctw-switch    --seed 0x42      --out-lean build/certs/InfoHuntCtw.lean      --out-fir build/certs/ctw.fir      --out-json build/certs/ctw.json
./build/info hunt delsarte-gap                   --out-lean build/certs/InfoHuntDelsarte.lean --out-fir build/certs/delsarte.fir --out-json build/certs/delsarte.json
./build/info hunt balke-pearl                    --out-lean build/certs/InfoHuntBP.lean       --out-fir build/certs/bp.fir       --out-json build/certs/bp.json
./build/info hunt causal-mdl    --seed 0x77      --out-lean build/certs/InfoHuntCausal.lean   --out-fir build/certs/causal.fir   --out-json build/certs/causal.json
```

---

## Empirical Validation & Scope Boundaries

- **Embedded Physical Signals (ESP32-S3 Hardware Probe)**: On live PDM microphone tapping transients (`29` windows), `Z[i]` bispectrum time-arrow discrimination achieved `75.86%` against time-reversed series and `79.31%` against phase-randomized isospectral surrogates (`|z| > 3.25`); `ISP1` switched `28` blocks to Walsh, raising `Top-8` energy concentration from `69.53% -> 89.95%` (across an 8-regime hardware + synthetic phase atlas).
- **Real LLM Weights (`EleutherAI/pythia-14m`)**: `INF1` (`info compress`) passed `100%` SHA-256 bit-exact roundtrip verification, outperformed `zstd -19` across all `21/21` tested payloads (`raw_fp16`, `q14_int16`, `q7_int8_as_i16`, and matched-variance Gaussian/Laplace controls), and outperformed `byte-shuffle + zstd -19` on `12/12` linear-quantized weight tensors (e.g., `L5_attn_qkv`: `0.663` vs `0.677` on `q14`, `0.236` vs `0.292` on `q7`). **Boundary**: fixed row-major Walsh `ISP1` does not capture learned weight-matrix singular subspaces (`L5_attn_qkv` `SVD Top-12.5% = 0.958` vs `Walsh Top-8 = 0.507`).
- **Real Steganography Forensics (`kodim04.png` & PhysioNet EEG `S001R04.edf`)**: Under `--baseline`, `auditor superpos` pinpointed exact `41/2048` localized `2%`-burst ciphertext blocks and Walsh high-band spread-spectrum modifications where whole-file Shannon entropy and Chi-Square PoV miss (`p = 0.0000`). **Boundary**: blind mode (no baseline) does not separate spatial 1-LSB stego, and tightening `tau_orth` enough for `10%` 1-LSB triggers false positives on benign `±1` sensor jitter; compiled ARM64 binaries compress via LZ77 (`zstd -19` `0.4985`) rather than block Walsh (`ISP1` `RAW`).
