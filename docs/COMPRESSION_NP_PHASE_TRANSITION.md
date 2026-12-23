# The Compression-to-NP Phase Transition

A concise, rigorous synthesis linking four verified layers across `INFO/`, `FLOW/core/`, and `Crystal/`:

1. **Linear Superposition (`MC = 0`)** — lossless unitary compression, $\mathbb{F}_2$-affine closure, and zero local-to-global holonomy obstruction.
2. **Classical POD/ASM Skeleton** — causal lumpability, zero-residual shell stripping, and the irreducible 64-byte register-level boundary skeleton.
3. **Nonlinear Scissor (`MC ≥ 1`, AND-gates)** — breakdown of $\mathbb{F}_2$-affine closure, Note `000144`'s two-input differential-subspace lower bound ($3n/2 - O(\log n)$), Walsh-Hadamard spectral collapse, and round-reduced cryptographic approximate-degree phase transitions.
4. **NP Emergence (Sheaf $H^1$ Obstruction)** — locally satisfiable constraints whose global Čech gluing fails due to nonzero holonomy ($H^1 \neq 0$), separating $O(1)$ local verification from global section synthesis.

> **Verification scope:** All cited Lean theorems reside in existing verified modules or the two newly created pure-`Init` Lean 4.37.1 files (`INFO/Info/CompressionPhaseTransition.lean`, 1527 lines; `Crystal/Crystal/MultiplicativePhase.lean`, 1850 lines), both checked with zero `import`, zero `sorry`, zero `axiom`, zero `native_decide`, zero `set_option`, zero `admit`, and zero emitted `.olean` files. `FLOW/core/` and `Crystal/refs/crypto-notes/` were inspected strictly read-only.

```mermaid
flowchart LR
    S1["Stage 1: Linear Superposition (MC = 0)\nF2-affine, Parseval, H1 = 0"] --> S2["Stage 2: Classical POD/ASM Skeleton\nLumpable shell stripped, 64B flow_cell boundary"]
    S2 --> S3["Stage 3: Nonlinear Scissor (MC >= 1)\nAND breaks affine closure, Note 000144"]
    S3 --> S4["Stage 4: NP Emergence (Sheaf H1 != 0)\nLocally SAT, globally obstructed"]
```

---

## Stage 1 — Linear Superposition (`MC = 0`)

In the zero-multiplicative-complexity regime, computation and representation remain closed under $\mathbb{F}_2$-linear superposition and unitary change of basis. Local consistency automatically extends to global solvability whenever cycle holonomy vanishes.

### Key Sources
- [SuperpositionStorage.lean](file:///Users/kuangtalin/Documents/nature/INFO/Info/SuperpositionStorage.lean) (2234 lines) — dual-basis Parseval storage, interference frames, no-cloning / Holevo ceilings, and `AME(4,6)` perfect-tensor erasure coding.
- [CompressionPhaseTransition.lean](file:///Users/kuangtalin/Documents/nature/INFO/Info/CompressionPhaseTransition.lean) (1527 lines, namespace `Info.CompressionPhaseTransition`, Section 1) — pure-`Init` $\mathbb{F}_2$ affine algebra and linear-cycle solvability.
- [MultiplicativePhase.lean](file:///Users/kuangtalin/Documents/nature/Crystal/Crystal/MultiplicativePhase.lean) (1850 lines, namespace `Crystal.MultiplicativePhase`, Sections 1–3) — exact equivalence between `MC = 0` and $\mathbb{F}_2$-affineness.

### Verified Results

| Sub-property | Theorem / Definition | Module |
|---|---|---|
| Single-shot capacity ceiling & no-cloning | `holevo_single_shot_capacity_ceiling`, `conjugate_zx_noncommuting`, `conjugate_isometry_no_cloning` | `Info.SuperpositionStorage` |
| Exact Walsh-Hadamard involutivity & Parseval | `walsh8_row_orthogonality`, `fwht8_involutive_scaled`, `fwht8_parseval_exact` | `Info.SuperpositionStorage` |
| Dual-basis MDL dominance & linear frame projection | `dual_basis_mdl_strict_dominance`, `sframe8_exact_projection`, `sframe8_linear_superposition`, `sframe8_noise_perturbation_bound` | `Info.SuperpositionStorage` |
| Unitary $\mathbb{Z}[i]$ butterfly & `AME(4,6)` zero-leakage erasure recovery | `gintButterfly2_unitary_scaled`, `gintButterfly2_norm_preserved`, `holo_ame46_zero_leakage_B`, `holo_ame46_zero_leakage_G`, `holo_ame46_zero_leakage_H`, `holo_ame46_recover_erase_B`, `holo_ame46_recover_erase_G`, `holo_ame46_recover_erase_H`, `holo2_ame46_recover_5_erasures_from_4_shards` | `Info.SuperpositionStorage` |
| $\mathbb{F}_2$-linear/affine closure & coset fibers | `f2Linear_comp`, `f2Affine_comp`, `f2Affine_iff_shift_linear`, `f2Affine_iff_xor_triple`, `ker_xor_closed`, `linear_solution_coset`, `affine_solution_coset`, `linear_fiber_bijection` | `Info.CompressionPhaseTransition` |
| Zero local-to-global obstruction on linear cycles | `xorCycle_every_edge_locally_sat`, `xorCycle_solvable_iff_zero_holonomy`, `xorCycle_solution_coset`, `vecCycle_solvable_iff_zero_holonomy`, `xorPath_always_solvable` | `Info.CompressionPhaseTransition` |
| Exact `MC = 0` characterization & full Walsh peak | `mc_zero_implies_affine`, `affine_implies_mc_zero`, `mc_zero_iff_affine`, `mc_zero_diff_constant`, `mc_zero_second_diff_zero`, `isF2Affine_iff_full_walsh`, `parity2_hasMC_0`, `parity2_walsh_full` | `Crystal.MultiplicativePhase` |

**Structural takeaway:** For `MC = 0` systems, first-order derivatives `fwdDiff` are globally constant, second-order derivatives `secondDiff` vanish identically, a Walsh-Hadamard character attains full correlation $|W_f(a)| = 2^n$, and linear cycles satisfy `(∃ x, SatisfiesXorCycle hn c x) ↔ cycleHolonomy c = false` (lifted coordinatewise to vectors by `vecCycle_solvable_iff_zero_holonomy`).

---

## Stage 2 — Classical POD/ASM Skeleton

Once a micro-system is separated into a redundant, causally lumpable shell and an irreducible boundary state, optimal compression strips the zero-residual shell while strictly preserving the cardinality of the boundary skeleton. In Ring-0 C17, this boundary skeleton is realized directly as fixed-width, heap-free, branchless GPR state.

### Formal Theory
- [Emergence.lean](file:///Users/kuangtalin/Documents/nature/INFO/Info/Emergence.lean) (358 lines, namespace `Info.Emergence`)
  - Core predicates: `IsLumpable`, `IsConserved`, `IsNonTrivial`, `iterStep`, `EmergenceMDLSpec`, `mdlEmergenceGain`.
  - General theorems: `conserved_iff_lumpable_id`, `lumpable_iter_commutes`, `conserved_invariant_iter`, `rg_composition_preserves_lumpability`, `rg_composition_preserves_conservation`, `constant_map_fails_nontriviality`, `mdl_emergence_gain_pos`, `mdl_emergence_gain_nonpos_without_compression`, `mdl_emergence_gain_monotone_steps`.
  - Constructive micro-world separations: `rule184_conserves_particles`, `rule184_particle_lumpable_and_nontrivial`, `rule184_local_site0_not_lumpable`, `ising_magnetization_lumpable`, `ising_parity_conserved`, `ising_rg_abs_mag_lumpable`, `ising_local_site0_not_lumpable`, `emergence_constructive_separation`.
- [CompressionPhaseTransition.lean](file:///Users/kuangtalin/Documents/nature/INFO/Info/CompressionPhaseTransition.lean) (Section 2)
  - Shell/skeleton decomposition (`SkeletonDecomp`, `IsLosslessOn`): `shell_is_compressible_zero_residual`, `skeleton_iter_indep_of_shell`.
  - Exact pigeonhole floor & optimality: `lossless_implies_injective`, `fin_pigeonhole_no_inj`, `lossless_fin_card_le`, `boundary_projection_card_lower_bound`, `skeleton_quotient_is_optimal`, `boundary_bits_lower_bound`. Any lossless decoder recovering `b : Fin k` from `π (s, b) : Fin r` enforces `k ≤ r` (and `k ≤ 2 ^ bits` when `r ≤ 2 ^ bits`).

### Ring-0 Classical POD/ASM Substrate (`FLOW/core/`, read-only)

| Header | Lines | Canonical POD Type / ABI | Key Verified-by-Design Invariants |
|---|---|---|---|
| [flow.h](file:///Users/kuangtalin/Documents/nature/FLOW/core/flow.h) | 659 | `typedef uint64_t flow_cell[8];` (`_Static_assert(sizeof(flow_cell) == 64U)`, `FLOW_ALIGN64`, `FLOW_VERSION_STRING "10.1.0"`) | Zero structs in kernel, zero SIMD/FPU (`-mgeneral-regs-only`), zero heap, branchless GPR mux/sel combinators (`flow_mask_bool`, `flow_mux_u64`/`i64`/`ptr_u64`/`u128`/`i128`, `flow_sel_u64`/`i64`/`u128`/`i128`, `flow_clamp_sym`, `flow_sym_shr_i128`/`i64`). Constant-time 0-ULP arithmetic (`flow__horner3_q32`, `flow_isqrt_round_u128`, `flow_sym_div128_clamped`). Lock-free atomic arena (`flow_arena_store_rel`, `flow_arena_publish_bound`, `flow_arena_load_acq`, `flow_arena_try_swap` with `FLOW_SWAP_LOCK_TAG = 0x464C4F57`) and seqlock snapshot (`w6_pre == w6_post`) in `flow_step_atlas`. Total 128-bit Citardauq / minimum-$\|R\|$ vertex / linear step in `flow__step_chart_core` with exact Lyapunov guard (`lyap_ok = flow_abs_i128(G0_cand) <= flow_abs_i128(G0)`), lossless $2^{-49}$ sub-LSB autonomous phase conservation in `state[7]`, and Schmitt hysteresis / Kan chart projection (`b_exit`, `b_enter`, `kan_lock`, `FLOW_STATUS_CONVERGED`). |
| [searu.h](file:///Users/kuangtalin/Documents/nature/FLOW/core/searu.h) | 1230 | `searu_hyperparams` (24 fields; `SEARU_HUMAN_BASELINE_HP`, `SEARU_ACTIVE_OPT_HP`), `searu_bilevel_term` (`db0_q16`, `db1_q16`, `db2_q16`, `weight_cost`), `searu_result` (`canvas[SEARU_CANVAS_WORDS]` = 256-bit, `best_energy`, `init_energy`, `best_x_q16`, `iterations_run`, `epiphanies`, `black_swans`, `converged_2jet`, `replay_seed`) | Pure-GPR heavy-tail Lévy/Zipf exploration via `searu_clz64` (`searu_zipf_jump`: $\Pr(2^{\lfloor \mathrm{clz}(U)\cdot c/256\rfloor} \ge X) = X^{-256/c}$), `searu_ctz64`, `searu_popcnt64`, `searu_rng_next` (SplitMix64), and Lemire division-free range reduction `searu_Bounded_u32`. Branchless Ring-0 64-byte engram & bilevel steps: `searu_ring0_step_1bit`, `searu_ring0_bilevel_step`. Packed NP encodings (`SEARU_SAT3_CLAUSE`, `SEARU_EDGE_U16`), zero-`BLR` inline macro (`SEARU_SOLVE_INLINE_HP` / `SEARU_SOLVE_INLINE`), full solvers (`searu_solve_3sat`, `searu_solve_graph_color`, `searu_solve_bilevel_2jet`), and phase-gated atomic healing (`searu_heal_and_swap` + `searu_flow_commit_chart`): $O(1)$ no-op when `FLOW_STATUS_CONVERGED` or `state[4] != 0`, waking only at discriminant/topological barriers (`!CONVERGED && dt_resolved == 0`). |

*Note on versioning:* `flow.h` header comment banners still read `v8.0.0` while `FLOW_VERSION_STRING` is `"10.1.0"`. Both `flow.h` and `searu.h` expose the exact irreducible boundary state needed to execute total, deterministic classical dynamics with zero hidden heap or FPU state.

---

## Stage 3 — Nonlinear Scissor (AND-Gate / Multiplicative Complexity)

Introducing even a single non-degenerate AND gate breaks $\mathbb{F}_2$-affine closure, forces Walsh-Hadamard spectral energy to disperse across characters, and opens the door to cryptographic round-reduced hardness.

### Read-Only Reference: Note `000144`
- [README.md](file:///Users/kuangtalin/Documents/nature/Crystal/refs/crypto-notes/notes/000144-multiplicative-complexity-lower-bound/README.md) (read-only) — *"An explicit function that needs nearly $3n/2$ AND gates"* (independent proof matching Braulov–Chukhin–Kulikov–Levitskii–Levtsov–Mihajlin–Smal, arXiv:2612.22834).
  - **Classical ceiling ($n - 1$):** Fix one input wire ($u$) of each AND gate to make it linear; lose 1 dimension per gate, exhausting $n$ dimensions at $n$ gates.
  - **Two-input differential-subspace breakthrough ($3n/2 - O(\log n)$):** Compare pairs $(x, x \oplus d)$. Keep just under $n/2$ *late* AND gates inactive via pigeonhole on their $< n$ incoming wires, then linearize the *early* gates while preserving both inputs (fixing $u$, $v$, or $u \oplus v$ on each early gate). On the resulting *lucky subspace* of dimension $k$, adding $d$ flips the output either always or never. Any circuit with fewer than $3n/2 - k$ AND gates admits a dimension-$k$ lucky subspace; pairing with a directional affine disperser (Li–Zhong, arXiv:2404.17013) yields the $3n/2 - O(\log n)$ explicit bound.
  - **Frontier note:** Lucky-subspace arguments themselves cannot push substantially past $3n/2$ (circuits with just over $3n/2$ AND gates exist whose lucky subspaces all have dimension $< n^{0.98}$); proving $1.51n$ for an explicit function remains open.

### Formalization in `Crystal/`
- [MultiplicativePhase.lean](file:///Users/kuangtalin/Documents/nature/Crystal/Crystal/MultiplicativePhase.lean) (1850 lines, namespace `Crystal.MultiplicativePhase`)
  - **Circuit & MC Model:** `XorAndCircuit`, `AndCircuit`, `GateSeq`, `WireAffine`, `HasMCLe`, `HasMCGe`, `HasMC`, with `XorAndCircuit.compile_eval`, `hasMCLe_mono`, `hasMCLe_of_xorAndCircuit`, `hasMCLe_exact_gates`.
  - **Affine-Restriction & Note `000144` Mechanism:** `and_gate_collapse_left_const`, `and_gate_exists_equation`, `gateSeq_affine_of_allLeftConst`, `andCircuit_collapse_const_left`, `gateSeq_make_affine_keeping_dir`, `classical_mc_affine_subspace`, `lateSeq_inactive`, `pigeonhole_vec_collision`, `two_inputs_differential_lower_bound`, `second_diff_vanishes_on_lucky_subspace`, `disperser_mc_lower_bound` (proving `3 * n ≤ 2 * (m + k)` for any `k`-dimensional directional affine disperser with `HasMCLe f m`), and `disperser_hasMCGe`.
  - **Walsh-Hadamard Spectral Gap & Certified Witnesses:** `walsh_natAbs_le_two_pow`, `isF2Affine_has_full_walsh`, `no_full_walsh_implies_not_affine`, `no_full_walsh_implies_mc_ge_1`, `isF2Affine_iff_full_walsh`. Concrete phase separation (`multiplicative_phase_separation`):

| Witness | Input Bits $n$ | Exact `MC` | Affine? | Spectral / Disperser Bound | Theorems |
|---|---:|---:|:---:|---|---|
| `parity2` | 2 | `0` | Yes | Full peak `|W| = 2^2 = 4`, `secondDiff = false` | `parity2_is_affine`, `parity2_hasMC_0`, `parity2_walsh_full` |
| `and2` | 2 | `1` | No | Flat bent `|W| = 2 < 4` | `and2_hasMC_1`, `and2_not_affine`, `and2_walsh_bent`, `and2_walsh_spectral_gap` |
| `asconChi0` ($x_0 \oplus (\neg x_1 \wedge x_2)$) | 5 | `1` | No | `|W| ≤ 16 < 32` | `asconChi0_hasMC_1`, `asconChi0_not_affine`, `asconChi0_walsh_spectral_gap`, `asconChi0_no_full_walsh` |
| `and3` ($x_0 x_1 x_2$) | 3 | `2` | No | Disperser $k=3$ (`3*3 ≤ 2*(m+3)` ⇒ `m ≥ 2`), `|W| ≤ 6` | `and3_hasMC_2`, `and3_is_disperser_3`, `and3_hasMCGe_2`, `and3_walsh_spectral_gap` |
| `bent4` ($x_0 x_1 \oplus x_2 x_3$) | 4 | `2` | No | Disperser $k=4$, flat bent `|W| = 4 < 16` | `bent4_hasMC_2`, `bent4_is_disperser_4`, `bent4_hasMCGe_2`, `bent4_walsh_flat` |

- [MetaComplexityPhase.lean](file:///Users/kuangtalin/Documents/nature/Crystal/Crystal/MetaComplexityPhase.lean) (676 lines, namespace `Crystal.MetaComplexityPhase`) — lifts nonlinear round growth into resource-bounded $K^t$ meta-complexity and approximate-degree barriers:
  - $K^t$ time hierarchy & anti-gerrymandering: `kt_time_hierarchy_monotone`, `kt_upper_bound_monotone`, `kt_levin_cost_monotone`, `kt_anti_gerrymandering`, `kt_incompressible_fraction_exists`.
  - Sharp round threshold $r_c(t)$: `kt_phase_disjoint`, `kt_round_phase_transition`, `kt_threshold_monotone_in_budget`, `expDistWork_strict_mono`.
  - Inversion / pseudorandomness / learning coincidence: `owf_breaks_low_kt_inversion`, `kt_inversion_yields_short_description`, `kt_pseudorandom_implies_no_t_inverter`, `kt_high_kt_nonvacuous_witness`, `learner_generalization_induces_kt_compression`, `high_kt_forces_learner_memorization`, `two_sided_vs_one_sided_pKt_error_gap`, `three_line_phase_coincidence`.
  - Certified dual-polynomial round transition on 6-bit Feistel-ARX (`feistelArx6Bit0Fn`): `feistel_arx6_r1_poly_deg3_approximable` (`rounds = 1` exact degree-$\le 1$ fit) vs `feistel_arx6_r3_approx_deg_ge_4` (`rounds = 3`, dual witness `psiFeistelR3` with support `46` and $(1/3)$-margin `164`), unified in `feistel_arx6_certified_round_phase_separation`, alongside `approx_degree_barrier_of_dual` and `context_blind_vs_algebraic_round_witness` (referencing `Crystal.CrystalTheory.ascon_sbox_and_depth_one`).

---

## Stage 4 — NP Emergence (Sheaf $H^1$ Obstruction)

When local constraints are no longer restricted to zero-holonomy linear subspaces—and especially once nonlinear AND couplings enter—local satisfiability ($O(1)$ patch verification) decouples from global consistency. The failure of local sections to glue into a global section is exact Čech first-cohomology obstruction ($H^1 \neq 0$).

### Key Sources
- [ConditionalSheaf.lean](file:///Users/kuangtalin/Documents/nature/INFO/Info/ConditionalSheaf.lean) (548 lines, namespace `Info.ConditionalSheaf`) — establishes lossless separation between structural skeleton and conditional fiber streams:
  - Byte-level escaping roundtrip: `escLitBytes_roundtrip`.
  - 3-fiber peel/unpeel decomposition `(skeleton, slotIds, symTable)`: `peel_unpeel_roundtrip`.
  - Alpha-renaming invariance/covariance: `peel_skel_alpha_invariant`, `peel_ids_alpha_invariant`, `peel_syms_alpha_equiv`, `encodeIdsCond_alpha_invariant`.
  - Deterministic causal shortlist + MTF conditional codec totality & exact roundtrip: `mem_mtfUpdate_old`, `mem_condRankList_of_mem_mtf`, `encodeIdsCondGo_decode_roundtrip`, `encodeIdsCondGo_exists`, `conditional_sheaf_full_roundtrip`.
- [CompressionPhaseTransition.lean](file:///Users/kuangtalin/Documents/nature/INFO/Info/CompressionPhaseTransition.lean) (Sections 3–4) — formalizes the nonlinear scissor and finite Constraint Sheaf / Čech 1-cocycle obstructions:
  - Nonlinear scissor breaks affine closure: `xor2_isF2Linear`, `xor2_isF2Affine`, `and2_not_f2Affine`, `and_gate_breaks_f2Affine` (general `i ≠ j` in `Fin n`).
  - Edge sheaf cohomology & holonomy obstruction: `edgeSheaf_globalSection_iff_coboundary`, `edgeSheaf_always_locally_sat`, `coboundary_walk_holonomy`, `coboundary_zero_cycle_holonomy`, `holonomy_obstruction_blocks_global_section`.
  - Constructive frustrated vs. consistent 3-cycles:
    - `frustratedTriangle` ($x_0 \oplus x_1 = 1$, $x_1 \oplus x_2 = 1$, $x_2 \oplus x_0 = 1$): `frustratedTriangle_locally_sat`, `frustratedTriangle_holonomy_nonzero`, `frustratedTriangle_no_global_section`.
    - `consistentTriangle`: `consistentTriangle_has_global_section`.
  - Higher-order nonlinear AND-patch obstruction (`borromeanAndSheaf` over `Vec 3`, using `borromeanPatch`): `borromeanPatch_not_f2Affine`, `borromeanAndSheaf_locally_sat`, `borromeanAndSheaf_pairwise_sat`, `borromeanAndSheaf_every_site_free`, `borromeanAndSheaf_no_global_section`. Every single patch is satisfiable, every pair of patches is mutually satisfiable, and every single site is free—yet no global section exists.

---

## Unified Phase Separation Theorem

All three formal stages are tied together in a single verified theorem:

- **`Info.CompressionPhaseTransition.compression_to_np_phase_separation`** (`INFO/Info/CompressionPhaseTransition.lean:998`):
  1. **Stage 1 (`MC = 0`):** `IsF2Affine xor2` and for all `n > 0` and `c : Vec n`, `(∃ x, SatisfiesXorCycle hn c x) ↔ cycleHolonomy c = false`.
  2. **Stage 2 (POD/ASM Skeleton):** For every `SkeletonDecomp Shell (Fin k)`, the boundary evolution is strictly independent of the shell, and any lossless projection `π : Shell × Fin k → Fin r` satisfies `k ≤ r`.
  3. **Stage 3 (`MC ≥ 1` / Sheaf $H^1$ / NP):** `¬ IsF2Affine and2`, `frustratedTriangle` is locally satisfiable with nonzero holonomy and no global section, and `borromeanAndSheaf` is locally and pairwise satisfiable yet admits no global section.

Paired with **`Crystal.MultiplicativePhase.multiplicative_phase_separation`** (`Crystal/Crystal/MultiplicativePhase.lean:1830`), **`Crystal.MetaComplexityPhase.feistel_arx6_certified_round_phase_separation`** (`Crystal/Crystal/MetaComplexityPhase.lean:664`), and **`Info.Emergence.emergence_constructive_separation`** (`INFO/Info/Emergence.lean:329`), the boundary between compressible linear/lumpable structure and frustrated NP-emergent constraint systems is formally anchored across algebra, circuit complexity, meta-complexity, sheaf cohomology, and Ring-0 systems implementation.

---

## Empirical Verification & Three Convergent Takeaways

Tested empirically across `nature` using `auditor phase` v3 ([aud_phase.c](file:///Users/kuangtalin/Documents/nature/Auditor/csrc/aud_phase.c), full report: [NATURE_PHASE_SCAN_REPORT.md](file:///Users/kuangtalin/Documents/nature/INFO/docs/NATURE_PHASE_SCAN_REPORT.md); `16` repos, `272` `.c`/`.h` files, `1849` LLVM IR functions, `395` stratified function probes, `8037` constant mask ops, `7366.8 ms`):

1. **Necessary Threshold, Not a Monotonic Slope**
   - After debiasing with the exact 64-bit $\mathbb{F}_2$ Gaussian elimination oracle, `LINEAR_POD` (`21` functions, `5.3%`) and `TRANSITIONAL` (`25` functions, `6.3%`) both show **`0.0%` algebraic conflicts**.
   - **100% of non-zero `alg_conflicts`** (`14/14` functions, `1609` total) concentrate in `NONLINEAR_NP` (`349` functions, `88.4%`), yet `96.0%` of `NONLINEAR_NP` functions remain at `0` conflicts under single-pass 64-instruction probing (driving continuous Spearman correlations near zero: `r_s(mu, alg_conf) = -0.0824`, `r_s(mu_alg, alg_conf) = +0.0127`, `r_s(nl_ops, alg_conf) = +0.1044`).
   - Controlled ablation confirms the threshold mechanism: pure `MC=0` XOR/shift (`LINEAR_POD`, `0` conflicts), constant bitmasking (`mask_only`, `mu=0.0`, `LINEAR_POD`, `0` conflicts), Ascon-like cross-variable AND/OR/MUL (`NONLINEAR_NP`), and the synthetic frustrated 3-cycle (`3/3` local SAT, global `UNSAT`, `h1_obstructed=true`). Nonlinearity (`MC ≥ 1`) is a *necessary gate*, while genuine hardness requires unbreakable long-range `H¹ ≠ 0` cycles.
2. **Why `FLOW` POD Skeletons Contain Complexity**
   - `FLOW/core/` POD/Ring-0 boundaries act as engineered topological cuts that sever global cross-module dependency cycles, keeping subsystems in the `H¹ = 0` locally verifiable regime. This motivates **inter-procedural gluing** across module boundaries as the natural next empirical probe.
3. **Solver Blindspot Separation (`F2-Gauss` vs `Z3 QF_BV`)**
   - `MATH` / `math_xorshift64` (`Linear=6`, `Mask=0`, `AlgNL=0`, `mu=0.000`, `betti1=0`) triggered **`318` raw Z3 CDCL conflicts**, yet **`f2_gauss_solve_64`** solves it with **`0` conflicts** (`LINEAR_POD`), reducing total conflicts from `1927` raw CDCL to `1609` debiased `alg_conflicts` (`6` functions solved by $\mathbb{F}_2$-Gauss overall). `auditor phase` now retains this dual-oracle check permanently to distinguish genuine algebraic hardness from CDCL solver blindspots.

---

## Section 9 — Dual SAT/UNSAT Refutation Certificate Phase Separation

While Sections 1–4 establish *obstructions* to global gluing (`cycleHolonomy c = true`, `HolonomyObstruction`, `borromeanAndSheaf`), Section 9 of [CompressionPhaseTransition.lean](file:///Users/kuangtalin/Documents/nature/INFO/Info/CompressionPhaseTransition.lean) (lines 1031–1527, pure-`Init`, zero `import`, zero `sorry`, zero `axiom`, zero `native_decide`, zero `set_option`, zero `admit`) formalizes **dual SAT/UNSAT certificate theory**: in the linear `MC = 0` regime, unsatisfiability admits short, polynomial-time-verifiable $\mathbb{F}_2$ refutation certificates (`0 = 1`), yielding exact SAT-or-refutation duality; in the nonlinear `MC ≥ 1` regime (`borromeanAndSheaf`), local and pairwise consistency coexist with global UNSAT outside linear row cancellation.

### Core Definitions & Verifier
- **`dotF2Prefix` / `dotF2` / `unitVec`** — $\mathbb{F}_2$ inner product over `Vec n`, with linearity lemmas `dotF2_zero_left`, `dotF2_xor_left`, and coordinate extraction `dotF2_unitVec`.
- **`XorRow` / `SatisfiesXorRow` / `SatisfiesXorSystem` / `combineXorRows`** — linear constraint rows `⟨coeffs, x⟩ = rhs` over $\mathbb{F}_2^n$ and masked XOR linear combinations (`combineXorRows_sound`).
- **`XorRefutationCert rows`** — explicit refutation certificate holding a selector `mask : List Bool` with `len_eq : mask.length = rows.length`, `coeffs_zero : (combineXorRows rows mask).coeffs = vecZero n`, and `rhs_one : (combineXorRows rows mask).rhs = true`.
- **`vecIsZeroPrefix` / `vecIsZeroBool` / `checkXorRefutation`** — computable $O(m \cdot n)$ certificate checker with soundness `vecIsZeroBool_eq_true_iff` and `checkXorRefutation_sound`.
- **`xorEdgeRow` / `xorCycleSheaf` / `edgeSheafRowsAux` / `edgeSheafRows` / `xorCycleRows`** — exact translation from `EdgeSheaf` and scalar XOR cycles to linear `XorRow` systems (`satisfiesXorRow_xorEdgeRow`, `edgeSheafRows_length`, `satisfiesXorSystem_edgeSheafRows_iff`, `satisfiesXorSystem_xorCycleRows_iff`).

### Verified Duality & Phase-Separation Results

| Result | Kind | Summary |
|---|---|---|
| `xorRefutation_implies_unsat` | `theorem` | Soundness: any valid `XorRefutationCert rows` implies `¬ ∃ x : Vec n, SatisfiesXorSystem rows x` (derives `0 = 1`). |
| `frustratedTriangle_has_xorRefutation` | `def` | Explicit witness `mask := [true, true, true]` (length `3`) certifying `edgeSheafRows frustratedTriangle` is UNSAT. |
| `frustratedTriangle_unsat_via_cert` | `theorem` | Direct soundness corollary proving `¬ ∃ g : Vec 3, EdgeGlobalSection frustratedTriangle g` solely from the certificate. |
| `xorCycle_holonomy_true_has_xorRefutation` | `def` | General all-ones witness `List.replicate n true` certifying any scalar XOR cycle with `cycleHolonomy c = true`. |
| `xorCycle_sat_or_xorRefutation` | `theorem` | Exact constructive disjunction for linear XOR cycles (`MC = 0`): `(∃ x, SatisfiesXorCycle hn c x) ∨ Nonempty (XorRefutationCert (xorCycleRows hn c))`. |
| `xorCycle_exact_duality` | `theorem` | Soundness & completeness on XOR cycles: `Nonempty (XorRefutationCert (xorCycleRows hn c)) ↔ ¬ ∃ x, SatisfiesXorCycle hn c x`. |
| `dual_sat_unsat_phase_separation` | `theorem` | Connects the linear `MC = 0` exact certifiable dual regime (`xor2`, `xorCycle` duality, `xorRefutation_implies_unsat`, `consistentTriangle`, `frustratedTriangle` with `checkXorRefutation ... [true, true, true] = true`) with the nonlinear `MC ≥ 1` / `borromeanAndSheaf` obstruction regime (`¬ IsF2Affine and2`, `borromeanPatch_not_f2Affine`, `LocallySat`, `PairwiseSat`, every site free, yet no global section). |

---

## Honest Boundaries & Non-Claims

- **Formal proofs vs. C17 implementation:** `FLOW/core/flow.h` and `FLOW/core/searu.h` are documented strictly from read-only source inspection; there is no machine-checked refinement proof linking the C17 files directly to the Lean modules listed here.
- **Explicit circuit lower-bound frontier:** `Crystal.MultiplicativePhase` proves the general `3 * n ≤ 2 * (m + k)` disperser reduction (`disperser_mc_lower_bound`) and certified finite separations (`MC = 0, 1, 2` up to `n = 5`); it does not formalize Li & Zhong's asymptotic directional affine disperser construction (assumed in Note `000144` only for the asymptotic $3n/2 - O(\log n)$ instantiation).
- **No P vs NP claim:** Sheaf $H^1 \neq 0$ and `MC ≥ 1` establish exact algebraic and local-to-global obstructions—explaining *where* linear compression and local consistency fail—not a separation of asymptotic complexity classes `P` vs `NP`.
