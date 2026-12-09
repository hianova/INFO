# Quantum Bounds, Superposition Violations, and Exact Rational Shor-Laflamme Delsarte LP Atlas

> **Lean 4.36.0 Module**: `Info/QuantumBounds.lean` (`29` theorems, `0 sorryAx`, `0 Lean.ofReduceBool`, `leanchecker` PASS, imported by `Info/Theory.lean` -> `143` total `Info.Theory` theorems)
> **Exact LP Solver**: `experiments/quantum_delsarte_lp.py` (Python 3.9.6 `fractions.Fraction` Phase-I/II Simplex with Bland rule, zero floats, `primal == dual` verified across all solves)

## 1. Formalized Pure-Init Lean 4 Theorems (`Info/QuantumBounds.lean`)

### Section 1: Classical Causal Polytope Ceilings
- `CHSHStrata` (`q : Fin 16 -> Nat`): proves `fine_chsh_classical_ceiling` (`-2 * s.total <= s.chshNum <= 2 * s.total`) and `fine_chsh_sq_ceiling` (`s.chshNum^2 <= 4 * s.total^2`).
- `GHZStrata` (`q : Fin 64 -> Nat`): proves `mermin_ghz_classical_ceiling` (`-2 * s.total <= s.merminNum <= 2 * s.total`).

### Section 2: Exact Superposition Violation Witnesses
- **Mermin-GHZ over `Z[i]`** (`State8 = Fin 8 -> GaussInt`, `|GHZ> = |000> + |111>`): `mermin_ghz_eigenstate` and `mermin_ghz_quantum_superposition_eq_4` prove `<GHZ|M|GHZ> = 4 * <GHZ|GHZ>` (`M = 4 > 2`), establishing that no non-negative `GHZStrata` classical hidden-variable / compression polytope with `total > 0` can simulate GHZ superposition.
- **CHSH Tsirelson over `Z[zeta_8]`** (`State4 = Fin 4 -> Cyclotomic8`, `|Phi+> = |00> + |11>`): `chsh_observables_involutory` verifies all 4 exact `pi/4` / Pauli observables satisfy `O^2 = I`, and `chsh_quantum_tsirelson_violation` proves `<S> = 4 * sqrt(2)` with `<Phi+|Phi+> = 2`, hence `(<S>/<Phi+|Phi+>)^2 = 8 > 4` vs classical `<= 4`.

### Section 3: Quantum Shor-Laflamme Delsarte LP Weak Duality
- Formalizes exact integer quaternary Krawtchouk polynomials `krawtchouk4 n i j` and proves `quantum_delsarte_lp_weak_duality` (general Shor-Laflamme) and `quantum_delsarte_shadow_lp_weak_duality` (with Rains shadow enumerator `S_i >= 0`).
- Certifies exact integer dual polynomial witnesses:
  - `[[4,1,3]]` impossibility (`quantum_4_1_3_impossibility`): `f = [6, 3, 1, 0, 0]` proves `K <= 1 < 2` for `1 <= K`; `quantum_4_1_3_pure_infeasible` proves pure `A_1 = A_2 = 0` with `S_0 >= 0` is impossible for any `K > 0`.
  - `[[5,1,3]]` optimality (`quantum_5_1_3_optimality`): `f = [10, 4, 1, 0, 0, 0]` proves `K <= 2`.
  - `((5,6,2))` non-additive CWS optimality (`quantum_5_6_2_cws_optimality`): `f = [3, 1, 0, 0, 0, 0], g = [2, 0, 0, 0, 0, 0]` proves `K <= 6` (tightening the no-shadow bound `K <= 8`).

## 2. QUA & Quantum Error-Correction Landmarks Cross-Check

| Code | `n` | `d` | `K_code` | Exact LP Bound (General+Shadow) | Decimal | Exact LP Bound (Pure+Shadow) | Feasible (Gen / Pure) | Classification |
|---|---:|---:|---:|---:|---:|---:|:---:|---|
| `[[4,1,3]] (impossibility)` | 4 | 3 | 2 | `1` | 1.0000 | `INFEASIBLE` | False / False | `impossible` |
| `[[5,1,3]] (stabilizer optimal)` | 5 | 3 | 2 | `2` | 2.0000 | `2` | True / True | `optimal_exact` |
| `((5,6,2)) (non-additive CWS optimal)` | 5 | 2 | 6 | `6` | 6.0000 | `6` | True / True | `optimal_exact` |
| `[[7,1,3]] (Steane stabilizer optimal)` | 7 | 3 | 2 | `10/3` | 3.3333 | `10/3` | True / True | `stabilizer_optimal` |
| `[[8,3,3]] (stabilizer optimal)` | 8 | 3 | 8 | `64/7` | 9.1429 | `64/7` | True / True | `stabilizer_optimal` |
| `[[9,1,3]] (Shor degenerate)` | 9 | 3 | 2 | `40/3` | 13.3333 | `40/3` | True / True | `feasible_degenerate` |
| `((9,12,3)) (non-additive CWS)` | 9 | 3 | 12 | `40/3` | 13.3333 | `40/3` | True / True | `cws_feasible` |
| `((10,24,3)) (non-additive CWS optimal)` | 10 | 3 | 24 | `24` | 24.0000 | `24` | True / True | `optimal_exact` |
| `[[11,1,5]] (stabilizer optimal)` | 11 | 5 | 2 | `2` | 2.0000 | `2` | True / True | `optimal_exact` |
| `[[14,2,5]] (distance-5 stabilizer)` | 14 | 5 | 4 | `701/65` | 10.7846 | `701/65` | True / True | `feasible_lp_ub` |

## 3. Exact Rational Quantum Delsarte LP Atlas (`n = 4..14, d = 2..5`)

| `n` | `d` | `K*` (General + Shadow) | Decimal | `K*` (Pure + Shadow) | `K*` (No Shadow) | Max Stabilizer `k` (`2^k <= K*`) |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 2 | `4` | 4.0000 | `4` | `4` | 2 (`K=4`) |
| 4 | 3 | `1` | 1.0000 | `INFEASIBLE` | `1` | 0 (`K=1`) |
| 4 | 4 | `1` | 1.0000 | `INFEASIBLE` | `1` | 0 (`K=1`) |
| 5 | 2 | `6` | 6.0000 | `6` | `8` | 2 (`K=4`) |
| 5 | 3 | `2` | 2.0000 | `2` | `2` | 1 (`K=2`) |
| 5 | 4 | `1` | 1.0000 | `INFEASIBLE` | `1` | 0 (`K=1`) |
| 5 | 5 | `1` | 1.0000 | `INFEASIBLE` | `1` | 0 (`K=1`) |
| 6 | 2 | `16` | 16.0000 | `16` | `16` | 4 (`K=16`) |
| 6 | 3 | `7/3` | 2.3333 | `7/3` | `14/5` | 1 (`K=2`) |
| 6 | 4 | `1` | 1.0000 | `1` | `1` | 0 (`K=1`) |
| 6 | 5 | `1` | 1.0000 | `INFEASIBLE` | `1` | 0 (`K=1`) |
| 7 | 2 | `80/3` | 26.6667 | `80/3` | `32` | 4 (`K=16`) |
| 7 | 3 | `10/3` | 3.3333 | `10/3` | `24/5` | 1 (`K=2`) |
| 7 | 4 | `1` | 1.0000 | `1` | `1` | 0 (`K=1`) |
| 7 | 5 | `1` | 1.0000 | `INFEASIBLE` | `1` | 0 (`K=1`) |
| 8 | 2 | `64` | 64.0000 | `64` | `64` | 6 (`K=64`) |
| 8 | 3 | `64/7` | 9.1429 | `64/7` | `64/7` | 3 (`K=8`) |
| 8 | 4 | `1` | 1.0000 | `1` | `12/5` | 0 (`K=1`) |
| 8 | 5 | `1` | 1.0000 | `INFEASIBLE` | `1` | 0 (`K=1`) |
| 9 | 2 | `112` | 112.0000 | `112` | `128` | 6 (`K=64`) |
| 9 | 3 | `40/3` | 13.3333 | `40/3` | `128/7` | 3 (`K=8`) |
| 9 | 4 | `1` | 1.0000 | `1` | `32/7` | 0 (`K=1`) |
| 9 | 5 | `1` | 1.0000 | `INFEASIBLE` | `1` | 0 (`K=1`) |
| 10 | 2 | `256` | 256.0000 | `256` | `256` | 8 (`K=256`) |
| 10 | 3 | `24` | 24.0000 | `24` | `208/7` | 4 (`K=16`) |
| 10 | 4 | `28/5` | 5.6000 | `28/5` | `64/7` | 2 (`K=4`) |
| 10 | 5 | `1` | 1.0000 | `INFEASIBLE` | `2` | 0 (`K=1`) |
| 11 | 2 | `2304/5` | 460.8000 | `2304/5` | `512` | 8 (`K=256`) |
| 11 | 3 | `160/3` | 53.3333 | `160/3` | `160/3` | 5 (`K=32`) |
| 11 | 4 | `38/5` | 7.6000 | `38/5` | `104/7` | 2 (`K=4`) |
| 11 | 5 | `2` | 2.0000 | `2` | `64/21` | 1 (`K=2`) |
| 12 | 2 | `1024` | 1024.0000 | `1024` | `1024` | 10 (`K=1024`) |
| 12 | 3 | `448/5` | 89.6000 | `448/5` | `512/5` | 6 (`K=64`) |
| 12 | 4 | `104/5` | 20.8000 | `104/5` | `80/3` | 4 (`K=16`) |
| 12 | 5 | `13/5` | 2.6000 | `13/5` | `56/11` | 1 (`K=2`) |
| 13 | 2 | `5632/3` | 1877.3333 | `5632/3` | `2048` | 10 (`K=1024`) |
| 13 | 3 | `1024/5` | 204.8000 | `1024/5` | `1024/5` | 7 (`K=128`) |
| 13 | 4 | `40` | 40.0000 | `40` | `256/5` | 5 (`K=32`) |
| 13 | 5 | `18/5` | 3.6000 | `18/5` | `952/99` | 1 (`K=2`) |
| 14 | 2 | `4096` | 4096.0000 | `4096` | `4096` | 12 (`K=4096`) |
| 14 | 3 | `4864/15` | 324.2667 | `4864/15` | `19456/55` | 8 (`K=256`) |
| 14 | 4 | `512/5` | 102.4000 | `512/5` | `512/5` | 6 (`K=64`) |
| 14 | 5 | `701/65` | 10.7846 | `701/65` | `688/39` | 3 (`K=8`) |

## 4. Reproducibility

```bash
make -C INFO gate0-lean-theory
/usr/bin/python3 experiments/quantum_delsarte_lp.py
/usr/bin/python3 -m unittest tests/test_quantum_bounds_delsarte.py -v
```
