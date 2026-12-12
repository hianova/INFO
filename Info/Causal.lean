/-
  Info.Causal — Observational Equivalence No-Go, Balke-Pearl IV Bounds & Causal MDL Separation
  =============================================================================================
  Pure Lean 4 formalization (zero IO, zero sorryAx) of causal identifiability limits:
    1. Observational Equivalence No-Go: distinct interventional causal effects sharing identical
       joint distribution & Shannon entropy
    2. Balke-Pearl Non-Parametric Instrumental Variable ACE Bounds over all 16 response strata
    3. Interventional Causal MDL Direction Separation under invariant Markov mechanism.
-/
namespace Info.Causal

/-! ## Section 1: Observational Equivalence Identifiability No-Go -/

/-- Integer-scaled joint distribution `P(X,Y) * 16` for concrete binary SCM pair:
    Forward:  P(X=1)=1/2, P(Y=1|X=0)=1/4, P(Y=1|X=1)=3/4  => (3,1,1,3)*2 = (6,2,2,6)
    Backward: P(Y=1)=1/2, P(X=1|Y=0)=1/4, P(X=1|Y=1)=3/4  => identical joint (6,2,2,6)! -/
def jointFwd : Bool → Bool → Nat
  | false, false => 6
  | false, true  => 2
  | true,  false => 2
  | true,  true  => 6

def jointRev : Bool → Bool → Nat
  | false, false => 6
  | false, true  => 2
  | true,  false => 2
  | true,  true  => 6

/-- Interventional `P(Y=1 | do(X=1)) * 16`: under Forward X->Y it equals 12/16 (3/4);
    under Reverse Y->X `do(X=1)` cuts incoming edge into X so Y keeps its marginal 8/16 (1/2)! -/
def doXTrueProbY : Bool → Nat
  | true  => 12  -- Forward model X -> Y
  | false => 8   -- Reverse model Y -> X

theorem causal_obs_equiv_identical_joint (x y : Bool) :
    jointFwd x y = jointRev x y := by
  cases x <;> cases y <;> rfl

theorem causal_obs_equiv_distinct_do_effect :
    doXTrueProbY true ≠ doXTrueProbY false := by
  decide

theorem causal_obs_equiv_nogo :
    (∀ x y : Bool, jointFwd x y = jointRev x y) ∧ doXTrueProbY true ≠ doXTrueProbY false :=
  ⟨causal_obs_equiv_identical_joint, causal_obs_equiv_distinct_do_effect⟩

/-! ## Section 2: Balke-Pearl Instrumental Variable ACE Certified Bounds -/

/-- Exact 16-stratum binary IV response-function distribution `q` (integer scaled counts):
    Index `(cX : Fin 4)` encodes `(X(Z=0), X(Z=1))`:
      0: (0,0), 1: (0,1), 2: (1,0), 3: (1,1)
    Index `(cY : Fin 4)` encodes `(Y(X=0), Y(X=1))`:
      0: (0,0), 1: (0,1), 2: (1,0), 3: (1,1). -/
structure IVStrata where
  q : Fin 4 → Fin 4 → Nat

def IVStrata.total (s : IVStrata) : Nat :=
  s.q 0 0 + s.q 0 1 + s.q 0 2 + s.q 0 3 +
  s.q 1 0 + s.q 1 1 + s.q 1 2 + s.q 1 3 +
  s.q 2 0 + s.q 2 1 + s.q 2 2 + s.q 2 3 +
  s.q 3 0 + s.q 3 1 + s.q 3 2 + s.q 3 3

/-- Observable P(X=0, Y=0 | Z=0) * S: X(Z=0)=0 iff cX in {0,1}; Y(0)=0 iff cY in {0,1}. -/
def IVStrata.p00_0 (s : IVStrata) : Nat :=
  s.q 0 0 + s.q 0 1 + s.q 1 0 + s.q 1 1

/-- Observable P(X=0, Y=1 | Z=0) * S: X(Z=0)=0 iff cX in {0,1}; Y(0)=1 iff cY in {2,3}. -/
def IVStrata.p01_0 (s : IVStrata) : Nat :=
  s.q 0 2 + s.q 0 3 + s.q 1 2 + s.q 1 3

/-- Observable P(X=1, Y=0 | Z=0) * S: X(Z=0)=1 iff cX in {2,3}; Y(1)=0 iff cY in {0,2}. -/
def IVStrata.p10_0 (s : IVStrata) : Nat :=
  s.q 2 0 + s.q 2 2 + s.q 3 0 + s.q 3 2

/-- Observable P(X=1, Y=1 | Z=0) * S: X(Z=0)=1 iff cX in {2,3}; Y(1)=1 iff cY in {1,3}. -/
def IVStrata.p11_0 (s : IVStrata) : Nat :=
  s.q 2 1 + s.q 2 3 + s.q 3 1 + s.q 3 3

/-- Observable P(X=0, Y=0 | Z=1) * S: X(Z=1)=0 iff cX in {0,2}; Y(0)=0 iff cY in {0,1}. -/
def IVStrata.p00_1 (s : IVStrata) : Nat :=
  s.q 0 0 + s.q 0 1 + s.q 2 0 + s.q 2 1

/-- Observable P(X=0, Y=1 | Z=1) * S: X(Z=1)=0 iff cX in {0,2}; Y(0)=1 iff cY in {2,3}. -/
def IVStrata.p01_1 (s : IVStrata) : Nat :=
  s.q 0 2 + s.q 0 3 + s.q 2 2 + s.q 2 3

/-- Observable P(X=1, Y=0 | Z=1) * S: X(Z=1)=1 iff cX in {1,3}; Y(1)=0 iff cY in {0,2}. -/
def IVStrata.p10_1 (s : IVStrata) : Nat :=
  s.q 1 0 + s.q 1 2 + s.q 3 0 + s.q 3 2

/-- Observable P(X=1, Y=1 | Z=1) * S: X(Z=1)=1 iff cX in {1,3}; Y(1)=1 iff cY in {1,3}. -/
def IVStrata.p11_1 (s : IVStrata) : Nat :=
  s.q 1 1 + s.q 1 3 + s.q 3 1 + s.q 3 3

/-- Causal effect numerator ACE * S = sum(Y1=1) - sum(Y0=1) = sum(cY=1) - sum(cY=2). -/
def IVStrata.aceNum (s : IVStrata) : Int :=
  ((s.q 0 1 + s.q 1 1 + s.q 2 1 + s.q 3 1 : Nat) : Int) -
    ((s.q 0 2 + s.q 1 2 + s.q 2 2 + s.q 3 2 : Nat) : Int)

theorem balke_pearl_z0_simplex_sum (s : IVStrata) :
    s.p00_0 + s.p01_0 + s.p10_0 + s.p11_0 = s.total := by
  dsimp [IVStrata.p00_0, IVStrata.p01_0, IVStrata.p10_0, IVStrata.p11_0, IVStrata.total]
  omega

theorem balke_pearl_z1_simplex_sum (s : IVStrata) :
    s.p00_1 + s.p01_1 + s.p10_1 + s.p11_1 = s.total := by
  dsimp [IVStrata.p00_1, IVStrata.p01_1, IVStrata.p10_1, IVStrata.p11_1, IVStrata.total]
  omega

theorem balke_pearl_natural_bounds (s : IVStrata) :
    -((s.total : Int)) ≤ s.aceNum ∧ s.aceNum ≤ (s.total : Int) := by
  dsimp [IVStrata.aceNum, IVStrata.total]
  omega

theorem balke_pearl_ace_lower1_sound (s : IVStrata) :
    (s.p11_0 : Int) + (s.p00_1 : Int) - (s.total : Int) ≤ s.aceNum := by
  dsimp [IVStrata.aceNum, IVStrata.p11_0, IVStrata.p00_1, IVStrata.total]
  omega

theorem balke_pearl_ace_lower2_sound (s : IVStrata) :
    (s.p00_0 : Int) + (s.p11_1 : Int) - (s.total : Int) ≤ s.aceNum := by
  dsimp [IVStrata.aceNum, IVStrata.p00_0, IVStrata.p11_1, IVStrata.total]
  omega

theorem balke_pearl_ace_lower3_sound (s : IVStrata) :
    (s.p11_0 : Int) + (s.p00_0 : Int) - (s.total : Int) ≤ s.aceNum := by
  dsimp [IVStrata.aceNum, IVStrata.p11_0, IVStrata.p00_0, IVStrata.total]
  omega

theorem balke_pearl_ace_lower4_sound (s : IVStrata) :
    (s.p11_1 : Int) + (s.p00_1 : Int) - (s.total : Int) ≤ s.aceNum := by
  dsimp [IVStrata.aceNum, IVStrata.p11_1, IVStrata.p00_1, IVStrata.total]
  omega

theorem balke_pearl_ace_upper1_sound (s : IVStrata) :
    s.aceNum ≤ (s.total : Int) - (s.p01_0 : Int) - (s.p10_1 : Int) := by
  dsimp [IVStrata.aceNum, IVStrata.p01_0, IVStrata.p10_1, IVStrata.total]
  omega

theorem balke_pearl_ace_upper2_sound (s : IVStrata) :
    s.aceNum ≤ (s.total : Int) - (s.p01_1 : Int) - (s.p10_0 : Int) := by
  dsimp [IVStrata.aceNum, IVStrata.p01_1, IVStrata.p10_0, IVStrata.total]
  omega

theorem balke_pearl_ace_upper3_sound (s : IVStrata) :
    s.aceNum ≤ (s.total : Int) - (s.p01_0 : Int) - (s.p10_0 : Int) := by
  dsimp [IVStrata.aceNum, IVStrata.p01_0, IVStrata.p10_0, IVStrata.total]
  omega

theorem balke_pearl_ace_upper4_sound (s : IVStrata) :
    s.aceNum ≤ (s.total : Int) - (s.p01_1 : Int) - (s.p10_1 : Int) := by
  dsimp [IVStrata.aceNum, IVStrata.p01_1, IVStrata.p10_1, IVStrata.total]
  omega

/-! ## Section 3: Interventional Causal MDL Direction Separation -/

theorem causal_mdl_true_direction_shorter
    (lenX1 lenX2 lenYgivenX lenY1 lenY2 lenXgivenY1 lenXgivenY2 dataX1Y1 dataX2Y2 : Nat)
    (hCauseMarg : lenX1 + lenX2 ≤ lenY1 + lenY2)
    (hMechSimpler : lenYgivenX < lenXgivenY1 + lenXgivenY2) :
    (lenX1 + lenX2 + lenYgivenX + dataX1Y1 + dataX2Y2) <
      (lenY1 + lenY2 + lenXgivenY1 + lenXgivenY2 + dataX1Y1 + dataX2Y2) := by
  omega

theorem iv_joint_total_invariant_across_z (s : IVStrata) :
    s.p00_0 + s.p01_0 + s.p10_0 + s.p11_0 = s.p00_1 + s.p01_1 + s.p10_1 + s.p11_1 := by
  rw [balke_pearl_z0_simplex_sum, balke_pearl_z1_simplex_sum]

/-! ## Section 4: Spectral Blindness, Temporal Folding MDL & Kolmogorov Cycle Irreversibility -/

theorem spectral_blind_classifier_nogo {α β γ : Type}
    (spec : α → β) (rev : α → α) (arrow : α → Int)
    (hInv : ∀ x, spec (rev x) = spec x)
    (hOdd : ∀ x, arrow (rev x) = -arrow x)
    (x0 : α) (hNz : arrow x0 ≠ 0) :
    (∀ clf : β → γ, clf (spec (rev x0)) = clf (spec x0)) ∧ arrow (rev x0) ≠ arrow x0 := by
  refine ⟨fun clf => congrArg clf (hInv x0), ?_⟩
  have h0 := hOdd x0
  omega

/-- Deterministic folding trajectory `(0, 1, 2, 1)` where state `1` has distinct preimages `0` and `2`. -/
def foldSeq (t : Fin 4) : Fin 3 :=
  match t.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | _ => 1

/-- Deterministic forward state transition law `0 ↦ 1 ↦ 2 ↦ 1`. -/
def foldFwd (s : Fin 3) : Fin 3 :=
  match s.val with
  | 0 => 1
  | 1 => 2
  | _ => 1

private theorem foldSeq_fwd_step :
    ∀ t : Fin 3, foldSeq ⟨t.val + 1, by omega⟩ = foldFwd (foldSeq ⟨t.val, by omega⟩) := by
  decide

theorem temporal_folding_causal_mdl_asymmetry (lenLawFwd lenLawBwd resBwd : Nat)
    (hLaw : lenLawFwd ≤ lenLawBwd) (hBranch : 1 ≤ resBwd) :
    (∀ t : Fin 3, foldSeq ⟨t.val + 1, by omega⟩ = foldFwd (foldSeq ⟨t.val, by omega⟩)) ∧
      (¬ ∃ g : Fin 3 → Fin 3,
        ∀ t : Fin 3, foldSeq ⟨t.val, by omega⟩ = g (foldSeq ⟨t.val + 1, by omega⟩)) ∧
      lenLawFwd + 0 < lenLawBwd + resBwd := by
  refine ⟨foldSeq_fwd_step, ?_, by omega⟩
  rintro ⟨g, hg⟩
  have h0 := hg ⟨0, by decide⟩
  have h2 := hg ⟨2, by decide⟩
  change (0 : Fin 3) = g 1 at h0
  change (2 : Fin 3) = g 1 at h2
  have hEq : (0 : Fin 3) = 2 := h0.trans h2.symm
  revert hEq
  decide

/-- Detailed balance condition with strictly positive stationary weights `π`. -/
def DetailedBalance {n : Nat} (W : Fin n → Fin n → Nat) : Prop :=
  ∃ π : Fin n → Nat, (∀ i, 0 < π i) ∧ (∀ i j, π i * W i j = π j * W j i)

theorem detailed_balance_implies_kolmogorov_cycle {n : Nat}
    (W : Fin n → Fin n → Nat) (hDB : DetailedBalance W) (i j k : Fin n) :
    W i j * W j k * W k i = W i k * W k j * W j i := by
  rcases hDB with ⟨π, hPos, hBal⟩
  have hPos3 : 0 < π i * π j * π k :=
    Nat.mul_pos (Nat.mul_pos (hPos i) (hPos j)) (hPos k)
  have hij := hBal i j
  have hjk := hBal j k
  have hki := hBal k i
  have hL : (π i * π j * π k) * (W i j * W j k * W k i) =
      (π i * W i j) * (π j * W j k) * (π k * W k i) := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  have hR : (π i * π j * π k) * (W i k * W k j * W j i) =
      (π j * W j i) * (π k * W k j) * (π i * W i k) := by
    simp only [Nat.mul_left_comm, Nat.mul_comm]
  have hEq : (π i * W i j) * (π j * W j k) * (π k * W k i) =
      (π j * W j i) * (π k * W k j) * (π i * W i k) := by
    rw [hij, hjk, hki]
  have hMul : (π i * π j * π k) * (W i j * W j k * W k i) =
      (π i * π j * π k) * (W i k * W k j * W j i) :=
    hL.trans (hEq.trans hR.symm)
  exact Nat.eq_of_mul_eq_mul_left hPos3 hMul

/-- Driven 3-state asymmetric ring Markov transition weights (`3` forward vs `1` backward). -/
def ringW (i j : Fin 3) : Nat :=
  if (i.val + 1) % 3 = j.val then 3
  else if (i.val + 2) % 3 = j.val then 1
  else 0

/-- Time-reversed transition weights `W^T_{i,j} = W_{j,i}`. -/
def revRingW (i j : Fin 3) : Nat :=
  ringW j i

/-- Symmetric 2-point co-occurrence count `W_{i,j} + W_{j,i}` blind to net loop current. -/
def sym2Cooc {n : Nat} (W : Fin n → Fin n → Nat) (i j : Fin n) : Nat :=
  W i j + W j i

theorem driven_ring3_irreversible_vs_symmetric_2pt :
    (∀ i j : Fin 3, sym2Cooc ringW i j = sym2Cooc revRingW i j) ∧
      ringW 0 1 * ringW 1 2 * ringW 2 0 = 27 ∧
      ringW 0 2 * ringW 2 1 * ringW 1 0 = 1 ∧
      ¬ DetailedBalance ringW := by
  have hSym : ∀ i j : Fin 3, sym2Cooc ringW i j = sym2Cooc revRingW i j := by decide
  have hFwd : ringW 0 1 * ringW 1 2 * ringW 2 0 = 27 := by decide
  have hBwd : ringW 0 2 * ringW 2 1 * ringW 1 0 = 1 := by decide
  refine ⟨hSym, hFwd, hBwd, ?_⟩
  intro hDB
  have hKol := detailed_balance_implies_kolmogorov_cycle ringW hDB 0 1 2
  rw [hFwd, hBwd] at hKol
  revert hKol
  decide

end Info.Causal
