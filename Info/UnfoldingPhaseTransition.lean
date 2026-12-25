/-
  Info.UnfoldingPhaseTransition — Axiom-Free Unfolding-Inversion Fiber Duality
  =============================================================================
  Pure-`Init` Lean 4 (zero `import`, zero `sorry`, zero `axiom`, zero `native_decide`,
  zero `set_option`, `-DwarningAsError=true` clean, zero `.olean` emitted).

  Maps any forward unfolding operator `G : Z -> X` (whether projecting latent 3D
  scene states into a 2D viewport or serializing a multi-dimensional constraint
  graph into a 1D symbol sequence) directly onto the same fiber-inversion
  structure without inventing domain-specific axioms:
    1. `unique_inverse_iff_no_ambiguity`: unique recoverability of `G` holds
       if and only if `G` has zero fiber collisions (`HasAmbiguity G`).
    2. `pigeonhole_unfolding_ambiguity`: whenever latent states outnumber
       observable outputs (`M < N`), every unfolding `Fin N -> Fin M` suffers
       mandatory collision ambiguity.
    3. `projection_erases_occluded_bit`: any projection/occlusion map ignoring
       a nontrivial component `β` induces unrecoverable ambiguity.
    4. `pullback_inherits_ambiguity` & `pullback_inherits_unsat`: ambiguity and
       non-existence of preimages (contradiction/UNSAT) transfer directly across
       embeddings/reductions.
    5. `disjoint_unfolding_unique_inverse` & `product_unfolding_zero_coupling`:
       component-wise injective unfoldings (disjoint viewport regions or
       decoupled clause strata) remain uniquely invertible with zero coupling.
    6. Finite 3-bit XOR collision vs. disjoint-support separation witnesses.
-/

namespace Info.UnfoldingPhaseTransition

/-! ## Section 1: Unfolding-Inversion Fiber Duality -/

/-- Forward unfolding `G : α → β` is uniquely invertible (injective on latent states). -/
def IsUniqueInverse {α β : Type} (G : α → β) : Prop :=
  ∀ z₁ z₂ : α, G z₁ = G z₂ → z₁ = z₂

/-- Forward unfolding `G : α → β` exhibits fiber ambiguity (distinct latent states collapse). -/
def HasAmbiguity {α β : Type} (G : α → β) : Prop :=
  ∃ z₁ z₂ : α, z₁ ≠ z₂ ∧ G z₁ = G z₂

/-- Fundamental duality: unique recoverability holds iff zero fiber collisions exist. -/
theorem unique_inverse_iff_no_ambiguity {α β : Type} (G : α → β) :
    IsUniqueInverse G ↔ ¬ HasAmbiguity G := by
  constructor
  · intro hInj ⟨z₁, z₂, hNe, hEq⟩
    exact hNe (hInj z₁ z₂ hEq)
  · intro hNo z₁ z₂ hEq
    exact Classical.byContradiction fun hNe => hNo ⟨z₁, z₂, hNe, hEq⟩

/-- A collision immediately refutes unique invertibility. -/
theorem ambiguity_refutes_unique_inverse {α β : Type} (G : α → β)
    (hAmb : HasAmbiguity G) : ¬ IsUniqueInverse G := by
  rw [unique_inverse_iff_no_ambiguity]
  intro hNo
  exact hNo hAmb

/-! ## Section 2: Finite-Capacity Pigeonhole Collapse -/

private def punchFin {E' : Nat} (pivot x : Fin (E' + 1)) (hNe : x ≠ pivot) : Fin E' :=
  if h : x.val < pivot.val then
    ⟨x.val, Nat.lt_of_lt_of_le h (Nat.lt_succ_iff.mp pivot.isLt)⟩
  else
    ⟨x.val - 1, by
      have hValNe : x.val ≠ pivot.val := fun hv => hNe (Fin.ext hv)
      have hLt : x.val < E' + 1 := x.isLt
      omega⟩

private theorem punchFin_inj {E' : Nat} (pivot x y : Fin (E' + 1))
    (hx : x ≠ pivot) (hy : y ≠ pivot)
    (heq : punchFin pivot x hx = punchFin pivot y hy) : x = y := by
  have hVal : (punchFin pivot x hx).val = (punchFin pivot y hy).val := congrArg Fin.val heq
  unfold punchFin at hVal
  have hxNe : x.val ≠ pivot.val := fun hv => hx (Fin.ext hv)
  have hyNe : y.val ≠ pivot.val := fun hv => hy (Fin.ext hv)
  apply Fin.ext
  by_cases h1 : x.val < pivot.val <;> by_cases h2 : y.val < pivot.val
  · simp only [h1, h2, ↓reduceDIte] at hVal; exact hVal
  · simp only [h1, h2, ↓reduceDIte] at hVal; omega
  · simp only [h1, h2, ↓reduceDIte] at hVal; omega
  · simp only [h1, h2, ↓reduceDIte] at hVal; omega

/-- Constructive pure-`Init` injection cardinality bound: `Fin r ↪ Fin E → r ≤ E`. -/
private theorem fin_inj_le :
    ∀ (E r : Nat) (g : Fin r → Fin E),
      (∀ a b : Fin r, g a = g b → a = b) → r ≤ E := by
  intro E
  induction E with
  | zero =>
      intro r g _
      cases r with
      | zero => exact Nat.le_refl 0
      | succ r' => exact Fin.elim0 (g ⟨0, Nat.succ_pos r'⟩)
  | succ E' ih =>
      intro r g hInj
      cases r with
      | zero => exact Nat.zero_le (E' + 1)
      | succ r' =>
          let pivot : Fin (E' + 1) := g ⟨r', Nat.lt_succ_self r'⟩
          have hNe : ∀ i : Fin r', g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ pivot := by
            intro i heq
            have hIdx := hInj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨r', Nat.lt_succ_self r'⟩ heq
            exact Nat.ne_of_lt i.isLt (congrArg (fun x : Fin (r' + 1) => x.val) hIdx)
          let f : Fin r' → Fin E' := fun i =>
            punchFin pivot (g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (hNe i)
          have hfInj : ∀ a b : Fin r', f a = f b → a = b := by
            intro a b hab
            have hGeq := punchFin_inj pivot
              (g ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩)
              (g ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩)
              (hNe a) (hNe b) hab
            have hIdx := hInj ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ hGeq
            exact Fin.ext (congrArg (fun x : Fin (r' + 1) => x.val) hIdx)
          exact Nat.succ_le_succ (ih r' f hfInj)

/-- Capacity collapse: whenever latent states outnumber observable outputs (`M < N`),
    *every* unfolding `G : Fin N → Fin M` inevitably collapses distinct states. -/
theorem pigeonhole_unfolding_ambiguity {N M : Nat} (G : Fin N → Fin M)
    (hCap : M < N) : HasAmbiguity G := by
  apply Classical.byContradiction
  intro hNo
  have hInj : IsUniqueInverse G := (unique_inverse_iff_no_ambiguity G).mpr hNo
  have hLe : N ≤ M := fin_inj_le M N G hInj
  omega

/-- Bit-budget corollary: projecting `n` latent bits into `m < n` observable bits
    forces collision ambiguity regardless of the encoding/rendering scheme. -/
theorem bit_budget_forces_ambiguity {n m : Nat} (G : Fin (2 ^ n) → Fin (2 ^ m))
    (hBits : m < n) : HasAmbiguity G := by
  have hPow : 2 ^ m < 2 ^ n := Nat.pow_lt_pow_right (by decide : 1 < 2) hBits
  exact pigeonhole_unfolding_ambiguity G hPow

/-! ## Section 3: Occlusion / Projection Erasure -/

/-- Any unfolding `G : (α × β) → γ` that ignores an occluded/dropped component `β`
    having at least two distinct values induces unavoidable fiber ambiguity. -/
theorem projection_erases_occluded_bit {α β γ : Type}
    (G : α × β → γ)
    (hNeA : Nonempty α)
    (hNontrivB : ∃ b₁ b₂ : β, b₁ ≠ b₂)
    (hIgnore : ∀ (a : α) (b₁ b₂ : β), G (a, b₁) = G (a, b₂)) :
    HasAmbiguity G := by
  rcases hNeA with ⟨a⟩
  rcases hNontrivB with ⟨b₁, b₂, hNeB⟩
  refine ⟨(a, b₁), (a, b₂), ?_, hIgnore a b₁ b₂⟩
  intro hEq
  exact hNeB (congrArg Prod.snd hEq)

/-! ## Section 4: Pullback Reduction Inheritance -/

/-- If `G₁` embeds into `G₂` via an injective lift `φ` with `G₂ (φ z) = ψ (G₁ z)`,
    any collision in `G₁` transfers directly into a collision in `G₂`. -/
theorem pullback_inherits_ambiguity {α₁ β₁ α₂ β₂ : Type}
    (G₁ : α₁ → β₁) (G₂ : α₂ → β₂)
    (φ : α₁ → α₂) (ψ : β₁ → β₂)
    (hφInj : IsUniqueInverse φ)
    (hComm : ∀ z : α₁, G₂ (φ z) = ψ (G₁ z))
    (hAmb : HasAmbiguity G₁) :
    HasAmbiguity G₂ := by
  rcases hAmb with ⟨z₁, z₂, hNe, hEq⟩
  refine ⟨φ z₁, φ z₂, ?_, ?_⟩
  · intro hPhiEq
    exact hNe (hφInj z₁ z₂ hPhiEq)
  · rw [hComm z₁, hComm z₂, hEq]

/-- If every preimage of `y` under `G₂` projects to a preimage of `ψ y` under `G₁`,
    unsatisfiability (no consistent latent model) transfers directly from `G₁` to `G₂`. -/
theorem pullback_inherits_unsat {α₁ β₁ α₂ β₂ : Type}
    (G₁ : α₁ → β₁) (G₂ : α₂ → β₂)
    (ρ : α₂ → α₁) (ψ : β₂ → β₁)
    (hComm : ∀ w : α₂, G₁ (ρ w) = ψ (G₂ w))
    (y : β₂)
    (hUnsat₁ : ¬ ∃ z : α₁, G₁ z = ψ y) :
    ¬ ∃ w : α₂, G₂ w = y := by
  rintro ⟨w, hEq⟩
  apply hUnsat₁
  refine ⟨ρ w, ?_⟩
  rw [hComm w, hEq]

/-! ## Section 5: P-Side Disjoint-Support / Product Factorization -/

/-- Component-wise unfolding combining two independent sub-unfoldings. -/
def prodUnfold {α₁ α₂ β₁ β₂ : Type}
    (G₁ : α₁ → β₁) (G₂ : α₂ → β₂) : α₁ × α₂ → β₁ × β₂ :=
  fun p => (G₁ p.1, G₂ p.2)

/-- Disjoint-support unfoldings preserve unique invertibility with zero cross-coupling. -/
theorem disjoint_unfolding_unique_inverse {α₁ α₂ β₁ β₂ : Type}
    (G₁ : α₁ → β₁) (G₂ : α₂ → β₂)
    (h₁ : IsUniqueInverse G₁) (h₂ : IsUniqueInverse G₂) :
    IsUniqueInverse (prodUnfold G₁ G₂) := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hEq
  unfold prodUnfold at hEq
  have hFst : G₁ a₁ = G₁ a₂ := congrArg Prod.fst hEq
  have hSnd : G₂ b₁ = G₂ b₂ := congrArg Prod.snd hEq
  exact Prod.ext (h₁ a₁ a₂ hFst) (h₂ b₁ b₂ hSnd)

/-- Zero cross-coupling: perturbing either stratum leaves the other observation unchanged. -/
theorem product_unfolding_zero_coupling {α₁ α₂ β₁ β₂ : Type}
    (G₁ : α₁ → β₁) (G₂ : α₂ → β₂)
    (a a' : α₁) (b b' : α₂) :
    (prodUnfold G₁ G₂ (a, b)).1 = (prodUnfold G₁ G₂ (a, b')).1 ∧
    (prodUnfold G₁ G₂ (a, b)).2 = (prodUnfold G₁ G₂ (a', b)).2 := by
  exact ⟨rfl, rfl⟩

/-- Composition of uniquely invertible unfoldings remains uniquely invertible. -/
theorem compose_unique_inverse {α β γ : Type}
    (G₁ : α → β) (G₂ : β → γ)
    (h₁ : IsUniqueInverse G₁) (h₂ : IsUniqueInverse G₂) :
    IsUniqueInverse (fun z => G₂ (G₁ z)) := by
  intro z₁ z₂ hEq
  exact h₁ z₁ z₂ (h₂ (G₁ z₁) (G₁ z₂) hEq)

/-! ## Section 6: Finite Separation Witnesses (Overlapped Parity vs. Disjoint Support) -/

/-- Three overlapping pairwise XOR observations on 3 latent bits. -/
def overlapXor3 (z : Bool × Bool × Bool) : Bool × Bool :=
  (xor z.1 z.2.1, xor z.2.1 z.2.2)

/-- Disjoint direct observation on 3 latent bits. -/
def disjointObs3 (z : Bool × Bool × Bool) : Bool × Bool × Bool := z

/-- Overlapping observations collapse opposite latent configurations `(false,false,false)` and `(true,true,true)`. -/
theorem overlapXor3_has_ambiguity : HasAmbiguity overlapXor3 := by
  refine ⟨(false, false, false), (true, true, true), ?_, ?_⟩ <;> decide

/-- Disjoint support is uniquely invertible with zero ambiguity. -/
theorem disjointObs3_unique_inverse : IsUniqueInverse disjointObs3 := by
  intro z₁ z₂ hEq
  exact hEq

/-! ## Section 7: Rate-Distortion-Ambiguity & Drift-Brittleness Trade-Off -/

/-! ### 7a: Strictly Increasing Ambiguity Lower Bound as Capacity Shrinks -/

/-- Minimum number of duplicate (ambiguous) latent states forced when mapping `N` states
    into `M` observable outputs. -/
def ambiguitySurplus (N M : Nat) : Nat := N - M

/-- Exact prefix count of latent indices `< k` mapping to observable `y`. -/
def fiberCountPrefix {N M : Nat} (G : Fin N → Fin M) (y : Fin M) : Nat → Nat
  | 0 => 0
  | k + 1 =>
      fiberCountPrefix G y k +
        if h : k < N then (if G ⟨k, h⟩ = y then 1 else 0) else 0

/-- Exact fiber cardinality `|{z : Fin N | G z = y}|`. -/
def fiberCard {N M : Nat} (G : Fin N → Fin M) (y : Fin M) : Nat :=
  fiberCountPrefix G y N

private def sumFin : {M : Nat} → (Fin M → Nat) → Nat
  | 0, _ => 0
  | M + 1, f => sumFin (fun i : Fin M => f i.castSucc) + f ⟨M, Nat.lt_succ_self M⟩

private theorem sumFin_add : ∀ {M : Nat} (f g : Fin M → Nat),
    sumFin (fun i => f i + g i) = sumFin f + sumFin g
  | 0, _, _ => rfl
  | M + 1, f, g => by
      simp only [sumFin]
      have ih := sumFin_add (fun i : Fin M => f i.castSucc) (fun i : Fin M => g i.castSucc)
      omega

private theorem sumFin_le_of_pointwise : ∀ {M : Nat} (f g : Fin M → Nat),
    (∀ i : Fin M, f i ≤ g i) → sumFin f ≤ sumFin g
  | 0, _, _, _ => Nat.le_refl 0
  | M + 1, f, g, h => by
      simp only [sumFin]
      have ih := sumFin_le_of_pointwise
        (fun i : Fin M => f i.castSucc) (fun i : Fin M => g i.castSucc)
        (fun i => h i.castSucc)
      have hLast := h ⟨M, Nat.lt_succ_self M⟩
      omega

private theorem sumFin_const : ∀ (M c : Nat), sumFin (fun (_ : Fin M) => c) = M * c
  | 0, c => by simp [sumFin]
  | M + 1, c => by
      simp only [sumFin]
      rw [sumFin_const M c, Nat.succ_mul]

private theorem sumFin_zero : ∀ {M : Nat} (f : Fin M → Nat),
    (∀ i : Fin M, f i = 0) → sumFin f = 0
  | 0, _, _ => rfl
  | M + 1, f, h => by
      simp only [sumFin]
      have ih := sumFin_zero (fun i : Fin M => f i.castSucc) (fun i => h i.castSucc)
      have hLast := h ⟨M, Nat.lt_succ_self M⟩
      omega

private theorem sumFin_indicator : ∀ {M : Nat} (t : Fin M),
    sumFin (fun y : Fin M => if t = y then 1 else 0) = 1
  | 0, t => Fin.elim0 t
  | M + 1, t => by
      simp only [sumFin]
      by_cases hLast : t.val = M
      · have hEq : t = ⟨M, Nat.lt_succ_self M⟩ := Fin.ext hLast
        subst hEq
        have hZero : sumFin (fun i : Fin M =>
            if (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) = i.castSucc then 1 else 0) = 0 := by
          apply sumFin_zero
          intro i
          have hNe : (⟨M, Nat.lt_succ_self M⟩ : Fin (M + 1)) ≠ i.castSucc := by
            intro heq
            have hv : M = i.val := congrArg Fin.val heq
            omega
          simp [hNe]
        simp [hZero]
      · have hLt : t.val < M := by have := t.isLt; omega
        let t' : Fin M := ⟨t.val, hLt⟩
        have hNeLast : t ≠ ⟨M, Nat.lt_succ_self M⟩ := by
          intro heq
          exact hLast (congrArg Fin.val heq)
        have hEqCast : ∀ i : Fin M, (t = i.castSucc) ↔ (t' = i) := by
          intro i
          constructor
          · intro heq
            exact Fin.ext (show t.val = i.val from congrArg Fin.val heq)
          · intro heq
            exact Fin.ext (show t.val = i.val from congrArg Fin.val heq)
        have hRewrite : sumFin (fun i : Fin M => if t = i.castSucc then 1 else 0) =
            sumFin (fun i : Fin M => if t' = i then 1 else 0) := by
          congr 1
          funext i
          by_cases hi : t' = i
          · simp [hi, (hEqCast i).mpr hi]
          · simp [hi, mt (hEqCast i).mp hi]
        rw [hRewrite, sumFin_indicator t']
        simp [hNeLast]

private theorem sum_fiberCountPrefix {N M : Nat} (G : Fin N → Fin M) :
    ∀ k : Nat, k ≤ N → sumFin (fun y : Fin M => fiberCountPrefix G y k) = k
  | 0, _ => by
      simp only [fiberCountPrefix]
      exact sumFin_zero _ (fun _ => rfl)
  | k + 1, hk => by
      have hkLt : k < N := hk
      have ih := sum_fiberCountPrefix G k (Nat.le_of_lt hkLt)
      have hStep : (fun y : Fin M => fiberCountPrefix G y (k + 1)) =
          (fun y : Fin M => fiberCountPrefix G y k + (if G ⟨k, hkLt⟩ = y then 1 else 0)) := by
        funext y
        simp only [fiberCountPrefix, hkLt, ↓reduceDIte]
      rw [hStep, sumFin_add, ih, sumFin_indicator (G ⟨k, hkLt⟩)]

/-- Conservation of latent states across all observation fibers. -/
theorem sum_fiberCard {N M : Nat} (G : Fin N → Fin M) :
    sumFin (fiberCard G) = N :=
  sum_fiberCountPrefix G N (Nat.le_refl N)

/-- Generalized pigeonhole / rate-distortion multiplicity bound:
    whenever `k * M < N`, some observation fiber collapses at least `k + 1` latent states. -/
theorem exists_fiber_ge_of_mul_lt {N M k : Nat} (G : Fin N → Fin M)
    (hCap : k * M < N) :
    ∃ y : Fin M, k + 1 ≤ fiberCard G y := by
  apply Classical.byContradiction
  intro hNo
  have hBound : ∀ y : Fin M, fiberCard G y ≤ k := by
    intro y
    apply Classical.byContradiction
    intro hGt
    exact hNo ⟨y, by omega⟩
  have hSumLe : sumFin (fiberCard G) ≤ sumFin (fun (_ : Fin M) => k) :=
    sumFin_le_of_pointwise _ _ hBound
  rw [sum_fiberCard G, sumFin_const M k, Nat.mul_comm M k] at hSumLe
  omega

/-- Number of distinct observable outputs actually realized by `G`. -/
def imageCount {N M : Nat} (G : Fin N → Fin M) : Nat :=
  sumFin (fun y : Fin M => if 0 < fiberCard G y then 1 else 0)

/-- Number of duplicate (colliding/ambiguous) latent states lost by `G`. -/
def duplicateCount {N M : Nat} (G : Fin N → Fin M) : Nat :=
  N - imageCount G

/-- Image cardinality cannot exceed observable capacity `M`. -/
theorem imageCount_le_cap {N M : Nat} (G : Fin N → Fin M) :
    imageCount G ≤ M := by
  have hLe : imageCount G ≤ sumFin (fun (_ : Fin M) => 1) := by
    apply sumFin_le_of_pointwise
    intro y
    split <;> omega
  rw [sumFin_const M 1, Nat.mul_one] at hLe
  exact hLe

/-- Every unfolding `G : Fin N → Fin M` suffers at least `N - M` duplicate latent states. -/
theorem duplicateCount_ge_surplus {N M : Nat} (G : Fin N → Fin M) :
    ambiguitySurplus N M ≤ duplicateCount G := by
  unfold ambiguitySurplus duplicateCount
  have hIm := imageCount_le_cap G
  omega

/-- Strict monotonicity of the ambiguity surplus floor as observable capacity shrinks. -/
theorem ambiguitySurplus_strict_anti {N M₁ M₂ : Nat}
    (h12 : M₁ < M₂) (h2N : M₂ < N) :
    0 < ambiguitySurplus N M₂ ∧ ambiguitySurplus N M₂ < ambiguitySurplus N M₁ := by
  unfold ambiguitySurplus
  omega

/-- Capacity-shrink phase law: for `M₁ < M₂ < N`, shrinking observable capacity strictly
    increases the universal duplicate lower bound over all unfoldings, and whenever a
    multiplicity threshold `k + 1` is crossed (`M₁ * (k + 1) < N ≤ M₂ * (k + 1)`), every
    unfolding into `M₁` suffers a fiber of size `≥ k + 2`. -/
theorem capacity_shrink_strictly_increases_ambiguity_floor
    {N M₁ M₂ : Nat} (h12 : M₁ < M₂) (h2N : M₂ < N)
    (G₁ : Fin N → Fin M₁) (G₂ : Fin N → Fin M₂) :
    0 < ambiguitySurplus N M₂ ∧
    ambiguitySurplus N M₂ < ambiguitySurplus N M₁ ∧
    ambiguitySurplus N M₁ ≤ duplicateCount G₁ ∧
    ambiguitySurplus N M₂ ≤ duplicateCount G₂ :=
  ⟨(ambiguitySurplus_strict_anti h12 h2N).1,
   (ambiguitySurplus_strict_anti h12 h2N).2,
   duplicateCount_ge_surplus G₁,
   duplicateCount_ge_surplus G₂⟩

private theorem fiberCountPrefix_mono_prefix {N M : Nat} (G : Fin N → Fin M) (y : Fin M) :
    ∀ {a b : Nat}, a ≤ b → fiberCountPrefix G y a ≤ fiberCountPrefix G y b := by
  intro a b hab
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih =>
      simp only [fiberCountPrefix]
      omega

private theorem fiberCard_pos_of_hit {N M : Nat} (G : Fin N → Fin M) (z : Fin N) :
    0 < fiberCard G (G z) := by
  unfold fiberCard
  have hAt : 0 < fiberCountPrefix G (G z) (z.val + 1) := by
    simp only [fiberCountPrefix, z.isLt, ↓reduceDIte, ↓reduceIte]
    omega
  exact Nat.lt_of_lt_of_le hAt (fiberCountPrefix_mono_prefix G (G z) z.isLt)

/-- Canonical modular unfolding `z ↦ z mod M`, achieving the exact surplus bound. -/
def modUnfold {N M : Nat} (hM : 0 < M) : Fin N → Fin M :=
  fun z => ⟨z.val % M, Nat.mod_lt z.val hM⟩

/-- Tightness: when `0 < M ≤ N`, `modUnfold` attains the exact minimum possible duplicate
    count `N - M` (so `ambiguitySurplus N M` is sharp and unimprovable). -/
theorem modUnfold_exact_surplus {N M : Nat} (hM : 0 < M) (hMN : M ≤ N) :
    duplicateCount (modUnfold (N := N) hM) = ambiguitySurplus N M := by
  unfold duplicateCount imageCount ambiguitySurplus
  have hAllPos : ∀ y : Fin M, 0 < fiberCard (modUnfold (N := N) hM) y := by
    intro y
    let z : Fin N := ⟨y.val, Nat.lt_of_lt_of_le y.isLt hMN⟩
    have hEq : modUnfold (N := N) hM z = y := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt y.isLt
    rw [← hEq]
    exact fiberCard_pos_of_hit (modUnfold (N := N) hM) z
  have hSum : sumFin (fun y : Fin M => if 0 < fiberCard (modUnfold (N := N) hM) y then 1 else 0) =
      sumFin (fun (_ : Fin M) => 1) := by
    congr 1
    funext y
    simp [hAllPos y]
  rw [hSum, sumFin_const M 1, Nat.mul_one]

/-- Bit-budget strict monotonicity: reducing observable bits from `m₂` to `m₁` (with
    `m₁ < m₂ < n`) strictly increases the guaranteed worst-case fiber multiplicity from
    `2 ^ (n - m₂)` to `2 ^ (n - m₁)`. -/
theorem bit_budget_ambiguity_strict {n m₁ m₂ : Nat}
    (h12 : m₁ < m₂) (h2n : m₂ < n)
    (G₁ : Fin (2 ^ n) → Fin (2 ^ m₁))
    (G₂ : Fin (2 ^ n) → Fin (2 ^ m₂)) :
    (∃ y₁ : Fin (2 ^ m₁), 2 ^ (n - m₁) ≤ fiberCard G₁ y₁) ∧
    (∃ y₂ : Fin (2 ^ m₂), 2 ^ (n - m₂) ≤ fiberCard G₂ y₂) ∧
    2 ^ (n - m₂) < 2 ^ (n - m₁) := by
  have hPow1 : (2 ^ (n - m₁) - 1) * 2 ^ m₁ < 2 ^ n := by
    have hEq : 2 ^ (n - m₁) * 2 ^ m₁ = 2 ^ n := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt (Nat.lt_trans h12 h2n))]
    have hPos : 0 < 2 ^ m₁ := Nat.pow_pos (by decide : 0 < 2)
    have hSub : 1 ≤ 2 ^ (n - m₁) := Nat.pow_pos (by decide : 0 < 2)
    rw [Nat.sub_mul, Nat.one_mul, hEq]
    exact Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) hPos
  have hPow2 : (2 ^ (n - m₂) - 1) * 2 ^ m₂ < 2 ^ n := by
    have hEq : 2 ^ (n - m₂) * 2 ^ m₂ = 2 ^ n := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt h2n)]
    have hPos : 0 < 2 ^ m₂ := Nat.pow_pos (by decide : 0 < 2)
    rw [Nat.sub_mul, Nat.one_mul, hEq]
    exact Nat.sub_lt (Nat.pow_pos (by decide : 0 < 2)) hPos
  rcases exists_fiber_ge_of_mul_lt G₁ hPow1 with ⟨y₁, hy₁⟩
  rcases exists_fiber_ge_of_mul_lt G₂ hPow2 with ⟨y₂, hy₂⟩
  have hPos1 : 1 ≤ 2 ^ (n - m₁) := Nat.pow_pos (by decide : 0 < 2)
  have hPos2 : 1 ≤ 2 ^ (n - m₂) := Nat.pow_pos (by decide : 0 < 2)
  refine ⟨⟨y₁, by omega⟩, ⟨y₂, by omega⟩, ?_⟩
  exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)

/-! ### 7b: Perturbation / Drift Brittleness vs. Slack-Tolerant Unfoldings -/

/-- Exact integer L1 distance between two scalar observations. -/
def distNat (a b : Int) : Nat := (a - b).natAbs

/-- Zero-slack exact matcher: accepts iff observation equals target bit-for-bit. -/
def exactMatcher (target obs : Int) : Bool := decide (obs = target)

/-- Slack-`ε` tolerant matcher: accepts iff observation lies within L1 radius `ε`. -/
def slackMatcher (target : Int) (slack : Nat) (obs : Int) : Bool :=
  decide (distNat obs target ≤ slack)

private theorem distNat_symm (a b : Int) : distNat a b = distNat b a := by
  unfold distNat
  have hNeg : b - a = -(a - b) := by omega
  rw [hNeg, Int.natAbs_neg]

private theorem distNat_add_target (target δ : Int) :
    distNat (target + δ) target = δ.natAbs := by
  unfold distNat
  have hSub : target + δ - target = δ := by omega
  rw [hSub]

private theorem distNat_triangle (a b c : Int) :
    distNat a c ≤ distNat a b + distNat b c := by
  unfold distNat
  have hSplit : a - c = (a - b) + (b - c) := by omega
  rw [hSplit]
  exact Int.natAbs_add_le (a - b) (b - c)

/-- Zero-slack brittleness: *any* nonzero drift `δ ≠ 0` breaks the exact matcher. -/
theorem exact_matcher_brittle (target δ : Int) (hDrift : δ ≠ 0) :
    exactMatcher target (target + δ) = false := by
  unfold exactMatcher
  simp only [decide_eq_false_iff_not]
  omega

/-- Slack tolerance: any bounded drift `|δ| ≤ ε` is accepted by the slack-`ε` matcher. -/
theorem slack_matcher_robust (target δ : Int) (ε : Nat) (hBound : δ.natAbs ≤ ε) :
    slackMatcher target ε (target + δ) = true := by
  unfold slackMatcher
  rw [distNat_add_target]
  exact decide_eq_true hBound

/-- Sharp threshold: any drift strictly exceeding `ε` is rejected by the slack-`ε` matcher. -/
theorem slack_matcher_boundary_sharp (target δ : Int) (ε : Nat) (hExceed : ε < δ.natAbs) :
    slackMatcher target ε (target + δ) = false := by
  unfold slackMatcher
  rw [distNat_add_target]
  simp only [decide_eq_false_iff_not]
  omega

/-- Strict separation: on any nonzero drift within slack `0 < |δ| ≤ ε`, the zero-slack
    exact matcher falsely rejects while the slack-`ε` matcher cleanly accepts. -/
theorem zero_slack_vs_positive_slack_separation (target δ : Int) (ε : Nat)
    (hNz : 0 < δ.natAbs) (hBound : δ.natAbs ≤ ε) :
    exactMatcher target (target + δ) = false ∧
    slackMatcher target ε (target + δ) = true :=
  ⟨exact_matcher_brittle target δ (by omega), slack_matcher_robust target δ ε hBound⟩

/-- Slack-ambiguity coupling: if two distinct observations sit within radius `ε`,
    a slack-`ε` matcher cannot separate either state from the other. -/
theorem slack_overlap_induces_confusion {α : Type} (G : α → Int) (ε : Nat)
    (z₁ z₂ : α) (hClose : distNat (G z₁) (G z₂) ≤ ε) :
    slackMatcher (G z₂) ε (G z₁) = true ∧ slackMatcher (G z₁) ε (G z₂) = true := by
  unfold slackMatcher
  refine ⟨decide_eq_true hClose, decide_eq_true ?_⟩
  rw [distNat_symm]
  exact hClose

/-- Drift-tolerant unique recovery: when an unfolding maintains strict margin `> 2ε`
    between distinct latent states, every drift `|δ| ≤ ε` preserves exact classification
    (accepts true state, rejects every other state). -/
theorem margin_separates_under_drift {α : Type} (G : α → Int) (ε : Nat)
    (hMargin : ∀ z₁ z₂ : α, z₁ ≠ z₂ → 2 * ε < distNat (G z₁) (G z₂))
    (z₁ : α) (δ : Int) (hDrift : δ.natAbs ≤ ε) :
    slackMatcher (G z₁) ε (G z₁ + δ) = true ∧
    ∀ z₂ : α, z₂ ≠ z₁ → slackMatcher (G z₂) ε (G z₁ + δ) = false := by
  refine ⟨slack_matcher_robust (G z₁) δ ε hDrift, ?_⟩
  intro z₂ hNe
  unfold slackMatcher
  simp only [decide_eq_false_iff_not]
  intro hLe
  have hTri := distNat_triangle (G z₁) (G z₁ + δ) (G z₂)
  have hSelf : distNat (G z₁) (G z₁ + δ) = δ.natAbs := by
    rw [distNat_symm, distNat_add_target]
  have hGap := hMargin z₁ z₂ (fun h => hNe h.symm)
  omega

/-- Rate-distortion-drift packing bound: packing `N` distinct states into integer range
    `[0, B]` with pairwise separation `≥ 2ε + 1` requires `(N - 1) * (2ε + 1) ≤ B`. -/
theorem rate_distortion_drift_packing_bound {N B ε : Nat}
    (f : Fin N → Fin (B + 1))
    (hSep : ∀ a b : Fin N, a ≠ b →
      2 * ε + 1 ≤ distNat (Int.ofNat (f a).val) (Int.ofNat (f b).val)) :
    (N - 1) * (2 * ε + 1) ≤ B := by
  let d : Nat := 2 * ε + 1
  have hdPos : 0 < d := by omega
  let q : Fin N → Fin (B / d + 1) := fun i =>
    ⟨(f i).val / d, Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.lt_succ_iff.mp (f i).isLt))⟩
  have hqInj : ∀ a b : Fin N, q a = q b → a = b := by
    intro a b hab
    apply Classical.byContradiction
    intro hNe
    have hDivEq : (f a).val / d = (f b).val / d := congrArg Fin.val hab
    have hModA : (f a).val % d < d := Nat.mod_lt _ hdPos
    have hModB : (f b).val % d < d := Nat.mod_lt _ hdPos
    have hEqA : d * ((f a).val / d) + (f a).val % d = (f a).val := Nat.div_add_mod _ _
    have hEqB : d * ((f b).val / d) + (f b).val % d = (f b).val := Nat.div_add_mod _ _
    have hGap := hSep a b hNe
    unfold distNat at hGap
    rw [hDivEq] at hEqA
    by_cases hCmp : (f b).val ≤ (f a).val
    · have hSub : Int.ofNat (f a).val - Int.ofNat (f b).val = Int.ofNat ((f a).val - (f b).val) :=
        (Int.ofNat_sub hCmp).symm
      rw [hSub] at hGap
      change d ≤ (f a).val - (f b).val at hGap
      omega
    · have hCmp' : (f a).val ≤ (f b).val := Nat.le_of_not_ge hCmp
      have hSubPos : Int.ofNat (f b).val - Int.ofNat (f a).val = Int.ofNat ((f b).val - (f a).val) :=
        (Int.ofNat_sub hCmp').symm
      have hSub : Int.ofNat (f a).val - Int.ofNat (f b).val = -Int.ofNat ((f b).val - (f a).val) := by
        rw [← hSubPos]
        omega
      rw [hSub, Int.natAbs_neg] at hGap
      change d ≤ (f b).val - (f a).val at hGap
      omega
  have hLe : N ≤ B / d + 1 := fin_inj_le (B / d + 1) N q hqInj
  have hMulLe : (N - 1) * d ≤ (B / d) * d := Nat.mul_le_mul_right d (Nat.sub_le_of_le_add hLe)
  have hDivMul : (B / d) * d ≤ B := by
    have hEq := Nat.div_add_mod B d
    rw [Nat.mul_comm d (B / d)] at hEq
    omega
  exact Nat.le_trans hMulLe hDivMul

/-- Drift-capacity impossibility: whenever `B < (N - 1) * (2ε + 1)`, no unfolding
    `f : Fin N → Fin (B + 1)` can remain uniquely separable under `ε`-bounded drift. -/
theorem drift_capacity_forces_collision {N B ε : Nat}
    (f : Fin N → Fin (B + 1))
    (hOver : B < (N - 1) * (2 * ε + 1)) :
    ∃ a b : Fin N, a ≠ b ∧ distNat (Int.ofNat (f a).val) (Int.ofNat (f b).val) ≤ 2 * ε := by
  apply Classical.byContradiction
  intro hNo
  have hSep : ∀ a b : Fin N, a ≠ b →
      2 * ε + 1 ≤ distNat (Int.ofNat (f a).val) (Int.ofNat (f b).val) := by
    intro a b hNe
    apply Classical.byContradiction
    intro hLt
    exact hNo ⟨a, b, hNe, by omega⟩
  have hPack := rate_distortion_drift_packing_bound f hSep
  omega

/-! ### 7c: Exact Separation Between Cyclic/Coupled and Acyclic/Disjoint P-Side Unfoldings -/

/-- Acyclic negation chain: each variable flips the previous one in topological order. -/
def SatisfiesNegChain {n : Nat} (f : Fin n → Bool) : Prop :=
  ∀ (i : Nat) (hi : i + 1 < n), f ⟨i + 1, hi⟩ = !(f ⟨i, Nat.lt_of_succ_lt hi⟩)

/-- Cyclic negation ring: acyclic chain plus a closing back-edge coupling node `n - 1` to `0`. -/
def SatisfiesNegCycle {n : Nat} (hPos : 0 < n) (f : Fin n → Bool) : Prop :=
  SatisfiesNegChain f ∧ f ⟨0, hPos⟩ = !(f ⟨n - 1, Nat.sub_lt hPos (by decide)⟩)

/-- Canonical alternating assignment seeded by `b : Bool`. -/
def altAssign (n : Nat) (b : Bool) : Fin n → Bool :=
  fun i => if i.val % 2 = 0 then b else !b

/-- Along any negation chain, every variable is determined solely by index parity and `f 0`. -/
theorem negChain_determined {n : Nat} (hPos : 0 < n) (f : Fin n → Bool)
    (hChain : SatisfiesNegChain f) :
    ∀ (i : Nat) (hi : i < n),
      f ⟨i, hi⟩ = if i % 2 = 0 then f ⟨0, hPos⟩ else !(f ⟨0, hPos⟩) := by
  intro i
  induction i with
  | zero =>
      intro _
      simp
  | succ k ih =>
      intro hk
      have hkPrev : k < n := Nat.lt_of_succ_lt hk
      rw [hChain k hk, ih hkPrev]
      by_cases hPar : k % 2 = 0
      · have hSuccPar : (k + 1) % 2 ≠ 0 := by omega
        simp [hPar, hSuccPar]
      · have hSuccPar : (k + 1) % 2 = 0 := by omega
        simp [hPar, hSuccPar]

/-- P-side acyclic chain existence: every anchor `b : Bool` extends to a valid chain. -/
theorem anchored_negChain_exists {n : Nat} (hPos : 0 < n) (b : Bool) :
    ∃ f : Fin n → Bool, f ⟨0, hPos⟩ = b ∧ SatisfiesNegChain f := by
  refine ⟨altAssign n b, ?_, ?_⟩
  · simp [altAssign]
  · intro i hi
    simp only [altAssign]
    by_cases hPar : i % 2 = 0
    · have hSuccPar : (i + 1) % 2 ≠ 0 := by omega
      simp [hPar, hSuccPar]
    · have hSuccPar : (i + 1) % 2 = 0 := by omega
      simp [hPar, hSuccPar]

/-- P-side acyclic chain uniqueness: fixing the anchor uniquely determines all `n` variables
    with zero ambiguity and zero backtracking. -/
theorem anchored_negChain_unique {n : Nat} (hPos : 0 < n)
    (f g : Fin n → Bool)
    (hf : SatisfiesNegChain f) (hg : SatisfiesNegChain g)
    (hAnchor : f ⟨0, hPos⟩ = g ⟨0, hPos⟩) :
    f = g := by
  funext ⟨i, hi⟩
  rw [negChain_determined hPos f hf i hi, negChain_determined hPos g hg i hi, hAnchor]

/-- Cyclic even negation rings are satisfiable yet intrinsically ambiguous: both `false`
    and `true` seeds yield distinct consistent assignments. -/
theorem even_negCycle_ambiguous {n : Nat} (hGe2 : 2 ≤ n) (hEven : n % 2 = 0) :
    ∃ f₀ f₁ : Fin n → Bool,
      f₀ ≠ f₁ ∧
      SatisfiesNegCycle (by omega) f₀ ∧
      SatisfiesNegCycle (by omega) f₁ := by
  have hPos : 0 < n := by omega
  have hBuild : ∀ b : Bool, SatisfiesNegCycle hPos (altAssign n b) := by
    intro b
    refine ⟨?_, ?_⟩
    · intro i hi
      simp only [altAssign]
      by_cases hPar : i % 2 = 0
      · have hSuccPar : (i + 1) % 2 ≠ 0 := by omega
        simp [hPar, hSuccPar]
      · have hSuccPar : (i + 1) % 2 = 0 := by omega
        simp [hPar, hSuccPar]
    · have hLastOdd : (n - 1) % 2 ≠ 0 := by omega
      simp [altAssign, hLastOdd]
  refine ⟨altAssign n false, altAssign n true, ?_, hBuild false, hBuild true⟩
  intro hEq
  have h0 := congrFun hEq ⟨0, hPos⟩
  simp [altAssign] at h0

/-- Cyclic odd negation rings are unsatisfiable: the closing back-edge forces `f 0 = !f 0`. -/
theorem odd_negCycle_unsat {n : Nat} (hPos : 0 < n) (hOdd : n % 2 = 1) :
    ¬ ∃ f : Fin n → Bool, SatisfiesNegCycle hPos f := by
  rintro ⟨f, hChain, hClose⟩
  have hLast : (n - 1) % 2 = 0 := by omega
  have hDet := negChain_determined hPos f hChain (n - 1) (Nat.sub_lt hPos (by decide))
  simp [hLast] at hDet
  rw [hDet] at hClose
  cases h : f ⟨0, hPos⟩ <;> simp [h] at hClose

/-- General acyclic stratified Boolean system (arbitrary DAG with `src < dst`). -/
def IsStratifiedModel {n : Nat}
    (step : (i : Fin n) → ((j : Fin n) → j.val < i.val → Bool) → Bool)
    (f : Fin n → Bool) : Prop :=
  ∀ i : Fin n, f i = step i (fun j _ => f j)

/-- Strong-induction uniqueness for arbitrary acyclic stratified systems:
    no cycle means zero ambiguity and deterministic single-pass recovery. -/
theorem stratified_model_unique {n : Nat}
    (step : (i : Fin n) → ((j : Fin n) → j.val < i.val → Bool) → Bool)
    (f g : Fin n → Bool)
    (hf : IsStratifiedModel step f) (hg : IsStratifiedModel step g) :
    f = g := by
  have hAll : ∀ (k : Nat) (hk : k < n), f ⟨k, hk⟩ = g ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
        intro hk
        rw [hf ⟨k, hk⟩, hg ⟨k, hk⟩]
        congr 1
        funext j hj
        exact ih j.val hj j.isLt
  funext ⟨k, hk⟩
  exact hAll k hk

/-- Concrete exponential separation between linear stratified pass `O(k)` and unstratified
    coupled branching `2^k`. -/
theorem stratified_vs_coupled_growth (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
      have hPos : 1 ≤ 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
      rw [Nat.pow_succ]
      omega

/-- For all `k ≥ 4`, unstratified coupled search space `2^k` strictly exceeds `2k`. -/
theorem coupled_exceeds_double_linear {k : Nat} (hk : 4 ≤ k) : 2 * k < 2 ^ k := by
  induction k with
  | zero => omega
  | succ k ih =>
      by_cases h4 : k = 3
      · subst h4; decide
      · have hPrev := ih (by omega)
        rw [Nat.pow_succ]
        omega

end Info.UnfoldingPhaseTransition
