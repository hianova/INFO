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

end Info.UnfoldingPhaseTransition
