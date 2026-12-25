/-
  Info.CompressionPhaseTransition
  ===============================
  Self-contained Pure-`Init` Lean 4 formalization of the 3-stage
  **Compression-to-NP Phase Transition**:

    Stage 1 — Linear Superposition (MC = 0)
      F₂-linear and F₂-affine maps over `Fin n → Bool`: composition closure,
      affine-triple characterization, kernel/coset fiber structure, unconditional
      solvability of acyclic XOR-paths, and exact zero-holonomy solvability of
      XOR-cycles (`∃ x, SatisfiesXorCycle c x ↔ cycleHolonomy c = false`) and
      vector-valued linear cycles over `Vec k`.

    Stage 2 — Classical POD/ASM Skeleton
      Zero-residual lumpable coarse-graining (matching `Info.Emergence` style),
      RG composition closure, anti-constant guard, decomposition of a micro-system
      into a compressible zero-residual shell plus an irreducible boundary skeleton,
      constructive pure-`Init` finite pigeonhole principle, exact minimal-cardinality
      and bit-length lower bounds for lossless boundary projections, and tightness
      of the skeleton quotient.

    Stage 3 — Nonlinear Scissor → Sheaf H¹ / NP Emergence
      Proof that nonlinear `Bool.and` coupling breaks F₂-affine closure (both on
      `Fin 2` and for any distinct pair of coordinates in `Fin n`, `n ≥ 2`).
      Finite Constraint Sheaf / Čech 1-cocycle model (`EdgeSheaf`, `PatchSheaf`,
      `LocalPatch`, `LocallySat`, `GlobalSection`, `IsCoboundary`,
      `HolonomyObstruction`), coboundary holonomy vanishing on arbitrary closed
      walks, and two constructive frustration witnesses:
        • `frustratedTriangle`: twisted 3-cycle Čech 1-cocycle (`H¹ ≠ 0`)
        • `borromeanAndSheaf`: 3-patch nonlinear `Bool.and`-coupled sheaf that is
          locally satisfiable, pairwise satisfiable, leaves every single site free,
          breaks F₂-affine closure on every patch, yet has no global section.
      Concludes with the unified `compression_to_np_phase_separation` theorem.

  Constraints: zero `import`, zero `sorry`, zero `axiom`, zero `native_decide`,
  zero `set_option`, zero `admit`.
-/

namespace Info.CompressionPhaseTransition

/-! ## Section 0: Finite Boolean Vectors `Vec n` and `F₂` Algebra -/

/-- Boolean vector of dimension `n` over `F₂`. -/
abbrev Vec (n : Nat) := Fin n → Bool

/-- Zero vector in `F₂ⁿ`. -/
def vecZero (n : Nat) : Vec n := fun _ => false

/-- Componentwise `F₂` addition (XOR). -/
def vecXor {n : Nat} (a b : Vec n) : Vec n := fun i => xor (a i) (b i)

theorem vecXor_comm {n : Nat} (a b : Vec n) : vecXor a b = vecXor b a := by
  funext i
  exact Bool.xor_comm (a i) (b i)

theorem vecXor_assoc {n : Nat} (a b c : Vec n) :
    vecXor (vecXor a b) c = vecXor a (vecXor b c) := by
  funext i
  exact Bool.xor_assoc (a i) (b i) (c i)

theorem vecXor_self {n : Nat} (a : Vec n) : vecXor a a = vecZero n := by
  funext i
  exact Bool.xor_self (a i)

theorem vecXor_zero_right {n : Nat} (a : Vec n) : vecXor a (vecZero n) = a := by
  funext i
  exact Bool.xor_false (a i)

theorem vecXor_zero_left {n : Nat} (a : Vec n) : vecXor (vecZero n) a = a := by
  funext i
  exact Bool.false_xor (a i)

theorem vecXor_cancel_left {n : Nat} (a b : Vec n) :
    vecXor a (vecXor a b) = b := by
  rw [← vecXor_assoc, vecXor_self, vecXor_zero_left]

theorem vecXor_cancel_right {n : Nat} (a b : Vec n) :
    vecXor (vecXor a b) b = a := by
  rw [vecXor_assoc, vecXor_self, vecXor_zero_right]

theorem vecXor_eq_zero_iff {n : Nat} (a b : Vec n) :
    vecXor a b = vecZero n ↔ a = b := by
  constructor
  · intro h
    funext i
    have hi : xor (a i) (b i) = false := congrFun h i
    cases ha : a i <;> cases hb : b i <;> simp_all
  · intro h
    subst h
    exact vecXor_self a

theorem xor_eq_iff_eq_xor (a b c : Bool) : xor a b = c ↔ b = xor a c := by
  cases a <;> cases b <;> cases c <;> decide

/-- Cyclic successor on `Fin n` (for `n > 0`). -/
def nextFin {n : Nat} (hn : 0 < n) (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Prefix XOR of `c : Fin n → Bool` over indices `0, 1, ..., k - 1`. -/
def prefixXor {n : Nat} (c : Vec n) : Nat → Bool
  | 0 => false
  | k + 1 =>
    if h : k < n then xor (prefixXor c k) (c ⟨k, h⟩) else prefixXor c k

/-- Total holonomy (XOR sum of all entries) of a scalar 1-cochain `c : Vec n`. -/
def cycleHolonomy {n : Nat} (c : Vec n) : Bool := prefixXor c n

/-- Prefix XOR of a vector-valued 1-cochain `c : Fin n → Vec m`. -/
def vecPrefixXor {n m : Nat} (c : Fin n → Vec m) : Nat → Vec m
  | 0 => vecZero m
  | k + 1 =>
    if h : k < n then vecXor (vecPrefixXor c k) (c ⟨k, h⟩) else vecPrefixXor c k

/-- Total vector holonomy of `c : Fin n → Vec m`. -/
def vecCycleHolonomy {n m : Nat} (c : Fin n → Vec m) : Vec m := vecPrefixXor c n

theorem vecPrefixXor_eval {n m : Nat} (c : Fin n → Vec m) (k : Nat) (j : Fin m) :
    vecPrefixXor c k j = prefixXor (fun i => c i j) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold vecPrefixXor prefixXor
    split
    · exact congrArg (fun b => xor b (c ⟨k, _⟩ j)) ih
    · exact ih

theorem vecCycleHolonomy_eval {n m : Nat} (c : Fin n → Vec m) (j : Fin m) :
    vecCycleHolonomy c j = cycleHolonomy (fun i => c i j) :=
  vecPrefixXor_eval c n j

/-- Prefix XOR step lemma for in-bounds index `k < n`. -/
private theorem prefixXor_succ_lt {n : Nat} (c : Vec n) {k : Nat} (hk : k < n) :
    prefixXor c (k + 1) = xor (prefixXor c k) (c ⟨k, hk⟩) := by
  rw [prefixXor]
  simp only [hk, ↓reduceDIte]

private theorem bool_xor_shift_linear (a b c : Bool) :
    xor (xor (xor a b) c) c = xor (xor (xor a c) c) (xor (xor b c) c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_xor_triple_offset (a b d c : Bool) :
    xor (xor (xor a b) d) c = xor (xor (xor a c) (xor b c)) (xor d c) := by
  cases a <;> cases b <;> cases d <;> cases c <;> rfl

private theorem bool_xor_triple_shift (a b c : Bool) :
    xor (xor (xor a b) c) c = xor (xor a c) (xor b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_xor_self_cancel_mid (a b : Bool) :
    xor a (xor a b) = b := by
  cases a <;> cases b <;> rfl

private theorem bool_xor_eq_false_imp_eq (a b : Bool) :
    xor a b = false → a = b := by
  cases a <;> cases b <;> decide

private theorem bool_xor_coset_step (a a0 b b0 d d0 c : Bool)
    (h1 : xor a b = c) (h2 : xor a0 b0 = c) (ih : xor a a0 = xor d d0) :
    xor b b0 = xor d d0 := by
  cases a <;> cases a0 <;> cases b <;> cases b0 <;> cases d <;> cases d0 <;> cases c <;> simp_all

private theorem bool_xor_coset_inv (a a0 b b0 d d0 c : Bool)
    (h0 : xor a0 b0 = c) (hs1 : xor a a0 = xor d d0) (hs2 : xor b b0 = xor d d0) :
    xor a b = c := by
  cases a <;> cases a0 <;> cases b <;> cases b0 <;> cases d <;> cases d0 <;> cases c <;> simp_all

private theorem bool_xor_last_cancel (a b : Bool) :
    xor (xor a b) b = a := by
  cases a <;> cases b <;> rfl

private theorem bool_xor_coboundary_step (a b d : Bool) :
    xor (xor a b) (xor b d) = xor a d := by
  cases a <;> cases b <;> cases d <;> rfl

private theorem fin3_cases {P : Fin 3 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) (h2 : P ⟨2, by decide⟩) :
    ∀ x : Fin 3, P x := by
  intro ⟨v, hv⟩
  match v with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2
  | n + 3 => omega

/-! ## Section 1: Stage 1 — Linear Superposition (MC = 0) -/

/-- `f : Vec n → Vec m` is `F₂`-linear if it preserves XOR addition. -/
def IsF2Linear {n m : Nat} (f : Vec n → Vec m) : Prop :=
  ∀ x y : Vec n, f (vecXor x y) = vecXor (f x) (f y)

/-- `f : Vec n → Vec m` is `F₂`-affine if it is an `F₂`-linear map plus a constant offset. -/
def IsF2Affine {n m : Nat} (f : Vec n → Vec m) : Prop :=
  ∃ (L : Vec n → Vec m) (c : Vec m), IsF2Linear L ∧ ∀ x : Vec n, f x = vecXor (L x) c

/-- Every `F₂`-linear map fixes the zero vector. -/
theorem f2Linear_map_zero {n m : Nat} {f : Vec n → Vec m} (hf : IsF2Linear f) :
    f (vecZero n) = vecZero m := by
  have h := hf (vecZero n) (vecZero n)
  rw [vecXor_self] at h
  rw [vecXor_self] at h
  exact h

/-- The identity map is `F₂`-linear. -/
theorem f2Linear_id (n : Nat) : IsF2Linear (fun x : Vec n => x) := fun _ _ => rfl

/-- The zero map is `F₂`-linear. -/
theorem f2Linear_zero (n m : Nat) : IsF2Linear (fun _ : Vec n => vecZero m) := by
  intro _ _
  symm
  exact vecXor_self (vecZero m)

/-- Composition of `F₂`-linear maps is `F₂`-linear. -/
theorem f2Linear_comp {n m k : Nat} {f : Vec n → Vec m} {g : Vec m → Vec k}
    (hf : IsF2Linear f) (hg : IsF2Linear g) :
    IsF2Linear (fun x => g (f x)) := by
  intro x y
  dsimp only
  rw [hf x y, hg (f x) (f y)]

/-- Every `F₂`-linear map is `F₂`-affine (with zero constant offset). -/
theorem f2Affine_of_linear {n m : Nat} {f : Vec n → Vec m} (hf : IsF2Linear f) :
    IsF2Affine f :=
  ⟨f, vecZero m, hf, fun x => (vecXor_zero_right (f x)).symm⟩

/-- Every constant map is `F₂`-affine. -/
theorem f2Affine_const {n m : Nat} (c : Vec m) :
    IsF2Affine (fun _ : Vec n => c) :=
  ⟨fun _ => vecZero m, c, f2Linear_zero n m, fun _ => (vecXor_zero_left c).symm⟩

/-- The identity map is `F₂`-affine. -/
theorem f2Affine_id (n : Nat) : IsF2Affine (fun x : Vec n => x) :=
  f2Affine_of_linear (f2Linear_id n)

/-- Composition of `F₂`-affine maps is `F₂`-affine (Stage 1 MC = 0 closure). -/
theorem f2Affine_comp {n m k : Nat} {f : Vec n → Vec m} {g : Vec m → Vec k}
    (hf : IsF2Affine f) (hg : IsF2Affine g) :
    IsF2Affine (fun x => g (f x)) := by
  rcases hf with ⟨Lf, cf, hLf, hfeq⟩
  rcases hg with ⟨Lg, cg, hLg, hgeq⟩
  refine ⟨fun x => Lg (Lf x), vecXor (Lg cf) cg, f2Linear_comp hLf hLg, ?_⟩
  intro x
  dsimp only
  rw [hfeq x, hgeq (vecXor (Lf x) cf), hLg (Lf x) cf, vecXor_assoc]

/-- `f` is `F₂`-affine iff shifting out its value at `0` yields an `F₂`-linear map. -/
theorem f2Affine_iff_shift_linear {n m : Nat} (f : Vec n → Vec m) :
    IsF2Affine f ↔ IsF2Linear (fun x => vecXor (f x) (f (vecZero n))) := by
  constructor
  · rintro ⟨L, c, hL, hfeq⟩
    intro x y
    dsimp only
    rw [hfeq (vecXor x y), hfeq x, hfeq y, hfeq (vecZero n), f2Linear_map_zero hL,
        vecXor_zero_left, hL x y]
    funext i
    exact bool_xor_shift_linear (L x i) (L y i) (c i)
  · intro hLin
    refine ⟨fun x => vecXor (f x) (f (vecZero n)), f (vecZero n), hLin, ?_⟩
    intro x
    exact (vecXor_cancel_right (f x) (f (vecZero n))).symm

/-- Triple-XOR identity characterizing `F₂`-affine maps (no quadratic cross-term). -/
theorem f2Affine_xor_triple {n m : Nat} {f : Vec n → Vec m} (hf : IsF2Affine f)
    (x y z : Vec n) :
    f (vecXor (vecXor x y) z) = vecXor (vecXor (f x) (f y)) (f z) := by
  rcases hf with ⟨L, c, hL, hfeq⟩
  rw [hfeq, hfeq x, hfeq y, hfeq z, hL, hL]
  funext i
  exact bool_xor_triple_offset (L x i) (L y i) (L z i) (c i)

/-- Exact characterization: `f` is `F₂`-affine iff it satisfies the triple-XOR identity. -/
theorem f2Affine_iff_xor_triple {n m : Nat} (f : Vec n → Vec m) :
    IsF2Affine f ↔
      ∀ x y z : Vec n, f (vecXor (vecXor x y) z) = vecXor (vecXor (f x) (f y)) (f z) := by
  constructor
  · exact fun hf => f2Affine_xor_triple hf
  · intro hTriple
    rw [f2Affine_iff_shift_linear]
    intro x y
    have h := hTriple x y (vecZero n)
    rw [vecXor_zero_right] at h
    dsimp only
    rw [h]
    funext i
    exact bool_xor_triple_shift (f x i) (f y i) (f (vecZero n) i)

/-- Kernel of a map `L : Vec n → Vec m`. -/
def ker {n m : Nat} (L : Vec n → Vec m) (x : Vec n) : Prop :=
  L x = vecZero m

theorem zero_mem_ker {n m : Nat} {L : Vec n → Vec m} (hL : IsF2Linear L) :
    ker L (vecZero n) :=
  f2Linear_map_zero hL

theorem ker_xor_closed {n m : Nat} {L : Vec n → Vec m} (hL : IsF2Linear L)
    {x y : Vec n} (hx : ker L x) (hy : ker L y) :
    ker L (vecXor x y) := by
  unfold ker at *
  rw [hL x y, hx, hy, vecXor_self]

/-- Exact coset structure of linear-system solutions: if `L x₀ = b`, then
    the solution set `{x | L x = b}` equals the affine coset `x₀ ⊕ ker L`. -/
theorem linear_solution_coset {n m : Nat} {L : Vec n → Vec m} (hL : IsF2Linear L)
    {x₀ : Vec n} {b : Vec m} (h₀ : L x₀ = b) (x : Vec n) :
    L x = b ↔ ker L (vecXor x x₀) := by
  unfold ker
  rw [hL x x₀, h₀, vecXor_eq_zero_iff]

/-- Exact coset structure of affine-system solutions: if `f` is `F₂`-affine with
    linear part `L` and `f x₀ = b`, then `f x = b ↔ ker L (x ⊕ x₀)`. -/
theorem affine_solution_coset {n m : Nat} {L : Vec n → Vec m} {c : Vec m}
    (hL : IsF2Linear L) {x₀ : Vec n} {b : Vec m}
    (h₀ : vecXor (L x₀) c = b) (x : Vec n) :
    vecXor (L x) c = b ↔ ker L (vecXor x x₀) := by
  unfold ker
  rw [hL x x₀, vecXor_eq_zero_iff]
  rw [← h₀]
  constructor
  · intro h
    have hc := congrArg (fun v => vecXor v c) h
    simpa only [vecXor_cancel_right] using hc
  · intro h
    rw [h]

/-- Explicit bijection between `ker L` and any nonempty fiber `{x | L x = b}`
    via translation by a particular solution `x₀`. -/
theorem linear_fiber_bijection {n m : Nat} {L : Vec n → Vec m} (hL : IsF2Linear L)
    {x₀ : Vec n} {b : Vec m} (h₀ : L x₀ = b) :
    ∃ (toFiber : {k : Vec n // ker L k} → {x : Vec n // L x = b})
      (fromFiber : {x : Vec n // L x = b} → {k : Vec n // ker L k}),
      (∀ k, fromFiber (toFiber k) = k) ∧ (∀ x, toFiber (fromFiber x) = x) := by
  let toFiber : {k : Vec n // ker L k} → {x : Vec n // L x = b} := fun ⟨k, hk⟩ =>
    ⟨vecXor k x₀, by
      rw [hL k x₀, hk, h₀, vecXor_zero_left]⟩
  let fromFiber : {x : Vec n // L x = b} → {k : Vec n // ker L k} := fun ⟨x, hx⟩ =>
    ⟨vecXor x x₀, (linear_solution_coset hL h₀ x).mp hx⟩
  refine ⟨toFiber, fromFiber, ?_, ?_⟩
  · rintro ⟨k, hk⟩
    apply Subtype.ext
    exact vecXor_cancel_right k x₀
  · rintro ⟨x, hx⟩
    apply Subtype.ext
    exact vecXor_cancel_right x x₀

/-- A global assignment `x : Vec n` satisfies a cyclic system of XOR edge constraints
    `x_i ⊕ x_{(i+1) mod n} = c_i` for every edge `i : Fin n`. -/
def SatisfiesXorCycle {n : Nat} (hn : 0 < n) (c : Vec n) (x : Vec n) : Prop :=
  ∀ i : Fin n, xor (x i) (x (nextFin hn i)) = c i

/-- Every individual edge constraint of an XOR cycle is trivially locally satisfiable. -/
theorem xorCycle_every_edge_locally_sat {n : Nat} (c : Vec n) (i : Fin n) :
    ∃ u v : Bool, xor u v = c i :=
  ⟨false, c i, Bool.false_xor (c i)⟩

/-- Telescoping lemma: along any solution `x` of an XOR cycle, `prefixXor c k = x 0 ⊕ x k`. -/
private theorem prefixXor_eq_telescope {n : Nat} (hn : 0 < n) (c x : Vec n)
    (hsat : SatisfiesXorCycle hn c x) :
    ∀ k : Nat, (hk : k < n) → prefixXor c k = xor (x ⟨0, hn⟩) (x ⟨k, hk⟩) := by
  intro k
  induction k with
  | zero =>
    intro hk
    exact (Bool.xor_self (x ⟨0, hn⟩)).symm
  | succ k ih =>
    intro hk
    have hk' : k < n := Nat.lt_of_succ_lt hk
    have ihk := ih hk'
    have hstep := hsat ⟨k, hk'⟩
    have hnext : nextFin hn ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt hk
    rw [hnext] at hstep
    unfold prefixXor
    simp only [hk', ↓reduceDIte]
    rw [ihk, ← hstep, ← Bool.xor_assoc, Bool.xor_assoc (x ⟨0, hn⟩), Bool.xor_self, Bool.xor_false]

/-- Exact zero-holonomy solvability of XOR cycles (Stage 1: zero local-to-global
    obstruction when net holonomy vanishes). -/
theorem xorCycle_solvable_iff_zero_holonomy {n : Nat} (hn : 0 < n) (c : Vec n) :
    (∃ x : Vec n, SatisfiesXorCycle hn c x) ↔ cycleHolonomy c = false := by
  constructor
  · rintro ⟨x, hsat⟩
    cases n with
    | zero => exact absurd hn (Nat.lt_irrefl 0)
    | succ m =>
      have hm : m < m + 1 := Nat.lt_succ_self m
      have hpref := prefixXor_eq_telescope hn c x hsat m hm
      have hlast := hsat ⟨m, hm⟩
      have hwrap : nextFin hn ⟨m, hm⟩ = ⟨0, hn⟩ := by
        apply Fin.ext
        exact Nat.mod_self (m + 1)
      rw [hwrap] at hlast
      unfold cycleHolonomy
      rw [prefixXor_succ_lt c hm, hpref, ← hlast]
      rw [Bool.xor_comm (x ⟨0, hn⟩) (x ⟨m, hm⟩), Bool.xor_self]
  · intro hhol
    refine ⟨fun i => prefixXor c i.val, ?_⟩
    intro i
    have hi : i.val < n := i.isLt
    by_cases hlast : i.val + 1 < n
    · have hnext : nextFin hn i = ⟨i.val + 1, hlast⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hlast
      rw [hnext]
      change xor (prefixXor c i.val) (prefixXor c (i.val + 1)) = c i
      rw [prefixXor_succ_lt c hi]
      exact bool_xor_self_cancel_mid (prefixXor c i.val) (c i)
    · have heq : i.val + 1 = n := Nat.le_antisymm hi (Nat.le_of_not_lt hlast)
      have hnext : nextFin hn i = ⟨0, hn⟩ := by
        apply Fin.ext
        change (i.val + 1) % n = 0
        rw [heq, Nat.mod_self]
      rw [hnext]
      change xor (prefixXor c i.val) false = c i
      rw [Bool.xor_false]
      have hstep : prefixXor c (i.val + 1) = xor (prefixXor c i.val) (c i) :=
        prefixXor_succ_lt c hi
      rw [heq] at hstep
      unfold cycleHolonomy at hhol
      rw [hhol] at hstep
      exact bool_xor_eq_false_imp_eq (prefixXor c i.val) (c i) hstep.symm

/-- Any two solutions of the same XOR cycle differ by a global constant shift. -/
theorem xorCycle_solution_coset {n : Nat} (hn : 0 < n) (c x₀ x : Vec n)
    (h₀ : SatisfiesXorCycle hn c x₀) :
    SatisfiesXorCycle hn c x ↔ ∀ i : Fin n, xor (x i) (x₀ i) = xor (x ⟨0, hn⟩) (x₀ ⟨0, hn⟩) := by
  constructor
  · intro hx i
    have hgo : ∀ k : Nat, (hk : k < n) →
        xor (x ⟨k, hk⟩) (x₀ ⟨k, hk⟩) = xor (x ⟨0, hn⟩) (x₀ ⟨0, hn⟩) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro hk
        have hk' : k < n := Nat.lt_of_succ_lt hk
        have h1 := hx ⟨k, hk'⟩
        have h2 := h₀ ⟨k, hk'⟩
        have hnext : nextFin hn ⟨k, hk'⟩ = ⟨k + 1, hk⟩ := by
          apply Fin.ext
          exact Nat.mod_eq_of_lt hk
        rw [hnext] at h1 h2
        exact bool_xor_coset_step _ _ _ _ _ _ _ h1 h2 (ih hk')
    exact hgo i.val i.isLt
  · intro hshift i
    exact bool_xor_coset_inv _ _ _ _ _ _ _ (h₀ i) (hshift i) (hshift (nextFin hn i))

/-- Vector-valued cyclic XOR constraint system over `Vec m`. -/
def SatisfiesVecCycle {n m : Nat} (hn : 0 < n) (c : Fin n → Vec m) (x : Fin n → Vec m) : Prop :=
  ∀ i : Fin n, vecXor (x i) (x (nextFin hn i)) = c i

/-- General vector-valued zero-holonomy solvability theorem over `F₂ᵐ`. -/
theorem vecCycle_solvable_iff_zero_holonomy {n m : Nat} (hn : 0 < n) (c : Fin n → Vec m) :
    (∃ x : Fin n → Vec m, SatisfiesVecCycle hn c x) ↔ vecCycleHolonomy c = vecZero m := by
  constructor
  · rintro ⟨x, hsat⟩
    funext j
    rw [vecCycleHolonomy_eval]
    exact (xorCycle_solvable_iff_zero_holonomy hn (fun i => c i j)).mp
      ⟨fun i => x i j, fun i => congrFun (hsat i) j⟩
  · intro hhol
    refine ⟨fun i j => prefixXor (fun t => c t j) i.val, ?_⟩
    intro i
    funext j
    have hj : cycleHolonomy (fun t => c t j) = false := by
      rw [← vecCycleHolonomy_eval]
      exact congrFun hhol j
    have hi : i.val < n := i.isLt
    by_cases hlast : i.val + 1 < n
    · have hnext : nextFin hn i = ⟨i.val + 1, hlast⟩ := by
        apply Fin.ext
        exact Nat.mod_eq_of_lt hlast
      rw [hnext]
      change xor (prefixXor (fun t => c t j) i.val) (prefixXor (fun t => c t j) (i.val + 1)) = c i j
      rw [prefixXor_succ_lt (fun t => c t j) hi]
      exact bool_xor_self_cancel_mid (prefixXor (fun t => c t j) i.val) (c i j)
    · have heq : i.val + 1 = n := Nat.le_antisymm hi (Nat.le_of_not_lt hlast)
      have hnext : nextFin hn i = ⟨0, hn⟩ := by
        apply Fin.ext
        change (i.val + 1) % n = 0
        rw [heq, Nat.mod_self]
      rw [hnext]
      change xor (prefixXor (fun t => c t j) i.val) false = c i j
      rw [Bool.xor_false]
      have hstep : prefixXor (fun t => c t j) (i.val + 1) =
          xor (prefixXor (fun t => c t j) i.val) (c i j) :=
        prefixXor_succ_lt (fun t => c t j) hi
      rw [heq] at hstep
      unfold cycleHolonomy at hj
      rw [hj] at hstep
      exact bool_xor_eq_false_imp_eq (prefixXor (fun t => c t j) i.val) (c i j) hstep.symm

/-- Any acyclic path of `n` XOR constraints is unconditionally globally solvable
    (zero local-to-global obstruction in the absence of cycles). -/
theorem xorPath_always_solvable {n : Nat} (c : Vec n) :
    ∃ x : Vec (n + 1), ∀ i : Fin n,
      xor (x ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (x ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩) = c i := by
  refine ⟨fun i => prefixXor c i.val, ?_⟩
  intro i
  change xor (prefixXor c i.val) (prefixXor c (i.val + 1)) = c i
  rw [prefixXor_succ_lt c i.isLt]
  exact bool_xor_self_cancel_mid (prefixXor c i.val) (c i)

/-! ## Section 2: Stage 2 — Classical POD/ASM Skeleton & Pigeonhole Lower Bound -/

/-- Exact causal closure (deterministic lumpability): `φ ∘ step = macroStep ∘ φ`
    (matching `Info.Emergence.IsLumpable` style). -/
def IsLumpable {State Macro : Type}
    (step : State → State) (φ : State → Macro) (macroStep : Macro → Macro) : Prop :=
  ∀ s : State, φ (step s) = macroStep (φ s)

/-- Exact conservation law: `φ` is invariant under every micro-transition. -/
def IsConserved {State Macro : Type}
    (step : State → State) (φ : State → Macro) : Prop :=
  ∀ s : State, φ (step s) = φ s

/-- Anti-constant non-triviality guard: `φ` distinguishes at least two micro-states. -/
def IsNonTrivial {State Macro : Type} (φ : State → Macro) : Prop :=
  ∃ s₁ s₂ : State, φ s₁ ≠ φ s₂

/-- Discrete `t`-step iteration operator. -/
def iterStep {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterStep f n x)

theorem conserved_iff_lumpable_id {State Macro : Type}
    (step : State → State) (φ : State → Macro) :
    IsConserved step φ ↔ IsLumpable step φ id :=
  Iff.rfl

/-- Multi-step RG commutation: lumpable projections commute with `t`-step dynamics. -/
theorem lumpable_iter_commutes {State Macro : Type}
    (step : State → State) (φ : State → Macro) (macroStep : Macro → Macro)
    (hLump : IsLumpable step φ macroStep) :
    ∀ (t : Nat) (s : State), φ (iterStep step t s) = iterStep macroStep t (φ s) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ n ih =>
    intro s
    dsimp [iterStep]
    rw [hLump (iterStep step n s), ih s]

/-- RG composition closure preserves deterministic lumpability. -/
theorem rg_composition_preserves_lumpability {State Macro₁ Macro₂ : Type}
    (step : State → State)
    (φ₁ : State → Macro₁) (m₁ : Macro₁ → Macro₁)
    (φ₂ : Macro₁ → Macro₂) (m₂ : Macro₂ → Macro₂)
    (h1 : IsLumpable step φ₁ m₁) (h2 : IsLumpable m₁ φ₂ m₂) :
    IsLumpable step (φ₂ ∘ φ₁) m₂ := by
  intro s
  dsimp [Function.comp]
  rw [h1 s, h2 (φ₁ s)]

/-- Any constant projection fails the anti-constant non-triviality guard. -/
theorem constant_map_fails_nontriviality {State Macro : Type} (c : Macro) :
    ¬ IsNonTrivial (fun _ : State => c) := by
  rintro ⟨_, _, hNeq⟩
  exact hNeq rfl

/-- Decomposition of a micro-system over `Shell × Skeleton` into a compressible
    zero-residual shell and an irreducible classical POD/ASM boundary skeleton. -/
structure SkeletonDecomp (Shell Skel : Type) where
  microStep : Shell × Skel → Shell × Skel
  macroStep : Skel → Skel
  lumpable  : IsLumpable microStep Prod.snd macroStep

/-- Zero-residual shell independence: varying the compressible shell never alters
    the next boundary skeleton state. -/
theorem shell_is_compressible_zero_residual {Shell Skel : Type}
    (D : SkeletonDecomp Shell Skel) (s₁ s₂ : Shell) (b : Skel) :
    (D.microStep (s₁, b)).2 = (D.microStep (s₂, b)).2 := by
  rw [D.lumpable (s₁, b), D.lumpable (s₂, b)]

/-- Multi-step shell independence: the entire boundary trajectory depends solely on
    the initial skeleton state `b`. -/
theorem skeleton_iter_indep_of_shell {Shell Skel : Type}
    (D : SkeletonDecomp Shell Skel) (t : Nat) (s₁ s₂ : Shell) (b : Skel) :
    (iterStep D.microStep t (s₁, b)).2 = (iterStep D.microStep t (s₂, b)).2 := by
  rw [lumpable_iter_commutes D.microStep Prod.snd D.macroStep D.lumpable t (s₁, b),
      lumpable_iter_commutes D.microStep Prod.snd D.macroStep D.lumpable t (s₂, b)]

/-- Lossless projection (left-invertible encoding) on a domain `B`. -/
def IsLosslessOn (B Obs : Type) (π : B → Obs) : Prop :=
  ∃ decode : Obs → B, ∀ b : B, decode (π b) = b

/-- Any lossless projection is injective (preserves distinctness of every element). -/
theorem lossless_implies_injective {B Obs : Type} {π : B → Obs}
    (h : IsLosslessOn B Obs π) : Function.Injective π := by
  rcases h with ⟨decode, hdec⟩
  intro b₁ b₂ heq
  have h1 := congrArg decode heq
  rw [hdec b₁, hdec b₂] at h1
  exact h1

/-- Constructive pure-`Init` Finite Pigeonhole Principle:
    no function `Fin m → Fin n` with `n < m` can avoid collisions. -/
theorem fin_pigeonhole_no_inj :
    ∀ {m n : Nat}, n < m → ∀ f : Fin m → Fin n, ∃ i j : Fin m, i ≠ j ∧ f i = f j := by
  intro m n
  induction n generalizing m with
  | zero =>
    intro hlt f
    exact Fin.elim0 (f ⟨0, hlt⟩)
  | succ n ih =>
    intro hlt f
    cases m with
    | zero => exact absurd hlt (Nat.not_lt_zero _)
    | succ m' =>
      have hlt' : n < m' := Nat.lt_of_succ_lt_succ hlt
      let last : Fin (m' + 1) := ⟨m', Nat.lt_succ_self m'⟩
      by_cases hcoll : ∃ i : Fin m', f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f last
      · rcases hcoll with ⟨i, hi⟩
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, last, ?_, hi⟩
        intro heq
        have hval : i.val = m' := congrArg Fin.val heq
        exact Nat.ne_of_lt i.isLt hval
      · let gSwap : Fin m' → Fin n := fun i =>
          let y := f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
          if hy : y.val < (f last).val then
            ⟨y.val, Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ (f last).isLt)⟩
          else
            have hne : y.val ≠ (f last).val := by
              intro hval
              exact hcoll ⟨i, Fin.ext hval⟩
            have hgt : (f last).val < y.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hy) hne.symm
            ⟨y.val - 1, by
              have h1 : y.val ≤ n := Nat.le_of_lt_succ y.isLt
              omega⟩
        rcases ih hlt' gSwap with ⟨i, j, hij, hgij⟩
        refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩, ?_, ?_⟩
        · intro heq
          have hv : i.val = j.val := congrArg (fun x : Fin (m' + 1) => x.val) heq
          exact hij (Fin.ext hv)
        · have hval : (gSwap i).val = (gSwap j).val := congrArg Fin.val hgij
          have hne_i : (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val ≠ (f last).val := by
            intro hv; exact hcoll ⟨i, Fin.ext hv⟩
          have hne_j : (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val ≠ (f last).val := by
            intro hv; exact hcoll ⟨j, Fin.ext hv⟩
          have hgi : (gSwap i).val =
              if (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val < (f last).val then
                (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val
              else (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩).val - 1 := by
            dsimp only [gSwap]
            split <;> rfl
          have hgj : (gSwap j).val =
              if (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val < (f last).val then
                (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val
              else (f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩).val - 1 := by
            dsimp only [gSwap]
            split <;> rfl
          rw [hgi, hgj] at hval
          split at hval <;> split at hval <;> apply Fin.ext <;> omega

/-- Exact minimal-description cardinality lower bound: any lossless projection
    from `Fin m` to `Fin n` satisfies `m ≤ n`. -/
theorem lossless_fin_card_le {m n : Nat} (π : Fin m → Fin n)
    (hLossless : IsLosslessOn (Fin m) (Fin n) π) : m ≤ n := by
  by_cases hle : m ≤ n
  · exact hle
  · have hlt : n < m := Nat.lt_of_not_ge hle
    rcases fin_pigeonhole_no_inj hlt π with ⟨i, j, hij, hfeq⟩
    exact absurd (lossless_implies_injective hLossless hfeq) hij

/-- POD/ASM Boundary Skeleton Lower Bound: for a micro-system `Shell × Fin k`
    with nonempty shell `s₀`, any projection `π : Shell × Fin k → Fin r` that
    allows lossless recovery of the boundary skeleton `Fin k` must satisfy `k ≤ r`. -/
theorem boundary_projection_card_lower_bound {Shell : Type} {k r : Nat}
    (s₀ : Shell) (π : Shell × Fin k → Fin r)
    (hRec : ∃ dec : Fin r → Fin k, ∀ s : Shell, ∀ b : Fin k, dec (π (s, b)) = b) :
    k ≤ r := by
  rcases hRec with ⟨dec, hdec⟩
  exact lossless_fin_card_le (fun b => π (s₀, b)) ⟨dec, fun b => hdec s₀ b⟩

/-- Exact tightness of the classical POD skeleton quotient: discarding the
    zero-residual shell achieves `r = k`, matching the pigeonhole lower bound. -/
theorem skeleton_quotient_is_optimal {Shell : Type} {k : Nat}
    (D : SkeletonDecomp Shell (Fin k)) :
    (∀ s₁ s₂ : Shell, ∀ b : Fin k, (D.microStep (s₁, b)).2 = (D.microStep (s₂, b)).2) ∧
    (∃ dec : Fin k → Fin k, ∀ s : Shell, ∀ b : Fin k, dec ((s, b).2) = b) ∧
    (∀ r : Nat, ∀ _ : Shell, ∀ π : Shell × Fin k → Fin r,
      (∃ dec : Fin r → Fin k, ∀ s : Shell, ∀ b : Fin k, dec (π (s, b)) = b) → k ≤ r) :=
  ⟨fun s₁ s₂ b => shell_is_compressible_zero_residual D s₁ s₂ b,
   ⟨id, fun _ _ => rfl⟩,
   fun _ s₀ π hRec => boundary_projection_card_lower_bound s₀ π hRec⟩

/-- Bit-length lower bound: if a lossless boundary representation fits into
    `bits` classical bits (`r ≤ 2 ^ bits`), then `k ≤ 2 ^ bits`. -/
theorem boundary_bits_lower_bound {Shell : Type} {k r bits : Nat}
    (s₀ : Shell) (π : Shell × Fin k → Fin r)
    (hRec : ∃ dec : Fin r → Fin k, ∀ s : Shell, ∀ b : Fin k, dec (π (s, b)) = b)
    (hBits : r ≤ 2 ^ bits) :
    k ≤ 2 ^ bits :=
  Nat.le_trans (boundary_projection_card_lower_bound s₀ π hRec) hBits

/-! ## Section 3: Stage 3 — Nonlinear Scissor, Constraint Sheaf H¹ & NP Emergence -/

/-- 2-input linear XOR gate lifted to `Vec 2 → Vec 1`. -/
def xor2 (v : Vec 2) : Vec 1 := fun _ => xor (v ⟨0, by decide⟩) (v ⟨1, by decide⟩)

/-- 2-input nonlinear AND gate lifted to `Vec 2 → Vec 1`. -/
def and2 (v : Vec 2) : Vec 1 := fun _ => and (v ⟨0, by decide⟩) (v ⟨1, by decide⟩)

/-- `xor2` is `F₂`-linear (MC = 0). -/
theorem xor2_isF2Linear : IsF2Linear xor2 := by
  intro x y
  funext j
  change xor (xor (x ⟨0, _⟩) (y ⟨0, _⟩)) (xor (x ⟨1, _⟩) (y ⟨1, _⟩)) =
         xor (xor (x ⟨0, _⟩) (x ⟨1, _⟩)) (xor (y ⟨0, _⟩) (y ⟨1, _⟩))
  cases x ⟨0, _⟩ <;> cases y ⟨0, _⟩ <;> cases x ⟨1, _⟩ <;> cases y ⟨1, _⟩ <;> decide

/-- `xor2` is `F₂`-affine (MC = 0). -/
theorem xor2_isF2Affine : IsF2Affine xor2 := f2Affine_of_linear xor2_isF2Linear

/-- Nonlinear Scissor Theorem (2D): `Bool.and` breaks `F₂`-affine closure. -/
theorem and2_not_f2Affine : ¬ IsF2Affine and2 := by
  intro hAff
  have h := f2Affine_xor_triple hAff
    (fun i => if i.val = 0 then true else false)
    (fun i => if i.val = 1 then true else false)
    (vecZero 2)
  have h0 := congrFun h ⟨0, by decide⟩
  dsimp [and2, vecXor, vecZero] at h0
  cases h0

/-- General Nonlinear Scissor Theorem: in any dimension `n ≥ 2`, an AND-gate
    coupling any two distinct coordinates `i ≠ j` breaks `F₂`-affine closure. -/
theorem and_gate_breaks_f2Affine {n : Nat} (i j : Fin n) (hij : i ≠ j) :
    ¬ IsF2Affine (fun v : Vec n => fun _ : Fin 1 => and (v i) (v j)) := by
  intro hAff
  let eᵢ : Vec n := fun t => if t = i then true else false
  let eⱼ : Vec n := fun t => if t = j then true else false
  have h := f2Affine_xor_triple hAff eᵢ eⱼ (vecZero n)
  have h0 := congrFun h ⟨0, by decide⟩
  have hji : j ≠ i := Ne.symm hij
  dsimp [eᵢ, eⱼ, vecXor, vecZero] at h0
  simp only [↓reduceIte, hij, hji, Bool.xor_false, Bool.false_xor,
    Bool.and_self, Bool.and_false, Bool.false_and] at h0
  cases h0

/-- Finite Čech 1-cochain constraint sheaf over a graph with `numSites` vertices
    and `numEdges` directed XOR edges `src e → dst e` carrying twist `cocycle e`. -/
structure EdgeSheaf (numSites numEdges : Nat) where
  src     : Fin numEdges → Fin numSites
  dst     : Fin numEdges → Fin numSites
  cocycle : Fin numEdges → Bool

/-- Čech 0-cochain coboundary operator `(δ⁰ g) e = g(src e) ⊕ g(dst e)`. -/
def coboundary {n m : Nat} (src dst : Fin m → Fin n) (g : Vec n) : Fin m → Bool :=
  fun e => xor (g (src e)) (g (dst e))

/-- A 1-cochain `c` is a 1-coboundary (`[c] = 0 ∈ H¹`) iff `c = δ⁰ g` for some `g`. -/
def IsCoboundary {n m : Nat} (src dst : Fin m → Fin n) (c : Fin m → Bool) : Prop :=
  ∃ g : Vec n, coboundary src dst g = c

/-- A local patch assignment `(u, v)` on edge `e` satisfies the edge constraint. -/
def EdgeLocalPatch {n m : Nat} (S : EdgeSheaf n m) (e : Fin m) (u v : Bool) : Prop :=
  xor u v = S.cocycle e

/-- Local satisfiability of an `EdgeSheaf`: every single edge patch is satisfiable
    (an O(1) NP verifier checks each edge independently). -/
def EdgeLocallySat {n m : Nat} (S : EdgeSheaf n m) : Prop :=
  ∀ e : Fin m, ∃ u v : Bool, EdgeLocalPatch S e u v

/-- Global section of an `EdgeSheaf`: a single assignment `g` simultaneously
    gluing every local edge patch. -/
def EdgeGlobalSection {n m : Nat} (S : EdgeSheaf n m) (g : Vec n) : Prop :=
  ∀ e : Fin m, EdgeLocalPatch S e (g (S.src e)) (g (S.dst e))

/-- Global sections of an `EdgeSheaf` are precisely witnesses that its 1-cochain
    is a Čech 1-coboundary. -/
theorem edgeSheaf_globalSection_iff_coboundary {n m : Nat} (S : EdgeSheaf n m) :
    (∃ g : Vec n, EdgeGlobalSection S g) ↔ IsCoboundary S.src S.dst S.cocycle := by
  constructor
  · rintro ⟨g, hg⟩
    exact ⟨g, funext hg⟩
  · rintro ⟨g, hg⟩
    exact ⟨g, fun e => congrFun hg e⟩

/-- Every `EdgeSheaf` is automatically locally satisfiable (each edge check is O(1)). -/
theorem edgeSheaf_always_locally_sat {n m : Nat} (S : EdgeSheaf n m) :
    EdgeLocallySat S :=
  fun e => ⟨false, S.cocycle e, Bool.false_xor (S.cocycle e)⟩

/-- Validity predicate for a directed walk `w` in `(src, dst)` starting at `a`
    and ending at `b`. -/
def IsWalk {n m : Nat} (src dst : Fin m → Fin n) :
    Fin n → Fin n → List (Fin m) → Prop
  | a, b, [] => a = b
  | a, b, e :: es => src e = a ∧ IsWalk src dst (dst e) b es

/-- Holonomy (XOR sum of cocycle weights) accumulated along an edge list `w`. -/
def walkHolonomy {m : Nat} (c : Fin m → Bool) : List (Fin m) → Bool
  | [] => false
  | e :: es => xor (c e) (walkHolonomy c es)

/-- Telescoping theorem: a Čech coboundary accumulates `g a ⊕ g b` along any walk `a → b`. -/
theorem coboundary_walk_holonomy {n m : Nat} (src dst : Fin m → Fin n)
    (g : Vec n) :
    ∀ {a b : Fin n} (w : List (Fin m)),
      IsWalk src dst a b w → walkHolonomy (coboundary src dst g) w = xor (g a) (g b) := by
  intro a b w hw
  induction w generalizing a with
  | nil =>
    change a = b at hw
    subst hw
    exact (Bool.xor_self (g a)).symm
  | cons e es ih =>
    rcases hw with ⟨hsrc, hrest⟩
    change xor (xor (g (src e)) (g (dst e))) (walkHolonomy (coboundary src dst g) es) =
      xor (g a) (g b)
    rw [hsrc, ih hrest]
    exact bool_xor_coboundary_step (g a) (g (dst e)) (g b)

/-- A closed loop has zero coboundary holonomy (`H¹` vanishes on exact cochains). -/
theorem coboundary_zero_cycle_holonomy {n m : Nat} (src dst : Fin m → Fin n)
    (g : Vec n) {a : Fin n} (w : List (Fin m)) (hw : IsWalk src dst a a w) :
    walkHolonomy (coboundary src dst g) w = false := by
  rw [coboundary_walk_holonomy src dst g w hw]
  exact Bool.xor_self (g a)

/-- Holonomy obstruction (`[c] ≠ 0 ∈ H¹`): there exists a closed loop whose net
    cocycle holonomy is `true` (nonzero in `F₂`). -/
def HolonomyObstruction {n m : Nat} (S : EdgeSheaf n m) : Prop :=
  ∃ (a : Fin n) (w : List (Fin m)),
    IsWalk S.src S.dst a a w ∧ walkHolonomy S.cocycle w = true

/-- Nonzero holonomy (`H¹ ≠ 0`) provably blocks global gluing of local patches. -/
theorem holonomy_obstruction_blocks_global_section {n m : Nat} (S : EdgeSheaf n m)
    (hObs : HolonomyObstruction S) :
    ¬ ∃ g : Vec n, EdgeGlobalSection S g := by
  rintro ⟨g, hg⟩
  have hc : coboundary S.src S.dst g = S.cocycle := funext hg
  rcases hObs with ⟨a, w, hw, htrue⟩
  rw [← hc] at htrue
  have hfalse := coboundary_zero_cycle_holonomy S.src S.dst g w hw
  rw [hfalse] at htrue
  cases htrue

/-- Twisted 3-cycle (`H¹ ≠ 0`, frustrated Ising triangle):
    `x₀ ⊕ x₁ = 1`, `x₁ ⊕ x₂ = 1`, `x₂ ⊕ x₀ = 1`. -/
def frustratedTriangle : EdgeSheaf 3 3 where
  src := fun e => e
  dst := fun e => nextFin (by decide) e
  cocycle := fun _ => true

/-- Consistent 3-cycle (`H¹ = 0`): `x₀ ⊕ x₁ = 1`, `x₁ ⊕ x₂ = 1`, `x₂ ⊕ x₀ = 0`. -/
def consistentTriangle : EdgeSheaf 3 3 where
  src := fun e => e
  dst := fun e => nextFin (by decide) e
  cocycle := fun e => if e.val = 2 then false else true

theorem frustratedTriangle_locally_sat : EdgeLocallySat frustratedTriangle :=
  edgeSheaf_always_locally_sat frustratedTriangle

theorem frustratedTriangle_holonomy_nonzero : HolonomyObstruction frustratedTriangle :=
  ⟨⟨0, by decide⟩, [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩],
   by exact ⟨rfl, rfl, rfl, rfl⟩, rfl⟩

theorem frustratedTriangle_no_global_section :
    ¬ ∃ g : Vec 3, EdgeGlobalSection frustratedTriangle g :=
  holonomy_obstruction_blocks_global_section frustratedTriangle
    frustratedTriangle_holonomy_nonzero

theorem consistentTriangle_has_global_section :
    ∃ g : Vec 3, EdgeGlobalSection consistentTriangle g := by
  refine ⟨fun i => if i.val = 1 then true else false, ?_⟩
  exact fin3_cases rfl rfl rfl

/-- General finite constraint sheaf with `numSites` variables and `numPatches`
    local constraint patches (verified individually in O(1) by a verifier). -/
structure PatchSheaf (numSites numPatches : Nat) where
  check : Fin numPatches → Vec numSites → Bool

/-- Local patch compatibility: candidate assignment `g` satisfies patch `p`. -/
def LocalPatch {n m : Nat} (S : PatchSheaf n m) (p : Fin m) (g : Vec n) : Prop :=
  S.check p g = true

/-- Local satisfiability: every patch admits its own local witness. -/
def LocallySat {n m : Nat} (S : PatchSheaf n m) : Prop :=
  ∀ p : Fin m, ∃ g : Vec n, LocalPatch S p g

/-- Pairwise patch compatibility: every pair of patches shares a common witness. -/
def PairwiseSat {n m : Nat} (S : PatchSheaf n m) : Prop :=
  ∀ p q : Fin m, ∃ g : Vec n, LocalPatch S p g ∧ LocalPatch S q g

/-- Global section: one global assignment simultaneously passes every patch check. -/
def GlobalSection {n m : Nat} (S : PatchSheaf n m) (g : Vec n) : Prop :=
  ∀ p : Fin m, LocalPatch S p g

/-- Borromean nonlinear `Bool.and`-coupled 3-patch constraint:
    patch `p` requires `x_p = true` AND `x_{(p+1) mod 3} ≠ x_{(p+2) mod 3}`. -/
def borromeanPatch (p : Fin 3) (v : Vec 3) : Bool :=
  let i1 := nextFin (by decide) p
  let i2 := nextFin (by decide) i1
  and (v p) (xor (v i1) (v i2))

/-- Nonlinear `Bool.and`-coupled constraint sheaf on 3 sites and 3 patches. -/
def borromeanAndSheaf : PatchSheaf 3 3 where
  check := borromeanPatch

/-- Every single patch of `borromeanAndSheaf` strictly breaks `F₂`-affine closure. -/
theorem borromeanPatch_not_f2Affine :
    ∀ p : Fin 3, ¬ IsF2Affine (fun v : Vec 3 => fun _ : Fin 1 => borromeanPatch p v) :=
  fin3_cases
    (fun hAff => by
      have h := f2Affine_xor_triple hAff
        (fun t => if t.val = 0 then true else false)
        (fun t => if t.val = 1 then true else false)
        (vecZero 3)
      have h0 := congrFun h ⟨0, by decide⟩
      cases h0)
    (fun hAff => by
      have h := f2Affine_xor_triple hAff
        (fun t => if t.val = 1 then true else false)
        (fun t => if t.val = 2 then true else false)
        (vecZero 3)
      have h0 := congrFun h ⟨0, by decide⟩
      cases h0)
    (fun hAff => by
      have h := f2Affine_xor_triple hAff
        (fun t => if t.val = 2 then true else false)
        (fun t => if t.val = 0 then true else false)
        (vecZero 3)
      have h0 := congrFun h ⟨0, by decide⟩
      cases h0)

/-- Every individual patch of `borromeanAndSheaf` is locally satisfiable (O(1) witness). -/
theorem borromeanAndSheaf_locally_sat : LocallySat borromeanAndSheaf :=
  fin3_cases
    ⟨fun i => if i.val = 2 then false else true, rfl⟩
    ⟨fun i => if i.val = 0 then false else true, rfl⟩
    ⟨fun i => if i.val = 1 then false else true, rfl⟩

/-- Stronger than local satisfiability: every **pair** of patches in
    `borromeanAndSheaf` is simultaneously satisfiable (pairwise gluing succeeds). -/
theorem borromeanAndSheaf_pairwise_sat : PairwiseSat borromeanAndSheaf :=
  fin3_cases
    (fin3_cases
      ⟨fun i => if i.val = 2 then false else true, rfl, rfl⟩
      ⟨fun i => if i.val = 2 then false else true, rfl, rfl⟩
      ⟨fun i => if i.val = 1 then false else true, rfl, rfl⟩)
    (fin3_cases
      ⟨fun i => if i.val = 2 then false else true, rfl, rfl⟩
      ⟨fun i => if i.val = 0 then false else true, rfl, rfl⟩
      ⟨fun i => if i.val = 0 then false else true, rfl, rfl⟩)
    (fin3_cases
      ⟨fun i => if i.val = 1 then false else true, rfl, rfl⟩
      ⟨fun i => if i.val = 0 then false else true, rfl, rfl⟩
      ⟨fun i => if i.val = 1 then false else true, rfl, rfl⟩)

/-- No site is globally pinned locally: every site `i` takes both `true` and `false`
    across valid local witnesses. -/
theorem borromeanAndSheaf_every_site_free :
    ∀ i : Fin 3,
      (∃ p g, LocalPatch borromeanAndSheaf p g ∧ g i = true) ∧
      (∃ p g, LocalPatch borromeanAndSheaf p g ∧ g i = false) := by
  have hp0 : LocalPatch borromeanAndSheaf ⟨0, by decide⟩ (fun t => if t.val = 2 then false else true) := rfl
  have hp1 : LocalPatch borromeanAndSheaf ⟨1, by decide⟩ (fun t => if t.val = 0 then false else true) := rfl
  have hp2 : LocalPatch borromeanAndSheaf ⟨2, by decide⟩ (fun t => if t.val = 1 then false else true) := rfl
  exact fin3_cases
    ⟨⟨⟨0, by decide⟩, fun t => if t.val = 2 then false else true, hp0, rfl⟩,
     ⟨⟨1, by decide⟩, fun t => if t.val = 0 then false else true, hp1, rfl⟩⟩
    ⟨⟨⟨1, by decide⟩, fun t => if t.val = 0 then false else true, hp1, rfl⟩,
     ⟨⟨2, by decide⟩, fun t => if t.val = 1 then false else true, hp2, rfl⟩⟩
    ⟨⟨⟨2, by decide⟩, fun t => if t.val = 1 then false else true, hp2, rfl⟩,
     ⟨⟨0, by decide⟩, fun t => if t.val = 2 then false else true, hp0, rfl⟩⟩

/-- Despite local and pairwise satisfiability, `borromeanAndSheaf` admits NO global
    section (triple gluing fails: `p₀, p₁, p₂` force `x₀ = x₁ = x₂ = true`,
    contradicting `x₁ ≠ x₂`). -/
theorem borromeanAndSheaf_no_global_section :
    ¬ ∃ g : Vec 3, GlobalSection borromeanAndSheaf g := by
  rintro ⟨g, hg⟩
  have h0 := hg ⟨0, by decide⟩
  have h1 := hg ⟨1, by decide⟩
  have h2 := hg ⟨2, by decide⟩
  dsimp [LocalPatch, borromeanAndSheaf, borromeanPatch, nextFin] at h0 h1 h2
  cases hg0 : g ⟨0, by decide⟩ <;> cases hg1 : g ⟨1, by decide⟩ <;>
  cases hg2 : g ⟨2, by decide⟩ <;> simp_all

/-! ## Section 4: Unified Compression-to-NP Phase Separation Theorem -/

/-- **Compression-to-NP Phase Separation Theorem**:
    Unifies the three regimes in a single certified statement:
      (1) **MC = 0 Linear Superposition**: `F₂`-affine maps are closed under
          composition, `xor2` is `F₂`-affine, and every scalar XOR-cycle of
          length `n > 0` admits a global solution iff its net holonomy is `false`.
      (2) **Classical POD/ASM Skeleton**: for any `SkeletonDecomp Shell (Fin k)`,
          the shell contributes zero residual, the boundary projection `Prod.snd`
          is lossless, and no lossless boundary-recovering projection can compress
          below cardinality `k`.
      (3) **Nonlinear Scissor → Sheaf H¹ / NP Emergence**: `Bool.and` breaks
          `F₂`-affine closure; `frustratedTriangle` is locally satisfiable with
          nonzero holonomy (`H¹ ≠ 0`) and no global section (contrasted with
          `consistentTriangle`, which glues globally); and `borromeanAndSheaf`
          is locally and pairwise satisfiable with strictly non-affine `Bool.and`
          patches yet admits no global section. -/
theorem compression_to_np_phase_separation :
    -- Stage 1: MC = 0 Linear Superposition
    (IsF2Affine xor2 ∧
      (∀ (n : Nat) (hn : 0 < n) (c : Vec n),
        (∃ x : Vec n, SatisfiesXorCycle hn c x) ↔ cycleHolonomy c = false)) ∧
    -- Stage 2: Classical POD/ASM Skeleton exact lower bound
    (∀ (Shell : Type) (k : Nat) (D : SkeletonDecomp Shell (Fin k)),
      (∀ s₁ s₂ : Shell, ∀ b : Fin k, (D.microStep (s₁, b)).2 = (D.microStep (s₂, b)).2) ∧
      (∀ r : Nat, ∀ _ : Shell, ∀ π : Shell × Fin k → Fin r,
        (∃ dec : Fin r → Fin k, ∀ s : Shell, ∀ b : Fin k, dec (π (s, b)) = b) → k ≤ r)) ∧
    -- Stage 3: Nonlinear Scissor → Sheaf H¹ / NP Emergence
    (¬ IsF2Affine and2 ∧
      (EdgeLocallySat frustratedTriangle ∧
        HolonomyObstruction frustratedTriangle ∧
        ¬ ∃ g : Vec 3, EdgeGlobalSection frustratedTriangle g) ∧
      (∃ g : Vec 3, EdgeGlobalSection consistentTriangle g) ∧
      ((∀ p : Fin 3, ¬ IsF2Affine (fun v : Vec 3 => fun _ : Fin 1 => borromeanPatch p v)) ∧
        LocallySat borromeanAndSheaf ∧
        PairwiseSat borromeanAndSheaf ∧
        ¬ ∃ g : Vec 3, GlobalSection borromeanAndSheaf g)) :=
  ⟨⟨xor2_isF2Affine, fun _ hn c => xorCycle_solvable_iff_zero_holonomy hn c⟩,
   fun _ _ D => ⟨fun s₁ s₂ b => shell_is_compressible_zero_residual D s₁ s₂ b,
                 fun _ s₀ π hRec => boundary_projection_card_lower_bound s₀ π hRec⟩,
   ⟨and2_not_f2Affine,
    ⟨frustratedTriangle_locally_sat,
     frustratedTriangle_holonomy_nonzero,
     frustratedTriangle_no_global_section⟩,
    consistentTriangle_has_global_section,
    ⟨borromeanPatch_not_f2Affine,
     borromeanAndSheaf_locally_sat,
     borromeanAndSheaf_pairwise_sat,
     borromeanAndSheaf_no_global_section⟩⟩⟩

/-! ## Section 9: Dual SAT/UNSAT Refutation Certificate Phase Separation -/

/-- Partial `F₂` inner product over coordinates `0, 1, ..., k - 1`. -/
def dotF2Prefix {n : Nat} (a x : Vec n) : Nat → Bool
  | 0 => false
  | k + 1 =>
    if h : k < n then xor (dotF2Prefix a x k) (and (a ⟨k, h⟩) (x ⟨k, h⟩))
    else dotF2Prefix a x k

/-- `F₂` inner product `∑_{i=0}^{n-1} (a_i ∧ x_i) mod 2`. -/
def dotF2 {n : Nat} (a x : Vec n) : Bool := dotF2Prefix a x n

private theorem bool_xor_and_dist (a b c : Bool) :
    and (xor a b) c = xor (and a c) (and b c) := by
  cases a <;> cases b <;> cases c <;> rfl

private theorem bool_xor_rearrange4 (p1 p2 q1 q2 : Bool) :
    xor (xor p1 p2) (xor q1 q2) = xor (xor p1 q1) (xor p2 q2) := by
  cases p1 <;> cases p2 <;> cases q1 <;> cases q2 <;> rfl

private theorem bool_xor_edge_chain (a b d : Bool) :
    xor (xor a b) (xor d a) = xor d b := by
  cases a <;> cases b <;> cases d <;> rfl

private theorem dotF2Prefix_zero_left {n : Nat} (x : Vec n) :
    ∀ k : Nat, dotF2Prefix (vecZero n) x k = false := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold dotF2Prefix
    split
    · rw [ih]; rfl
    · exact ih

/-- Zero coefficient vector always evaluates to `false` under `dotF2`. -/
theorem dotF2_zero_left {n : Nat} (x : Vec n) : dotF2 (vecZero n) x = false :=
  dotF2Prefix_zero_left x n

private theorem dotF2Prefix_xor_left {n : Nat} (a b x : Vec n) :
    ∀ k : Nat, dotF2Prefix (vecXor a b) x k =
      xor (dotF2Prefix a x k) (dotF2Prefix b x k) := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold dotF2Prefix
    split
    · rw [ih]
      change xor (xor (dotF2Prefix a x k) (dotF2Prefix b x k))
                 (and (xor (a ⟨k, _⟩) (b ⟨k, _⟩)) (x ⟨k, _⟩)) =
             xor (xor (dotF2Prefix a x k) (and (a ⟨k, _⟩) (x ⟨k, _⟩)))
                 (xor (dotF2Prefix b x k) (and (b ⟨k, _⟩) (x ⟨k, _⟩)))
      rw [bool_xor_and_dist, bool_xor_rearrange4]
    · exact ih

/-- `dotF2` is `F₂`-linear in its coefficient vector. -/
theorem dotF2_xor_left {n : Nat} (a b x : Vec n) :
    dotF2 (vecXor a b) x = xor (dotF2 a x) (dotF2 b x) :=
  dotF2Prefix_xor_left a b x n

/-- Standard basis vector `e_u ∈ F₂ⁿ` (equal to `true` solely at coordinate `u`). -/
def unitVec {n : Nat} (u : Fin n) : Vec n :=
  fun i => if i = u then true else false

private theorem dotF2Prefix_unitVec_le {n : Nat} (u : Fin n) (x : Vec n) :
    ∀ k : Nat, k ≤ u.val → dotF2Prefix (unitVec u) x k = false := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hle
    have hk_le : k ≤ u.val := Nat.le_trans (Nat.le_succ k) hle
    have hne : k ≠ u.val := Nat.ne_of_lt (Nat.lt_of_succ_le hle)
    unfold dotF2Prefix
    split
    · rw [ih hk_le]
      have hfin_ne : (⟨k, ‹k < n›⟩ : Fin n) ≠ u := fun heq => hne (congrArg Fin.val heq)
      simp [unitVec, hfin_ne]
    · exact ih hk_le

private theorem dotF2Prefix_unitVec_gt {n : Nat} (u : Fin n) (x : Vec n) :
    ∀ k : Nat, u.val < k → k ≤ n → dotF2Prefix (unitVec u) x k = x u := by
  intro k
  induction k with
  | zero => intro hlt _; exact absurd hlt (Nat.not_lt_zero _)
  | succ k ih =>
    intro hlt hle
    have hk_lt_n : k < n := Nat.lt_of_succ_le hle
    unfold dotF2Prefix
    simp only [hk_lt_n, ↓reduceDIte]
    by_cases heq : k = u.val
    · have hfin : (⟨k, hk_lt_n⟩ : Fin n) = u := Fin.ext heq
      rw [dotF2Prefix_unitVec_le u x k (Nat.le_of_eq heq), hfin]
      simp [unitVec]
    · have hgt : u.val < k := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) (Ne.symm heq)
      have hfin_ne : (⟨k, hk_lt_n⟩ : Fin n) ≠ u := fun h => heq (congrArg Fin.val h)
      rw [ih hgt (Nat.le_of_lt hk_lt_n)]
      simp [unitVec, hfin_ne]

/-- Inner product with standard basis vector `e_u` extracts coordinate `x u`. -/
theorem dotF2_unitVec {n : Nat} (u : Fin n) (x : Vec n) :
    dotF2 (unitVec u) x = x u :=
  dotF2Prefix_unitVec_gt u x n u.isLt (Nat.le_refl n)

/-- A single `F₂`-linear constraint row `⟨coeffs, x⟩ = rhs`. -/
structure XorRow (n : Nat) where
  coeffs : Vec n
  rhs    : Bool

/-- Satisfaction of a single `F₂`-linear row under assignment `x`. -/
def SatisfiesXorRow {n : Nat} (r : XorRow n) (x : Vec n) : Prop :=
  dotF2 r.coeffs x = r.rhs

/-- Satisfaction of every row in a linear system `rows : List (XorRow n)`. -/
def SatisfiesXorSystem {n : Nat} (rows : List (XorRow n)) (x : Vec n) : Prop :=
  ∀ r, r ∈ rows → SatisfiesXorRow r x

/-- XOR linear combination of the rows selected by boolean mask `mask`. -/
def combineXorRows {n : Nat} : List (XorRow n) → List Bool → XorRow n
  | [], _ => ⟨vecZero n, false⟩
  | _, [] => ⟨vecZero n, false⟩
  | r :: rs, b :: bs =>
    let acc := combineXorRows rs bs
    if b then ⟨vecXor r.coeffs acc.coeffs, xor r.rhs acc.rhs⟩ else acc

/-- Any assignment satisfying a system also satisfies every masked XOR combination. -/
theorem combineXorRows_sound {n : Nat} :
    ∀ (rows : List (XorRow n)) (mask : List Bool) (x : Vec n),
      SatisfiesXorSystem rows x →
      SatisfiesXorRow (combineXorRows rows mask) x
  | [], _, x, _ => dotF2_zero_left x
  | _ :: _, [], x, _ => dotF2_zero_left x
  | r :: rs, b :: bs, x, hsat => by
    have htail : SatisfiesXorSystem rs x :=
      fun r' hr' => hsat r' (List.mem_cons_of_mem r hr')
    have ih := combineXorRows_sound rs bs x htail
    unfold SatisfiesXorRow at ih ⊢
    cases b
    · simpa [combineXorRows] using ih
    · have hr : dotF2 r.coeffs x = r.rhs := hsat r List.mem_cons_self
      change dotF2 (vecXor r.coeffs (combineXorRows rs bs).coeffs) x =
             xor r.rhs (combineXorRows rs bs).rhs
      rw [dotF2_xor_left, hr, ih]

/-- Explicit `F₂` refutation certificate for a linear constraint system `rows`:
    a boolean selector mask of matching length whose XOR combination cancels
    every variable coefficient to `false`/`0` (`vecZero n`) while summing RHS
    parities to `true`/`1`, deriving `0 = 1`. -/
structure XorRefutationCert {n : Nat} (rows : List (XorRow n)) where
  mask        : List Bool
  len_eq      : mask.length = rows.length
  coeffs_zero : (combineXorRows rows mask).coeffs = vecZero n
  rhs_one     : (combineXorRows rows mask).rhs = true

/-- Soundness of `F₂` refutation certificates: the existence of a valid
    `XorRefutationCert` proves no assignment satisfies all constraints simultaneously. -/
theorem xorRefutation_implies_unsat {n : Nat} {rows : List (XorRow n)}
    (cert : XorRefutationCert rows) :
    ¬ ∃ x : Vec n, SatisfiesXorSystem rows x := by
  rintro ⟨x, hsat⟩
  have hcomb := combineXorRows_sound rows cert.mask x hsat
  unfold SatisfiesXorRow at hcomb
  rw [cert.coeffs_zero, cert.rhs_one, dotF2_zero_left] at hcomb
  cases hcomb

/-- Computable check that `v i = false` for all `i.val < k`. -/
def vecIsZeroPrefix {n : Nat} (v : Vec n) : Nat → Bool
  | 0 => true
  | k + 1 =>
    if h : k < n then and (not (v ⟨k, h⟩)) (vecIsZeroPrefix v k)
    else vecIsZeroPrefix v k

/-- Computable zero-vector test on `Vec n`. -/
def vecIsZeroBool {n : Nat} (v : Vec n) : Bool := vecIsZeroPrefix v n

theorem vecIsZeroPrefix_eq_true_iff {n : Nat} (v : Vec n) :
    ∀ k : Nat, vecIsZeroPrefix v k = true ↔ ∀ i : Fin n, i.val < k → v i = false := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro _ i hi; exact absurd hi (Nat.not_lt_zero _)
    · intro _; rfl
  | succ k ih =>
    unfold vecIsZeroPrefix
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte]
      constructor
      · intro hand i hi
        cases hnot : v ⟨k, hk⟩ <;> simp only [hnot, Bool.not_true, Bool.not_false,
          Bool.false_and, Bool.true_and] at hand
        · by_cases heq : i.val = k
          · have hfin : i = ⟨k, hk⟩ := Fin.ext heq
            rw [hfin, hnot]
          · exact ih.mp hand i (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) heq)
        · cases hand
      · intro hall
        have hk_false : v ⟨k, hk⟩ = false := hall ⟨k, hk⟩ (Nat.lt_succ_self k)
        have hrest : vecIsZeroPrefix v k = true :=
          ih.mpr (fun i hi => hall i (Nat.lt_succ_of_lt hi))
        simp [hk_false, hrest]
    · simp only [hk, ↓reduceDIte]
      constructor
      · intro hp i hi
        exact ih.mp hp i (Nat.lt_of_lt_of_le i.isLt (Nat.le_of_not_lt hk))
      · intro hall
        exact ih.mpr (fun i hi => hall i (Nat.lt_succ_of_lt hi))

/-- `vecIsZeroBool v = true` iff `v = vecZero n`. -/
theorem vecIsZeroBool_eq_true_iff {n : Nat} (v : Vec n) :
    vecIsZeroBool v = true ↔ v = vecZero n := by
  unfold vecIsZeroBool
  rw [vecIsZeroPrefix_eq_true_iff]
  constructor
  · intro hall; funext i; exact hall i i.isLt
  · intro h i _; rw [h]; rfl

/-- Polynomial-time (`O(m·n)`) executable checker for candidate `F₂` refutation masks. -/
def checkXorRefutation {n : Nat} (rows : List (XorRow n)) (mask : List Bool) : Bool :=
  and (and (decide (mask.length = rows.length))
           (vecIsZeroBool (combineXorRows rows mask).coeffs))
      (combineXorRows rows mask).rhs

/-- Any mask accepted by `checkXorRefutation` yields a verified `XorRefutationCert`. -/
def checkXorRefutation_sound {n : Nat} (rows : List (XorRow n)) (mask : List Bool)
    (hok : checkXorRefutation rows mask = true) :
    XorRefutationCert rows := by
  unfold checkXorRefutation at hok
  have h1 := Bool.and_eq_true _ _ |>.mp hok
  have h2 := Bool.and_eq_true _ _ |>.mp h1.1
  exact ⟨mask,
         of_decide_eq_true h2.1,
         (vecIsZeroBool_eq_true_iff _).mp h2.2,
         h1.2⟩

/-- Linear `F₂` row encoding the edge constraint `x_u ⊕ x_v = c`.
    Self-loops (`u = v`) automatically cancel to `vecZero n`. -/
def xorEdgeRow {n : Nat} (u v : Fin n) (c : Bool) : XorRow n where
  coeffs := vecXor (unitVec u) (unitVec v)
  rhs    := c

/-- Satisfaction of `xorEdgeRow u v c` is equivalent to `xor (x u) (x v) = c`. -/
theorem satisfiesXorRow_xorEdgeRow {n : Nat} (u v : Fin n) (c : Bool) (x : Vec n) :
    SatisfiesXorRow (xorEdgeRow u v c) x ↔ xor (x u) (x v) = c := by
  unfold SatisfiesXorRow xorEdgeRow
  dsimp only
  rw [dotF2_xor_left, dotF2_unitVec, dotF2_unitVec]

/-- `EdgeSheaf` encoding a scalar XOR cycle `x_i ⊕ x_{(i+1) mod n} = c_i`. -/
def xorCycleSheaf {n : Nat} (hn : 0 < n) (c : Vec n) : EdgeSheaf n n where
  src     := fun i => i
  dst     := fun i => nextFin hn i
  cocycle := c

/-- First `k` linear `F₂` rows extracted from an `EdgeSheaf`. -/
def edgeSheafRowsAux {n m : Nat} (S : EdgeSheaf n m) : Nat → List (XorRow n)
  | 0 => []
  | k + 1 =>
    if h : k < m then
      xorEdgeRow (S.src ⟨k, h⟩) (S.dst ⟨k, h⟩) (S.cocycle ⟨k, h⟩) :: edgeSheafRowsAux S k
    else edgeSheafRowsAux S k

/-- Complete list of `F₂`-linear constraint rows for an `EdgeSheaf`. -/
def edgeSheafRows {n m : Nat} (S : EdgeSheaf n m) : List (XorRow n) :=
  edgeSheafRowsAux S m

/-- List of `F₂`-linear constraint rows for a scalar XOR cycle. -/
def xorCycleRows {n : Nat} (hn : 0 < n) (c : Vec n) : List (XorRow n) :=
  edgeSheafRows (xorCycleSheaf hn c)

private theorem edgeSheafRowsAux_length {n m : Nat} (S : EdgeSheaf n m) :
    ∀ k : Nat, k ≤ m → (edgeSheafRowsAux S k).length = k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hle
    have hk : k < m := Nat.lt_of_succ_le hle
    unfold edgeSheafRowsAux
    simp only [hk, ↓reduceDIte, List.length_cons]
    rw [ih (Nat.le_of_lt hk)]

theorem edgeSheafRows_length {n m : Nat} (S : EdgeSheaf n m) :
    (edgeSheafRows S).length = m :=
  edgeSheafRowsAux_length S m (Nat.le_refl m)

private theorem mem_edgeSheafRowsAux_iff {n m : Nat} (S : EdgeSheaf n m) (r : XorRow n) :
    ∀ k : Nat, r ∈ edgeSheafRowsAux S k ↔
      ∃ (e : Fin m), e.val < k ∧
        r = xorEdgeRow (S.src e) (S.dst e) (S.cocycle e) := by
  intro k
  induction k with
  | zero =>
    constructor
    · intro h; cases h
    · rintro ⟨_, hlt, _⟩; exact absurd hlt (Nat.not_lt_zero _)
  | succ k ih =>
    unfold edgeSheafRowsAux
    by_cases hk : k < m
    · simp only [hk, ↓reduceDIte, List.mem_cons]
      constructor
      · rintro (heq | hmem)
        · exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, heq⟩
        · rcases ih.mp hmem with ⟨e, hlt, heq⟩
          exact ⟨e, Nat.lt_succ_of_lt hlt, heq⟩
      · rintro ⟨e, hlt, heq⟩
        by_cases he : e.val = k
        · left
          have hfin : e = ⟨k, hk⟩ := Fin.ext he
          rw [hfin] at heq
          exact heq
        · right
          exact ih.mpr ⟨e, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) he, heq⟩
    · simp only [hk, ↓reduceDIte]
      constructor
      · intro hmem
        rcases ih.mp hmem with ⟨e, hlt, heq⟩
        exact ⟨e, Nat.lt_succ_of_lt hlt, heq⟩
      · rintro ⟨e, _, heq⟩
        exact ih.mpr ⟨e, Nat.lt_of_lt_of_le e.isLt (Nat.le_of_not_lt hk), heq⟩

/-- Global sections of an `EdgeSheaf` correspond exactly to solutions of `edgeSheafRows`. -/
theorem satisfiesXorSystem_edgeSheafRows_iff {n m : Nat} (S : EdgeSheaf n m) (x : Vec n) :
    SatisfiesXorSystem (edgeSheafRows S) x ↔ EdgeGlobalSection S x := by
  constructor
  · intro hsat e
    have hmem : xorEdgeRow (S.src e) (S.dst e) (S.cocycle e) ∈ edgeSheafRows S :=
      (mem_edgeSheafRowsAux_iff S _ m).mpr ⟨e, e.isLt, rfl⟩
    exact (satisfiesXorRow_xorEdgeRow _ _ _ x).mp (hsat _ hmem)
  · intro hglob r hr
    rcases (mem_edgeSheafRowsAux_iff S r m).mp hr with ⟨e, _, heq⟩
    rw [heq]
    exact (satisfiesXorRow_xorEdgeRow _ _ _ x).mpr (hglob e)

/-- Solutions of `xorCycleRows hn c` coincide identically with `SatisfiesXorCycle hn c`. -/
theorem satisfiesXorSystem_xorCycleRows_iff {n : Nat} (hn : 0 < n) (c x : Vec n) :
    SatisfiesXorSystem (xorCycleRows hn c) x ↔ SatisfiesXorCycle hn c x :=
  satisfiesXorSystem_edgeSheafRows_iff (xorCycleSheaf hn c) x

/-- Explicit polynomial-size `F₂` refutation witness `[true, true, true]` proving
    `frustratedTriangle` (`x₀ ⊕ x₁ = 1`, `x₁ ⊕ x₂ = 1`, `x₂ ⊕ x₀ = 1`) is UNSAT. -/
def frustratedTriangle_has_xorRefutation :
    XorRefutationCert (edgeSheafRows frustratedTriangle) where
  mask        := [true, true, true]
  len_eq      := rfl
  coeffs_zero := by
    funext ⟨v, hv⟩
    match v with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | n + 3 => omega
  rhs_one     := rfl

/-- Direct soundness corollary: `frustratedTriangle` admits no global section,
    certified solely by its `F₂` refutation mask `[true, true, true]`. -/
theorem frustratedTriangle_unsat_via_cert :
    ¬ ∃ g : Vec 3, EdgeGlobalSection frustratedTriangle g := by
  intro ⟨g, hg⟩
  exact xorRefutation_implies_unsat frustratedTriangle_has_xorRefutation
    ⟨g, (satisfiesXorSystem_edgeSheafRows_iff frustratedTriangle g).mpr hg⟩

/-- Summing the first `k` rows of an XOR cycle with mask `List.replicate k true`
    telescopes coefficients to `e₀ ⊕ e_{k mod n}` and RHS to `prefixXor c k`. -/
private theorem combineXorRows_xorCycleAux_allTrue {n : Nat} (hn : 0 < n) (c : Vec n) :
    ∀ k : Nat, k ≤ n →
      (combineXorRows (edgeSheafRowsAux (xorCycleSheaf hn c) k) (List.replicate k true)).coeffs =
        vecXor (unitVec ⟨0, hn⟩) (unitVec ⟨k % n, Nat.mod_lt k hn⟩) ∧
      (combineXorRows (edgeSheafRowsAux (xorCycleSheaf hn c) k) (List.replicate k true)).rhs =
        prefixXor c k := by
  intro k
  induction k with
  | zero =>
    intro _
    constructor
    · change vecZero n = vecXor (unitVec ⟨0, hn⟩) (unitVec ⟨0 % n, Nat.mod_lt 0 hn⟩)
      have h0 : (⟨0 % n, Nat.mod_lt 0 hn⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (Nat.zero_mod n)
      rw [h0, vecXor_self]
    · rfl
  | succ k ih =>
    intro hle
    have hk : k < n := Nat.lt_of_succ_le hle
    rcases ih (Nat.le_of_lt hk) with ⟨ihc, ihr⟩
    have hmod_k : (⟨k % n, Nat.mod_lt k hn⟩ : Fin n) = ⟨k, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
    rw [hmod_k] at ihc
    unfold edgeSheafRowsAux
    simp only [hk, ↓reduceDIte, List.replicate_succ]
    change vecXor (vecXor (unitVec ⟨k, hk⟩) (unitVec (nextFin hn ⟨k, hk⟩)))
                  (combineXorRows (edgeSheafRowsAux (xorCycleSheaf hn c) k)
                                  (List.replicate k true)).coeffs =
             vecXor (unitVec ⟨0, hn⟩) (unitVec ⟨(k + 1) % n, Nat.mod_lt (k + 1) hn⟩) ∧
           xor (c ⟨k, hk⟩)
               (combineXorRows (edgeSheafRowsAux (xorCycleSheaf hn c) k)
                               (List.replicate k true)).rhs =
             prefixXor c (k + 1)
    constructor
    · rw [ihc]
      funext i
      exact bool_xor_edge_chain (unitVec ⟨k, hk⟩ i) (unitVec (nextFin hn ⟨k, hk⟩) i)
        (unitVec ⟨0, hn⟩ i)
    · rw [ihr, prefixXor_succ_lt c hk, Bool.xor_comm]

/-- Every inconsistent XOR cycle (`cycleHolonomy c = true`) admits an explicit
    all-ones polynomial-size `F₂` refutation certificate. -/
def xorCycle_holonomy_true_has_xorRefutation {n : Nat} (hn : 0 < n) (c : Vec n)
    (hhol : cycleHolonomy c = true) :
    XorRefutationCert (xorCycleRows hn c) := by
  have hcomb := combineXorRows_xorCycleAux_allTrue hn c n (Nat.le_refl n)
  have hwrap : (⟨n % n, Nat.mod_lt n hn⟩ : Fin n) = ⟨0, hn⟩ := Fin.ext (Nat.mod_self n)
  refine ⟨List.replicate n true, ?_, ?_, ?_⟩
  · unfold xorCycleRows
    rw [List.length_replicate, edgeSheafRows_length]
  · change (combineXorRows (edgeSheafRowsAux (xorCycleSheaf hn c) n)
                           (List.replicate n true)).coeffs = vecZero n
    rw [hcomb.1, hwrap, vecXor_self]
  · change (combineXorRows (edgeSheafRowsAux (xorCycleSheaf hn c) n)
                           (List.replicate n true)).rhs = true
    rw [hcomb.2]
    exact hhol

/-- Exact SAT-or-UNSAT duality for linear XOR cycles (`MC = 0`):
    every scalar XOR cycle either has a global satisfying assignment `x : Vec n`
    or admits an explicit `O(n)`-bit `F₂` refutation certificate (`0 = 1`). -/
theorem xorCycle_sat_or_xorRefutation {n : Nat} (hn : 0 < n) (c : Vec n) :
    (∃ x : Vec n, SatisfiesXorCycle hn c x) ∨
      Nonempty (XorRefutationCert (xorCycleRows hn c)) := by
  cases hhol : cycleHolonomy c
  · left
    exact (xorCycle_solvable_iff_zero_holonomy hn c).mpr hhol
  · right
    exact ⟨xorCycle_holonomy_true_has_xorRefutation hn c hhol⟩

/-- Soundness and completeness of `F₂` refutation certificates on linear XOR cycles. -/
theorem xorCycle_exact_duality {n : Nat} (hn : 0 < n) (c : Vec n) :
    Nonempty (XorRefutationCert (xorCycleRows hn c)) ↔
      ¬ ∃ x : Vec n, SatisfiesXorCycle hn c x := by
  constructor
  · rintro ⟨cert⟩ ⟨x, hsat⟩
    exact xorRefutation_implies_unsat cert
      ⟨x, (satisfiesXorSystem_xorCycleRows_iff hn c x).mpr hsat⟩
  · intro hunsat
    rcases xorCycle_sat_or_xorRefutation hn c with hsat | hcert
    · exact absurd hsat hunsat
    · exact hcert

/-- **Dual SAT/UNSAT Refutation Certificate Phase Separation**:
    Connects the two fundamental obstruction regimes:
      (1) **Linear `MC = 0` (Exact Certifiable Dual Regime):** `F₂`-affine
          systems (`xor2`) and scalar XOR cycles admit complete SAT/UNSAT duality:
          every cycle is either globally solvable (`H¹ = 0`, exemplified by
          `consistentTriangle`) or admits an explicit, `O(m·n)`-checkable `F₂`
          refutation certificate deriving `0 = 1` (sound for all linear systems via
          `xorRefutation_implies_unsat`, exemplified by `frustratedTriangle` with
          explicit mask `[true, true, true]`).
      (2) **Nonlinear `MC ≥ 1` (Sheaf / Borromean Obstruction Regime):**
          `Bool.and` breaks `F₂`-affine closure (`and2` and every patch of
          `borromeanAndSheaf`); `borromeanAndSheaf` is locally satisfiable,
          pairwise satisfiable, and leaves every single site free, yet admits
          no global section — placing it strictly outside linear `F₂` cycle
          cancellation. -/
theorem dual_sat_unsat_phase_separation :
    -- (1) Linear MC = 0 exact SAT / F₂-refutation duality
    (IsF2Affine xor2 ∧
      (∀ (n : Nat) (hn : 0 < n) (c : Vec n),
        ((∃ x : Vec n, SatisfiesXorCycle hn c x) ∨
          Nonempty (XorRefutationCert (xorCycleRows hn c))) ∧
        (Nonempty (XorRefutationCert (xorCycleRows hn c)) ↔
          ¬ ∃ x : Vec n, SatisfiesXorCycle hn c x)) ∧
      (∀ (n : Nat) (rows : List (XorRow n)),
        XorRefutationCert rows → ¬ ∃ x : Vec n, SatisfiesXorSystem rows x) ∧
      (∃ g : Vec 3, EdgeGlobalSection consistentTriangle g) ∧
      Nonempty (XorRefutationCert (edgeSheafRows frustratedTriangle)) ∧
      checkXorRefutation (edgeSheafRows frustratedTriangle) [true, true, true] = true) ∧
    -- (2) Nonlinear MC ≥ 1 / borromeanAndSheaf obstruction regime
    (¬ IsF2Affine and2 ∧
      (∀ p : Fin 3, ¬ IsF2Affine (fun v : Vec 3 => fun _ : Fin 1 => borromeanPatch p v)) ∧
      LocallySat borromeanAndSheaf ∧
      PairwiseSat borromeanAndSheaf ∧
      (∀ i : Fin 3,
        (∃ p g, LocalPatch borromeanAndSheaf p g ∧ g i = true) ∧
        (∃ p g, LocalPatch borromeanAndSheaf p g ∧ g i = false)) ∧
      ¬ ∃ g : Vec 3, GlobalSection borromeanAndSheaf g) :=
  ⟨⟨xor2_isF2Affine,
    fun _ hn c => ⟨xorCycle_sat_or_xorRefutation hn c, xorCycle_exact_duality hn c⟩,
    fun _ _ cert => xorRefutation_implies_unsat cert,
    consistentTriangle_has_global_section,
    ⟨frustratedTriangle_has_xorRefutation⟩,
    rfl⟩,
   ⟨and2_not_f2Affine,
    borromeanPatch_not_f2Affine,
    borromeanAndSheaf_locally_sat,
    borromeanAndSheaf_pairwise_sat,
    borromeanAndSheaf_every_site_free,
    borromeanAndSheaf_no_global_section⟩⟩

/-! ## Section 10: Degree-2 Polynomial Refutation Certificates (`MC ≥ 1` Separation)

    Section 9 established that linear `MC = 0` XOR-cycle systems admit exact
    degree-1 `F₂` refutation certificates (`XorRefutationCert`), while
    `borromeanAndSheaf` (`MC ≥ 1`) breaks `F₂`-affine closure.

    Here we formalize exact **degree-2 `F₂` polynomial refutation certificates**
    (`Poly2_3` over `Vec 3`, representing polynomials in `F₂[x₀, x₁, x₂] / ⟨xᵢ² - xᵢ⟩`
    of total degree ≤ 2) and prove:
      1. `poly2Refutation_implies_unsat` & `checkPoly2Refutation_sound`: any valid
         `Poly2RefutationCert` deriving `1` proves global UNSAT.
      2. `borromean_degree2_refutation`: the three quadratic `borromeanPoly`
         constraints sum directly under `mask := [true, true, true]` to `1`,
         certifying `¬ ∃ g : Vec 3, GlobalSection borromeanAndSheaf g`!
      3. `degree1_cannot_represent_borromean`: no degree-≤-1 polynomial agrees
         with any `borromeanPoly p` on all `Vec 3`, cleanly separating linear
         (degree-1) from quadratic (degree-2) refutation regimes. -/

/-- Exact multilinear polynomial over `F₂` in 3 Boolean variables of degree ≤ 2:
    `c ⊕ l0·x0 ⊕ l1·x1 ⊕ l2·x2 ⊕ q01·x0·x1 ⊕ q02·x0·x2 ⊕ q12·x1·x2`. -/
structure Poly2_3 where
  c   : Bool
  l0  : Bool
  l1  : Bool
  l2  : Bool
  q01 : Bool
  q02 : Bool
  q12 : Bool
  deriving DecidableEq, Repr

/-- Zero polynomial `0`. -/
def zeroPoly2_3 : Poly2_3 :=
  ⟨false, false, false, false, false, false, false⟩

/-- Constant polynomial `1`. -/
def onePoly2_3 : Poly2_3 :=
  ⟨true, false, false, false, false, false, false⟩

/-- Coefficientwise XOR (`+` in `F₂[x₀, x₁, x₂]`). -/
def xorPoly2_3 (p q : Poly2_3) : Poly2_3 :=
  ⟨xor p.c q.c, xor p.l0 q.l0, xor p.l1 q.l1, xor p.l2 q.l2,
   xor p.q01 q.q01, xor p.q02 q.q02, xor p.q12 q.q12⟩

/-- Evaluate a `Poly2_3` at a Boolean assignment `v : Vec 3`. -/
def evalPoly2_3 (p : Poly2_3) (v : Vec 3) : Bool :=
  let x0 := v ⟨0, by decide⟩
  let x1 := v ⟨1, by decide⟩
  let x2 := v ⟨2, by decide⟩
  xor
    (xor (xor p.c (and p.l0 x0)) (xor (and p.l1 x1) (and p.l2 x2)))
    (xor (xor (and p.q01 (and x0 x1)) (and p.q02 (and x0 x2)))
         (and p.q12 (and x1 x2)))

/-- Computable test checking whether a `Poly2_3` equals the constant `1`. -/
def isOnePoly2_3 (p : Poly2_3) : Bool :=
  p.c && (!p.l0) && (!p.l1) && (!p.l2) && (!p.q01) && (!p.q02) && (!p.q12)

/-- Predicate stating that a `Poly2_3` has degree ≤ 1 (no quadratic terms). -/
def isDegreeLe1 (p : Poly2_3) : Prop :=
  p.q01 = false ∧ p.q02 = false ∧ p.q12 = false

theorem evalPoly2_3_zero (v : Vec 3) : evalPoly2_3 zeroPoly2_3 v = false := by
  unfold evalPoly2_3 zeroPoly2_3
  simp

theorem evalPoly2_3_one (v : Vec 3) : evalPoly2_3 onePoly2_3 v = true := by
  unfold evalPoly2_3 onePoly2_3
  simp

private theorem xor_and_distrib (a b x : Bool) :
    and (xor a b) x = xor (and a x) (and b x) := by
  cases a <;> cases b <;> cases x <;> rfl

private theorem xor7_shuffle (a0 a1 a2 a3 a4 a5 a6 b0 b1 b2 b3 b4 b5 b6 : Bool) :
    xor (xor (xor (xor a0 b0) (xor a1 b1)) (xor (xor a2 b2) (xor a3 b3)))
        (xor (xor (xor a4 b4) (xor a5 b5)) (xor a6 b6)) =
    xor (xor (xor (xor a0 a1) (xor a2 a3)) (xor (xor a4 a5) a6))
        (xor (xor (xor b0 b1) (xor b2 b3)) (xor (xor b4 b5) b6)) := by
  have hcomm : ∀ x y : Bool, xor x y = xor y x := by decide
  have hassoc : ∀ x y z : Bool, xor (xor x y) z = xor x (xor y z) := by decide
  -- Use pairwise cancellation via xor_swap lemmas
  have hswap4 : ∀ x y z w : Bool, xor (xor x y) (xor z w) = xor (xor x z) (xor y w) := by decide
  rw [hswap4 a0 b0 a1 b1, hswap4 a2 b2 a3 b3, hswap4 a4 b4 a5 b5]
  rw [hswap4 (xor a0 a1) (xor b0 b1) (xor a2 a3) (xor b2 b3)]
  rw [hswap4 (xor a4 a5) (xor b4 b5) a6 b6]
  rw [hswap4 (xor (xor a0 a1) (xor a2 a3)) (xor (xor b0 b1) (xor b2 b3))
             (xor (xor a4 a5) a6) (xor (xor b4 b5) b6)]

theorem evalPoly2_3_xor (p q : Poly2_3) (v : Vec 3) :
    evalPoly2_3 (xorPoly2_3 p q) v = xor (evalPoly2_3 p v) (evalPoly2_3 q v) := by
  unfold evalPoly2_3 xorPoly2_3
  dsimp only
  simp only [xor_and_distrib]
  exact xor7_shuffle _ _ _ _ _ _ _ _ _ _ _ _ _ _

theorem isOnePoly2_3_eq_true_iff (p : Poly2_3) :
    isOnePoly2_3 p = true ↔ p = onePoly2_3 := by
  rcases p with ⟨c, l0, l1, l2, q01, q02, q12⟩
  unfold isOnePoly2_3 onePoly2_3
  simp only [Bool.and_eq_true, Bool.not_eq_true', Poly2_3.mk.injEq, and_assoc]

/-- Masked XOR linear combination of degree-≤-2 polynomials over `F₂`. -/
def combinePoly2_3 : List Poly2_3 → List Bool → Poly2_3
  | p :: ps, true  :: ms => xorPoly2_3 p (combinePoly2_3 ps ms)
  | _ :: ps, false :: ms => combinePoly2_3 ps ms
  | _, _                 => zeroPoly2_3

/-- Soundness of masked combination: if every polynomial in `polys` vanishes at
    `v`, then every masked XOR combination also vanishes at `v`. -/
theorem combinePoly2_3_sound :
    ∀ (polys : List Poly2_3) (mask : List Bool) (v : Vec 3),
      (∀ p ∈ polys, evalPoly2_3 p v = false) →
      evalPoly2_3 (combinePoly2_3 polys mask) v = false
  | [], _, v, _ => by
      simp [combinePoly2_3, evalPoly2_3_zero]
  | _ :: _, [], v, _ => by
      simp [combinePoly2_3, evalPoly2_3_zero]
  | p :: ps, true :: ms, v, h => by
      simp only [combinePoly2_3, evalPoly2_3_xor]
      have hp : evalPoly2_3 p v = false := h p (by simp)
      have hps : evalPoly2_3 (combinePoly2_3 ps ms) v = false :=
        combinePoly2_3_sound ps ms v (fun q hq => h q (by simp [hq]))
      rw [hp, hps]; rfl
  | _ :: ps, false :: ms, v, h =>
      combinePoly2_3_sound ps ms v (fun q hq => h q (by simp [hq]))

/-- Explicit degree-2 `F₂` refutation certificate proving `1 ∈ span_F₂(polys)`. -/
structure Poly2RefutationCert (polys : List Poly2_3) where
  mask   : List Bool
  len_eq : mask.length = polys.length
  is_one : combinePoly2_3 polys mask = onePoly2_3

/-- Computable verifier for a candidate degree-2 refutation certificate mask. -/
def checkPoly2Refutation (polys : List Poly2_3) (mask : List Bool) : Bool :=
  (mask.length == polys.length) && isOnePoly2_3 (combinePoly2_3 polys mask)

theorem checkPoly2Refutation_sound {polys : List Poly2_3} {mask : List Bool}
    (h : checkPoly2Refutation polys mask = true) :
    Nonempty (Poly2RefutationCert polys) := by
  unfold checkPoly2Refutation at h
  have hAnd := Bool.and_eq_true _ _ |>.mp h
  have hLen : mask.length = polys.length := Nat.eq_of_beq_eq_true hAnd.1
  have hOne : combinePoly2_3 polys mask = onePoly2_3 :=
    (isOnePoly2_3_eq_true_iff _).mp hAnd.2
  exact ⟨⟨mask, hLen, hOne⟩⟩

/-- **Soundness of degree-2 refutation certificates**: deriving `1` from a system
    of quadratic `F₂` polynomials certifies global unsatisfiability. -/
theorem poly2Refutation_implies_unsat {polys : List Poly2_3}
    (cert : Poly2RefutationCert polys) :
    ¬ ∃ v : Vec 3, ∀ p ∈ polys, evalPoly2_3 p v = false := by
  intro ⟨v, hv⟩
  have h0 : evalPoly2_3 (combinePoly2_3 polys cert.mask) v = false :=
    combinePoly2_3_sound polys cert.mask v hv
  rw [cert.is_one, evalPoly2_3_one] at h0
  cases h0

/-- Exact degree-2 polynomial encoding of `borromeanPatch p`:
    `1 ⊕ x_p·x_{p+1} ⊕ x_p·x_{p+2} = 0  ↔  x_p ∧ (x_{p+1} ⊕ x_{p+2}) = true`. -/
def borromeanPoly (p : Fin 3) : Poly2_3 :=
  match p.val with
  | 0 => ⟨true, false, false, false, true, true, false⟩
  | 1 => ⟨true, false, false, false, true, false, true⟩
  | _ => ⟨true, false, false, false, false, true, true⟩

/-- List of all three `borromeanAndSheaf` quadratic constraint polynomials. -/
def borromeanPolys : List Poly2_3 :=
  [borromeanPoly ⟨0, by decide⟩, borromeanPoly ⟨1, by decide⟩, borromeanPoly ⟨2, by decide⟩]

theorem evalPoly2_3_borromeanPoly_iff (p : Fin 3) (v : Vec 3) :
    evalPoly2_3 (borromeanPoly p) v = false ↔ borromeanPatch p v = true := by
  have hx0 : ∀ b : Bool, v ⟨0, by decide⟩ = b → True := fun _ _ => trivial
  clear hx0
  revert p
  refine fin3_cases ?_ ?_ ?_
  · unfold evalPoly2_3 borromeanPoly borromeanPatch nextFin
    simp only
    cases (v ⟨0, by decide⟩) <;> cases (v ⟨1, by decide⟩) <;> cases (v ⟨2, by decide⟩) <;> decide
  · unfold evalPoly2_3 borromeanPoly borromeanPatch nextFin
    simp only
    cases (v ⟨0, by decide⟩) <;> cases (v ⟨1, by decide⟩) <;> cases (v ⟨2, by decide⟩) <;> decide
  · unfold evalPoly2_3 borromeanPoly borromeanPatch nextFin
    simp only
    cases (v ⟨0, by decide⟩) <;> cases (v ⟨1, by decide⟩) <;> cases (v ⟨2, by decide⟩) <;> decide

/-- Explicit degree-2 refutation certificate for `borromeanPolys` (`mask = [true, true, true]`):
    summing all three quadratic constraints cancels every `xᵢxⱼ` pair and leaves `1`. -/
def borromean_has_poly2Refutation : Poly2RefutationCert borromeanPolys where
  mask   := [true, true, true]
  len_eq := rfl
  is_one := rfl

theorem borromean_check_poly2Refutation :
    checkPoly2Refutation borromeanPolys [true, true, true] = true := rfl

/-- Direct soundness corollary proving `borromeanAndSheaf` has no global section
    solely from its degree-2 refutation certificate! -/
theorem borromean_unsat_via_poly2Refutation :
    ¬ ∃ g : Vec 3, GlobalSection borromeanAndSheaf g := by
  intro ⟨g, hg⟩
  apply poly2Refutation_implies_unsat borromean_has_poly2Refutation
  refine ⟨g, fun p hp => ?_⟩
  simp only [borromeanPolys, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact (evalPoly2_3_borromeanPoly_iff ⟨0, by decide⟩ g).mpr (hg ⟨0, by decide⟩)
  · exact (evalPoly2_3_borromeanPoly_iff ⟨1, by decide⟩ g).mpr (hg ⟨1, by decide⟩)
  · exact (evalPoly2_3_borromeanPoly_iff ⟨2, by decide⟩ g).mpr (hg ⟨2, by decide⟩)

/-- No degree-≤-1 (affine) polynomial agrees with any `borromeanPoly p` on all `Vec 3`. -/
theorem degree1_cannot_represent_borromean (p : Fin 3) (lin : Poly2_3)
    (hLin : isDegreeLe1 lin) :
    ∃ v : Vec 3, evalPoly2_3 lin v ≠ evalPoly2_3 (borromeanPoly p) v := by
  rcases hLin with ⟨hq01, hq02, hq12⟩
  let e0 : Vec 3 := fun i => i.val == 0
  let e1 : Vec 3 := fun i => i.val == 1
  let e2 : Vec 3 := fun i => i.val == 2
  let e01 : Vec 3 := fun i => i.val == 0 || i.val == 1
  let e12 : Vec 3 := fun i => i.val == 1 || i.val == 2
  let z : Vec 3 := vecZero 3
  -- Helper: any degree-≤-1 polynomial satisfies the XOR-triple identity
  -- f(a) ⊕ f(b) ⊕ f(a⊕b) ⊕ f(0) = false
  have hQuad : ∀ (a b : Vec 3),
      xor (xor (evalPoly2_3 lin a) (evalPoly2_3 lin b))
          (xor (evalPoly2_3 lin (fun i => xor (a i) (b i))) (evalPoly2_3 lin z)) = false := by
    intro a b
    have hlin_xor : ∀ (l x y : Bool), xor (and l x) (and l y) = and l (xor x y) := by decide
    have hswap4 : ∀ x y z w : Bool, xor (xor x y) (xor z w) = xor (xor x z) (xor y w) := by decide
    have hself : ∀ x : Bool, xor x x = false := by decide
    have hf : ∀ (x0 x1 x2 : Bool),
        xor (xor (xor lin.c (and lin.l0 x0)) (xor (and lin.l1 x1) (and lin.l2 x2)))
            (xor (xor (and false (and x0 x1)) (and false (and x0 x2)))
                 (and false (and x1 x2))) =
        xor (xor lin.c (and lin.l0 x0)) (xor (and lin.l1 x1) (and lin.l2 x2)) := by
      intro x0 x1 x2; simp
    unfold evalPoly2_3 z vecZero
    dsimp only
    rw [hq01, hq02, hq12, hf, hf, hf, hf]
    simp only [Bool.and_false, Bool.xor_false]
    rw [hswap4 (xor lin.c (and lin.l0 (a ⟨0, by decide⟩)))
               (xor (and lin.l1 (a ⟨1, by decide⟩)) (and lin.l2 (a ⟨2, by decide⟩)))
               (xor lin.c (and lin.l0 (b ⟨0, by decide⟩)))
               (xor (and lin.l1 (b ⟨1, by decide⟩)) (and lin.l2 (b ⟨2, by decide⟩)))]
    rw [hswap4 lin.c (and lin.l0 (a ⟨0, by decide⟩)) lin.c (and lin.l0 (b ⟨0, by decide⟩))]
    rw [hswap4 (and lin.l1 (a ⟨1, by decide⟩)) (and lin.l2 (a ⟨2, by decide⟩))
               (and lin.l1 (b ⟨1, by decide⟩)) (and lin.l2 (b ⟨2, by decide⟩))]
    rw [hself lin.c, Bool.false_xor, hlin_xor, hlin_xor, hlin_xor]
    have hfin : ∀ (c s0 s1 s2 : Bool),
        xor (xor s0 (xor s1 s2)) (xor (xor (xor c s0) (xor s1 s2)) c) = false := by
      decide
    exact hfin lin.c _ _ _
  have hNotAll : ¬ ∀ v : Vec 3, evalPoly2_3 lin v = evalPoly2_3 (borromeanPoly p) v := by
    revert p hQuad
    refine fin3_cases ?_ ?_ ?_
    · intro hQuad hEq
      have ht := hQuad e0 e1
      have h01 : (fun i : Fin 3 => xor (e0 i) (e1 i)) = e01 := by
        funext i; rcases i with ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
      rw [h01, hEq e0, hEq e1, hEq e01, hEq z] at ht
      cases ht
    · intro hQuad hEq
      have ht := hQuad e0 e1
      have h01 : (fun i : Fin 3 => xor (e0 i) (e1 i)) = e01 := by
        funext i; rcases i with ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
      rw [h01, hEq e0, hEq e1, hEq e01, hEq z] at ht
      cases ht
    · intro hQuad hEq
      have ht := hQuad e1 e2
      have h12 : (fun i : Fin 3 => xor (e1 i) (e2 i)) = e12 := by
        funext i; rcases i with ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl
      rw [h12, hEq e1, hEq e2, hEq e12, hEq z] at ht
      cases ht
  exact Classical.not_forall.mp hNotAll

/-- **Degree-1 vs Degree-2 Refutation Separation**:
    Packages the exact step from `MC = 0` (linear degree-1 refutations) to
    `MC ≥ 1` (`borromeanAndSheaf`, unrepresentable at degree ≤ 1 yet refutable
    in one step at degree 2 with certificate `[true, true, true]`). -/
theorem degree1_vs_degree2_refutation_separation :
    (∀ p : Fin 3, ∀ lin : Poly2_3, isDegreeLe1 lin →
      ∃ v : Vec 3, evalPoly2_3 lin v ≠ evalPoly2_3 (borromeanPoly p) v) ∧
    (∀ p : Fin 3, ∀ v : Vec 3,
      evalPoly2_3 (borromeanPoly p) v = false ↔ borromeanPatch p v = true) ∧
    checkPoly2Refutation borromeanPolys [true, true, true] = true ∧
    Nonempty (Poly2RefutationCert borromeanPolys) ∧
    ¬ ∃ g : Vec 3, GlobalSection borromeanAndSheaf g :=
  ⟨degree1_cannot_represent_borromean,
   evalPoly2_3_borromeanPoly_iff,
   borromean_check_poly2Refutation,
   ⟨borromean_has_poly2Refutation⟩,
   borromean_unsat_via_poly2Refutation⟩

end Info.CompressionPhaseTransition
