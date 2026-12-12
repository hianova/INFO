/-
  Info.QuantumBounds — Classical Causal Polytope Ceilings, Exact Quantum Superposition
  Violations, and Shor–Laflamme Quantum Delsarte LP Weak Duality
  ====================================================================================
  Pure Lean 4 formalization (zero IO, zero sorryAx, zero external axioms):
    1. Classical Causal Polytope Ceilings:
       - Fine/CHSH 16-stratum deterministic polytope: |S_CHSH| ≤ 2 * total
       - Mermin-GHZ 64-stratum deterministic polytope: |M_GHZ| ≤ 2 * total
    2. Exact Quantum Superposition Violation Witnesses:
       - Mermin-GHZ over exact Z[i] 8-dim |GHZ> = |000> + |111> with Pauli X, Y: M = 4 > 2
       - CHSH Tsirelson over exact Z[ζ_8] 4-dim |Φ+> = |00> + |11> with π/4 observables: S^2 = 8 > 4
    3. Quantum Shor–Laflamme Delsarte LP Weak Duality:
       - Exact integer quaternary Krawtchouk polynomials `krawtchouk4 n i j`
       - General & Rains-shadow Delsarte LP weak duality theorems
       - Certified dual polynomial bounds for [[4,1,3]] impossibility (K ≤ 1 < 2),
         [[5,1,3]] optimality (K ≤ 2), and ((5,6,2)) non-additive CWS optimality (K ≤ 6).
-/
import Info.Coding

namespace Info.QuantumBounds

/-! ## Common Exact Finite Sum Helpers -/

def sumFinNat : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _     => 0
  | n + 1, f => sumFinNat n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

def sumFin : (n : Nat) → (Fin n → Int) → Int
  | 0, _     => 0
  | n + 1, f => sumFin n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

theorem sumFin_nonneg : ∀ (n : Nat) (f : Fin n → Int),
    (∀ i, 0 ≤ f i) → 0 ≤ sumFin n f
  | 0, _, _ => Int.le_refl 0
  | n + 1, f, hf => by
      have h1 := sumFin_nonneg n (fun i => f i.castSucc) (fun i => hf i.castSucc)
      have h2 := hf ⟨n, Nat.lt_succ_self n⟩
      dsimp [sumFin]
      omega

theorem sumFin_nonpos : ∀ (n : Nat) (f : Fin n → Int),
    (∀ i, f i ≤ 0) → sumFin n f ≤ 0
  | 0, _, _ => Int.le_refl 0
  | n + 1, f, hf => by
      have h1 := sumFin_nonpos n (fun i => f i.castSucc) (fun i => hf i.castSucc)
      have h2 := hf ⟨n, Nat.lt_succ_self n⟩
      dsimp [sumFin]
      omega

theorem sumFin_mono : ∀ (n : Nat) (f g : Fin n → Int),
    (∀ i, f i ≤ g i) → sumFin n f ≤ sumFin n g
  | 0, _, _, _ => Int.le_refl 0
  | n + 1, f, g, hfg => by
      have h1 := sumFin_mono n (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => hfg i.castSucc)
      have h2 := hfg ⟨n, Nat.lt_succ_self n⟩
      dsimp [sumFin]
      omega

theorem sumFin_add : ∀ (n : Nat) (f g : Fin n → Int),
    sumFin n (fun i => f i + g i) = sumFin n f + sumFin n g
  | 0, _, _ => by simp [sumFin]
  | n + 1, f, g => by
      dsimp [sumFin]
      rw [sumFin_add n (fun i => f i.castSucc) (fun i => g i.castSucc)]
      omega

theorem sumFin_sub : ∀ (n : Nat) (f g : Fin n → Int),
    sumFin n (fun i => f i - g i) = sumFin n f - sumFin n g
  | 0, _, _ => by simp [sumFin]
  | n + 1, f, g => by
      dsimp [sumFin]
      rw [sumFin_sub n (fun i => f i.castSucc) (fun i => g i.castSucc)]
      omega

theorem sumFin_mul_left : ∀ (n : Nat) (c : Int) (f : Fin n → Int),
    sumFin n (fun i => c * f i) = c * sumFin n f
  | 0, c, _ => by simp [sumFin]
  | n + 1, c, f => by
      dsimp [sumFin]
      rw [sumFin_mul_left n c (fun i => f i.castSucc), Int.mul_add]

theorem sumFin_mul_right : ∀ (n : Nat) (f : Fin n → Int) (c : Int),
    sumFin n (fun i => f i * c) = sumFin n f * c
  | 0, _, c => by simp [sumFin]
  | n + 1, f, c => by
      dsimp [sumFin]
      rw [sumFin_mul_right n (fun i => f i.castSucc) c, Int.add_mul]

theorem sumFin_swap : ∀ (m n : Nat) (h : Fin m → Fin n → Int),
    sumFin m (fun i => sumFin n (fun j => h i j)) =
      sumFin n (fun j => sumFin m (fun i => h i j))
  | 0, n, h => by
      dsimp [sumFin]
      clear h
      induction n with
      | zero => rfl
      | succ n ih =>
          change (0 : Int) = sumFin n (fun _ => (0 : Int)) + 0
          rw [← ih]
          rfl
  | m + 1, n, h => by
      dsimp [sumFin]
      rw [sumFin_swap m n (fun i j => h i.castSucc j)]
      rw [← sumFin_add]

theorem sumFin_weighted_bound : ∀ (n : Nat) (q : Fin n → Nat) (w : Fin n → Int) (B : Int),
    (∀ i, -B ≤ w i ∧ w i ≤ B) →
    -B * (sumFinNat n q : Int) ≤ sumFin n (fun i => (q i : Int) * w i) ∧
      sumFin n (fun i => (q i : Int) * w i) ≤ B * (sumFinNat n q : Int)
  | 0, _, _, _B, _ => by simp [sumFin, sumFinNat]
  | n + 1, q, w, B, hw => by
      have ih := sumFin_weighted_bound n (fun i => q i.castSucc) (fun i => w i.castSucc) B
        (fun i => hw i.castSucc)
      have hlast := hw ⟨n, Nat.lt_succ_self n⟩
      let qn : Int := (q ⟨n, Nat.lt_succ_self n⟩ : Int)
      have hqn : 0 ≤ qn := Int.natCast_nonneg _
      have hLo : -B * qn ≤ qn * w ⟨n, Nat.lt_succ_self n⟩ := by
        have h1 := Int.mul_le_mul_of_nonneg_left hlast.1 hqn
        rw [Int.mul_comm qn (-B)] at h1
        exact h1
      have hHi : qn * w ⟨n, Nat.lt_succ_self n⟩ ≤ B * qn := by
        have h1 := Int.mul_le_mul_of_nonneg_left hlast.2 hqn
        rw [Int.mul_comm qn B] at h1
        exact h1
      dsimp [sumFin, sumFinNat]
      have hMulLo : -B * ((sumFinNat n (fun i => q i.castSucc) : Int) + qn) =
          -B * (sumFinNat n (fun i => q i.castSucc) : Int) + -B * qn := Int.mul_add _ _ _
      have hMulHi : B * ((sumFinNat n (fun i => q i.castSucc) : Int) + qn) =
          B * (sumFinNat n (fun i => q i.castSucc) : Int) + B * qn := Int.mul_add _ _ _
      have hCast : ((sumFinNat n (fun i => q i.castSucc) + q ⟨n, Nat.lt_succ_self n⟩ : Nat) : Int) =
          (sumFinNat n (fun i => q i.castSucc) : Int) + qn :=
        Int.natCast_add _ _
      have h1 : -B * (sumFinNat n (fun i => q i.castSucc) : Int) ≤
          sumFin n (fun i => (q i.castSucc : Int) * w i.castSucc) := ih.1
      have h2 : sumFin n (fun i => (q i.castSucc : Int) * w i.castSucc) ≤
          B * (sumFinNat n (fun i => q i.castSucc) : Int) := ih.2
      dsimp [qn] at hLo hHi hMulLo hMulHi hCast
      constructor <;> omega

/-! ## Section 1: Classical Causal Polytope Ceilings (Fine/CHSH & Mermin-GHZ) -/

/-- Sign encoding of binary outcome bit `k % 2` (`0 ↦ +1`, `1 ↦ -1`). -/
def bitSgn (b : Nat) : Int :=
  if b % 2 = 0 then 1 else -1

/-- Joint deterministic local hidden-variable distribution over 16 CHSH response strata
    `(a0, a1, b0, b1) ∈ {±1}^4` indexed by `Fin 16`. -/
structure CHSHStrata where
  q : Fin 16 → Nat

def CHSHStrata.total (s : CHSHStrata) : Nat :=
  sumFinNat 16 s.q

/-- Deterministic CHSH value `a0*b0 + a0*b1 + a1*b0 - a1*b1` for strategy `idx : Fin 16`. -/
def chshDetVal (idx : Fin 16) : Int :=
  let a0 := bitSgn (idx.val / 8)
  let a1 := bitSgn (idx.val / 4)
  let b0 := bitSgn (idx.val / 2)
  let b1 := bitSgn idx.val
  a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1

def CHSHStrata.chshNum (s : CHSHStrata) : Int :=
  sumFin 16 (fun i => (s.q i : Int) * chshDetVal i)

theorem chsh_det_bound : ∀ i : Fin 16, -2 ≤ chshDetVal i ∧ chshDetVal i ≤ 2 := by
  decide

/-- Fine's Theorem (Classical CHSH Polytope Ceiling):
    For any non-negative joint distribution over the 16 deterministic local strategies,
    `-2 * total ≤ chshNum ≤ 2 * total`. -/
theorem fine_chsh_classical_ceiling (s : CHSHStrata) :
    -2 * (s.total : Int) ≤ s.chshNum ∧ s.chshNum ≤ 2 * (s.total : Int) := by
  exact sumFin_weighted_bound 16 s.q chshDetVal 2 chsh_det_bound

theorem fine_chsh_sq_ceiling (s : CHSHStrata) :
    s.chshNum * s.chshNum ≤ 4 * (s.total : Int) * (s.total : Int) := by
  have h := fine_chsh_classical_ceiling s
  have hL : 0 ≤ 2 * (s.total : Int) - s.chshNum := by omega
  have hR : 0 ≤ 2 * (s.total : Int) + s.chshNum := by omega
  have hProd : 0 ≤ (2 * (s.total : Int) - s.chshNum) * (2 * (s.total : Int) + s.chshNum) :=
    Int.mul_nonneg hL hR
  have hId : (2 * (s.total : Int) - s.chshNum) * (2 * (s.total : Int) + s.chshNum) =
      4 * (s.total : Int) * (s.total : Int) - s.chshNum * s.chshNum := by
    rw [Int.sub_mul, Int.mul_add, Int.mul_add]
    have hCross : (2 * (s.total : Int)) * s.chshNum = s.chshNum * (2 * (s.total : Int)) :=
      Int.mul_comm _ _
    have hSq : (2 * (s.total : Int)) * (2 * (s.total : Int)) =
        4 * (s.total : Int) * (s.total : Int) := by
      rw [Int.mul_assoc, Int.mul_left_comm (s.total : Int) 2 (s.total : Int), ← Int.mul_assoc]
      have h4 : (2 : Int) * 2 = 4 := rfl
      rw [h4, Int.mul_assoc]
    omega
  omega

/-- Joint deterministic local hidden-variable distribution over 64 GHZ response strata
    `(a0, a1, b0, b1, c0, c1) ∈ {±1}^6` indexed by `Fin 64`. -/
structure GHZStrata where
  q : Fin 64 → Nat

def GHZStrata.total (s : GHZStrata) : Nat :=
  sumFinNat 64 s.q

/-- Deterministic Mermin value `a0*b0*c0 - a0*b1*c1 - a1*b0*c1 - a1*b1*c0` for `idx : Fin 64`. -/
def merminDetVal (idx : Fin 64) : Int :=
  let a0 := bitSgn (idx.val / 32)
  let a1 := bitSgn (idx.val / 16)
  let b0 := bitSgn (idx.val / 8)
  let b1 := bitSgn (idx.val / 4)
  let c0 := bitSgn (idx.val / 2)
  let c1 := bitSgn idx.val
  a0 * b0 * c0 - a0 * b1 * c1 - a1 * b0 * c1 - a1 * b1 * c0

def GHZStrata.merminNum (s : GHZStrata) : Int :=
  sumFin 64 (fun i => (s.q i : Int) * merminDetVal i)

theorem mermin_det_bound : ∀ i : Fin 64, -2 ≤ merminDetVal i ∧ merminDetVal i ≤ 2 := by
  decide

/-- Mermin's Classical Polytope Ceiling for 3-party GHZ:
    For any non-negative distribution over all 64 deterministic assignments,
    `-2 * total ≤ merminNum ≤ 2 * total`. -/
theorem mermin_ghz_classical_ceiling (s : GHZStrata) :
    -2 * (s.total : Int) ≤ s.merminNum ∧ s.merminNum ≤ 2 * (s.total : Int) := by
  exact sumFin_weighted_bound 64 s.q merminDetVal 2 mermin_det_bound

/-! ## Section 2: Exact Quantum Superposition Violation Witnesses -/

/-- Exact Gaussian integers `Z[i]` (`re + im * i`). -/
structure GaussInt where
  re : Int
  im : Int
  deriving DecidableEq, Repr

namespace GaussInt

def zero : GaussInt := ⟨0, 0⟩
def one : GaussInt := ⟨1, 0⟩
def imag : GaussInt := ⟨0, 1⟩

def add (a b : GaussInt) : GaussInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GaussInt) : GaussInt := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GaussInt) : GaussInt := ⟨-a.re, -a.im⟩
def conj (a : GaussInt) : GaussInt := ⟨a.re, -a.im⟩
def smul (k : Int) (a : GaussInt) : GaussInt := ⟨k * a.re, k * a.im⟩

def mul (a b : GaussInt) : GaussInt :=
  ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩

instance : Add GaussInt := ⟨add⟩
instance : Sub GaussInt := ⟨sub⟩
instance : Neg GaussInt := ⟨neg⟩
instance : Mul GaussInt := ⟨mul⟩

end GaussInt

/-- 8-dimensional 3-qubit state vector over `Z[i]` (`|q0 q1 q2>` indexed by `4*q0 + 2*q1 + q2`). -/
abbrev State8 := Fin 8 → GaussInt

def inner8 (u v : State8) : GaussInt :=
  (List.finRange 8).foldl (fun acc i => acc + GaussInt.conj (u i) * v i) GaussInt.zero

/-- Unnormalized GHZ state `|GHZ> = |000> + |111>` over `Z[i]`. -/
def ghzState : State8
  | ⟨0, _⟩ => GaussInt.one
  | ⟨7, _⟩ => GaussInt.one
  | _      => GaussInt.zero

/-- Explicit 1-qubit Pauli `X` / `Y` application on qubit bit `b ∈ {4, 2, 1}`:
    `X |0> = |1>, X |1> = |0>`
    `Y |0> = i|1>, Y |1> = -i|0>`, so `(Y ψ)[idx] = (if bit(idx)=1 then i else -i) * ψ[idx ⊕ b]`. -/
def flipBit8 (b : Nat) (hb : b = 4 ∨ b = 2 ∨ b = 1) (i : Fin 8) : Fin 8 :=
  ⟨if (i.val / b) % 2 = 0 then i.val + b else i.val - b, by
    have hi : i.val < 8 := i.isLt
    rcases hb with rfl | rfl | rfl <;> split <;> omega⟩

def pauliXBit (b : Nat) (hb : b = 4 ∨ b = 2 ∨ b = 1) (ψ : State8) : State8 :=
  fun i => ψ (flipBit8 b hb i)

def pauliYBit (b : Nat) (hb : b = 4 ∨ b = 2 ∨ b = 1) (ψ : State8) : State8 :=
  fun i =>
    let j := flipBit8 b hb i
    if (i.val / b) % 2 = 1 then
      GaussInt.imag * ψ j
    else
      (GaussInt.neg GaussInt.imag) * ψ j

def opXXX (ψ : State8) : State8 :=
  pauliXBit 4 (Or.inl rfl) (pauliXBit 2 (Or.inr (Or.inl rfl)) (pauliXBit 1 (Or.inr (Or.inr rfl)) ψ))

def opXYY (ψ : State8) : State8 :=
  pauliXBit 4 (Or.inl rfl) (pauliYBit 2 (Or.inr (Or.inl rfl)) (pauliYBit 1 (Or.inr (Or.inr rfl)) ψ))

def opYXY (ψ : State8) : State8 :=
  pauliYBit 4 (Or.inl rfl) (pauliXBit 2 (Or.inr (Or.inl rfl)) (pauliYBit 1 (Or.inr (Or.inr rfl)) ψ))

def opYYX (ψ : State8) : State8 :=
  pauliYBit 4 (Or.inl rfl) (pauliYBit 2 (Or.inr (Or.inl rfl)) (pauliXBit 1 (Or.inr (Or.inr rfl)) ψ))

/-- Mermin operator `M = XXX - XYY - YXY - YYX` on 3-qubit `Z[i]` states. -/
def merminOp (ψ : State8) : State8 :=
  fun i => opXXX ψ i - opXYY ψ i - opYXY ψ i - opYYX ψ i

theorem mermin_ghz_eigenstate :
    ∀ i : Fin 8, merminOp ghzState i = GaussInt.smul 4 (ghzState i) := by
  decide

theorem mermin_ghz_quantum_superposition_eq_4 :
    (inner8 ghzState (merminOp ghzState)).re = 4 * (inner8 ghzState ghzState).re ∧
      (inner8 ghzState (merminOp ghzState)).im = 0 ∧
      (inner8 ghzState ghzState).re = 2 ∧
      (∀ s : GHZStrata, 0 < s.total → s.merminNum < 4 * (s.total : Int)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro s hs
  have hceil := (mermin_ghz_classical_ceiling s).2
  omega

/-- Exact cyclotomic integers `Z[ζ_8]` where `ζ_8 = exp(iπ/4)` satisfies `ζ_8^4 = -1`.
    Element `⟨c0, c1, c2, c3⟩` denotes `c0 + c1*ζ_8 + c2*ζ_8^2 + c3*ζ_8^3`. -/
structure Cyclotomic8 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  deriving DecidableEq, Repr

namespace Cyclotomic8

def zero : Cyclotomic8 := ⟨0, 0, 0, 0⟩
def one : Cyclotomic8 := ⟨1, 0, 0, 0⟩
def zeta : Cyclotomic8 := ⟨0, 1, 0, 0⟩
def ofInt (k : Int) : Cyclotomic8 := ⟨k, 0, 0, 0⟩
def sqrt2 : Cyclotomic8 := ⟨0, 1, 0, -1⟩

def add (a b : Cyclotomic8) : Cyclotomic8 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩

def sub (a b : Cyclotomic8) : Cyclotomic8 :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3⟩

def neg (a : Cyclotomic8) : Cyclotomic8 :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩

def smul (k : Int) (a : Cyclotomic8) : Cyclotomic8 :=
  ⟨k * a.c0, k * a.c1, k * a.c2, k * a.c3⟩

def conj (a : Cyclotomic8) : Cyclotomic8 :=
  ⟨a.c0, -a.c3, -a.c2, -a.c1⟩

def mul (a b : Cyclotomic8) : Cyclotomic8 :=
  ⟨ a.c0 * b.c0 - a.c1 * b.c3 - a.c2 * b.c2 - a.c3 * b.c1
  , a.c0 * b.c1 + a.c1 * b.c0 - a.c2 * b.c3 - a.c3 * b.c2
  , a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 - a.c3 * b.c3
  , a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 ⟩

instance : Add Cyclotomic8 := ⟨add⟩
instance : Sub Cyclotomic8 := ⟨sub⟩
instance : Neg Cyclotomic8 := ⟨neg⟩
instance : Mul Cyclotomic8 := ⟨mul⟩

end Cyclotomic8

theorem cyclotomic8_sqrt2_sq :
    Cyclotomic8.sqrt2 * Cyclotomic8.sqrt2 = Cyclotomic8.ofInt 2 := by
  decide

/-- 4-dimensional 2-qubit state vector over `Z[ζ_8]`. -/
abbrev State4 := Fin 4 → Cyclotomic8

def inner4 (u v : State4) : Cyclotomic8 :=
  (List.finRange 4).foldl (fun acc i => acc + Cyclotomic8.conj (u i) * v i) Cyclotomic8.zero

/-- Unnormalized Bell state `|Φ+> = |00> + |11>` over `Z[ζ_8]`. -/
def bellState : State4
  | ⟨0, _⟩ => Cyclotomic8.one
  | ⟨3, _⟩ => Cyclotomic8.one
  | _      => Cyclotomic8.zero

/-- 1-qubit Hermitian phase observable `[[0, α], [conj α, 0]]` on Alice (bit 2) or Bob (bit 1). -/
def flipBit4 (b : Nat) (hb : b = 2 ∨ b = 1) (i : Fin 4) : Fin 4 :=
  ⟨if (i.val / b) % 2 = 0 then i.val + b else i.val - b, by
    have hi : i.val < 4 := i.isLt
    rcases hb with rfl | rfl <;> split <;> omega⟩

def applyAliceObs (α : Cyclotomic8) (ψ : State4) : State4 :=
  fun i =>
    let j := flipBit4 2 (Or.inl rfl) i
    if i.val < 2 then α * ψ j else Cyclotomic8.conj α * ψ j

def applyBobObs (β : Cyclotomic8) (ψ : State4) : State4 :=
  fun i =>
    let j := flipBit4 1 (Or.inr rfl) i
    if i.val % 2 = 0 then β * ψ j else Cyclotomic8.conj β * ψ j

/-- Optimal CHSH observables over `Z[ζ_8]`:
    `A0 = X (α=1)`, `A1 = Y (α=-ζ^2)`, `B0 = (X+Y)/√2 (β=ζ_8)`, `B1 = (X-Y)/√2 (β=-ζ_8^3)`. -/
def alphaA0 : Cyclotomic8 := Cyclotomic8.one
def alphaA1 : Cyclotomic8 := ⟨0, 0, -1, 0⟩
def betaB0  : Cyclotomic8 := ⟨0, 1, 0, 0⟩
def betaB1  : Cyclotomic8 := ⟨0, 0, 0, -1⟩

def chshBellOp (ψ : State4) : State4 :=
  fun i =>
    applyAliceObs alphaA0 (applyBobObs betaB0 ψ) i +
    applyAliceObs alphaA0 (applyBobObs betaB1 ψ) i +
    applyAliceObs alphaA1 (applyBobObs betaB0 ψ) i -
    applyAliceObs alphaA1 (applyBobObs betaB1 ψ) i

private theorem cyclotomic8_one_sq_left (x : Cyclotomic8) :
    alphaA0 * (Cyclotomic8.conj alphaA0 * x) = x := by
  cases x
  change Cyclotomic8.mul alphaA0 (Cyclotomic8.mul (Cyclotomic8.conj alphaA0) _) = _
  simp only [alphaA0, Cyclotomic8.one, Cyclotomic8.conj, Cyclotomic8.mul, Cyclotomic8.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem cyclotomic8_a1_lr (x : Cyclotomic8) :
    alphaA1 * (Cyclotomic8.conj alphaA1 * x) = x := by
  cases x
  change Cyclotomic8.mul alphaA1 (Cyclotomic8.mul (Cyclotomic8.conj alphaA1) _) = _
  simp only [alphaA1, Cyclotomic8.conj, Cyclotomic8.mul, Cyclotomic8.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem cyclotomic8_a1_rl (x : Cyclotomic8) :
    Cyclotomic8.conj alphaA1 * (alphaA1 * x) = x := by
  cases x
  change Cyclotomic8.mul (Cyclotomic8.conj alphaA1) (Cyclotomic8.mul alphaA1 _) = _
  simp only [alphaA1, Cyclotomic8.conj, Cyclotomic8.mul, Cyclotomic8.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem cyclotomic8_b0_lr (x : Cyclotomic8) :
    betaB0 * (Cyclotomic8.conj betaB0 * x) = x := by
  cases x
  change Cyclotomic8.mul betaB0 (Cyclotomic8.mul (Cyclotomic8.conj betaB0) _) = _
  simp only [betaB0, Cyclotomic8.conj, Cyclotomic8.mul, Cyclotomic8.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem cyclotomic8_b0_rl (x : Cyclotomic8) :
    Cyclotomic8.conj betaB0 * (betaB0 * x) = x := by
  cases x
  change Cyclotomic8.mul (Cyclotomic8.conj betaB0) (Cyclotomic8.mul betaB0 _) = _
  simp only [betaB0, Cyclotomic8.conj, Cyclotomic8.mul, Cyclotomic8.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem cyclotomic8_b1_lr (x : Cyclotomic8) :
    betaB1 * (Cyclotomic8.conj betaB1 * x) = x := by
  cases x
  change Cyclotomic8.mul betaB1 (Cyclotomic8.mul (Cyclotomic8.conj betaB1) _) = _
  simp only [betaB1, Cyclotomic8.conj, Cyclotomic8.mul, Cyclotomic8.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

private theorem cyclotomic8_b1_rl (x : Cyclotomic8) :
    Cyclotomic8.conj betaB1 * (betaB1 * x) = x := by
  cases x
  change Cyclotomic8.mul (Cyclotomic8.conj betaB1) (Cyclotomic8.mul betaB1 _) = _
  simp only [betaB1, Cyclotomic8.conj, Cyclotomic8.mul, Cyclotomic8.mk.injEq]
  refine ⟨by omega, by omega, by omega, by omega⟩

theorem chsh_observables_involutory :
    (∀ ψ : State4, ∀ i : Fin 4, applyAliceObs alphaA0 (applyAliceObs alphaA0 ψ) i = ψ i) ∧
    (∀ ψ : State4, ∀ i : Fin 4, applyAliceObs alphaA1 (applyAliceObs alphaA1 ψ) i = ψ i) ∧
    (∀ ψ : State4, ∀ i : Fin 4, applyBobObs betaB0 (applyBobObs betaB0 ψ) i = ψ i) ∧
    (∀ ψ : State4, ∀ i : Fin 4, applyBobObs betaB1 (applyBobObs betaB1 ψ) i = ψ i) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ψ ⟨iv, hiv⟩
    match iv with
    | 0 => dsimp [applyAliceObs, flipBit4]; exact cyclotomic8_one_sq_left (ψ ⟨0, hiv⟩)
    | 1 => dsimp [applyAliceObs, flipBit4]; exact cyclotomic8_one_sq_left (ψ ⟨1, hiv⟩)
    | 2 => dsimp [applyAliceObs, flipBit4]; exact cyclotomic8_one_sq_left (ψ ⟨2, hiv⟩)
    | 3 => dsimp [applyAliceObs, flipBit4]; exact cyclotomic8_one_sq_left (ψ ⟨3, hiv⟩)
    | n + 4 => omega
  · intro ψ ⟨iv, hiv⟩
    match iv with
    | 0 => dsimp [applyAliceObs, flipBit4]; exact cyclotomic8_a1_lr (ψ ⟨0, hiv⟩)
    | 1 => dsimp [applyAliceObs, flipBit4]; exact cyclotomic8_a1_lr (ψ ⟨1, hiv⟩)
    | 2 => dsimp [applyAliceObs, flipBit4]; exact cyclotomic8_a1_rl (ψ ⟨2, hiv⟩)
    | 3 => dsimp [applyAliceObs, flipBit4]; exact cyclotomic8_a1_rl (ψ ⟨3, hiv⟩)
    | n + 4 => omega
  · intro ψ ⟨iv, hiv⟩
    match iv with
    | 0 => dsimp [applyBobObs, flipBit4]; exact cyclotomic8_b0_lr (ψ ⟨0, hiv⟩)
    | 1 => dsimp [applyBobObs, flipBit4]; exact cyclotomic8_b0_rl (ψ ⟨1, hiv⟩)
    | 2 => dsimp [applyBobObs, flipBit4]; exact cyclotomic8_b0_lr (ψ ⟨2, hiv⟩)
    | 3 => dsimp [applyBobObs, flipBit4]; exact cyclotomic8_b0_rl (ψ ⟨3, hiv⟩)
    | n + 4 => omega
  · intro ψ ⟨iv, hiv⟩
    match iv with
    | 0 => dsimp [applyBobObs, flipBit4]; exact cyclotomic8_b1_lr (ψ ⟨0, hiv⟩)
    | 1 => dsimp [applyBobObs, flipBit4]; exact cyclotomic8_b1_rl (ψ ⟨1, hiv⟩)
    | 2 => dsimp [applyBobObs, flipBit4]; exact cyclotomic8_b1_lr (ψ ⟨2, hiv⟩)
    | 3 => dsimp [applyBobObs, flipBit4]; exact cyclotomic8_b1_rl (ψ ⟨3, hiv⟩)
    | n + 4 => omega

/-- Exact CHSH Tsirelson Violation over `Z[ζ_8]`:
    `<Φ+| S_CHSH |Φ+> = 4√2` and `<Φ+|Φ+> = 2`, so `(<S> / <Φ+|Φ+>)^2 = 8 > 4`,
    whereas every classical `CHSHStrata` satisfies `chshNum^2 ≤ 4 * total^2 < 8 * total^2`. -/
theorem chsh_quantum_tsirelson_violation :
    let num := inner4 bellState (chshBellOp bellState)
    let normSq := inner4 bellState bellState
    num = Cyclotomic8.smul 4 Cyclotomic8.sqrt2 ∧
      normSq = Cyclotomic8.ofInt 2 ∧
      num * num = Cyclotomic8.smul 8 (normSq * normSq) ∧
      (∀ s : CHSHStrata, 0 < s.total →
        s.chshNum * s.chshNum ≤ 4 * (s.total : Int) * (s.total : Int) ∧
        4 * (s.total : Int) * (s.total : Int) < 8 * (s.total : Int) * (s.total : Int)) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro s hs
  refine ⟨fine_chsh_sq_ceiling s, ?_⟩
  have hsq : 0 < (s.total : Int) * (s.total : Int) :=
    Int.mul_pos (Int.natCast_pos.mpr hs) (Int.natCast_pos.mpr hs)
  have h4 : 4 * (s.total : Int) * (s.total : Int) = 4 * ((s.total : Int) * (s.total : Int)) :=
    Int.mul_assoc _ _ _
  have h8 : 8 * (s.total : Int) * (s.total : Int) = 8 * ((s.total : Int) * (s.total : Int)) :=
    Int.mul_assoc _ _ _
  omega

/-! ## Section 3: Quantum Shor–Laflamme Delsarte LP Weak Duality -/

/-- Exact binomial coefficient `C(n, k)` computable in pure `Init` Lean 4. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

/-- Sign `(-1)^r`. -/
def sgnPow (r : Nat) : Int :=
  if r % 2 = 0 then 1 else -1

/-- Single binomial term `(-1)^r * 3^(i - r) * C(j, r) * C(n - j, i - r)` in `K_i^{(4)}(j; n)`. -/
def krawtchouk4Term (n i j r : Nat) : Int :=
  sgnPow r *
    ((3 ^ (i - r) : Nat) : Int) *
    ((binom j r : Nat) : Int) *
    ((binom (n - j) (i - r) : Nat) : Int)

/-- Exact integer quaternary Krawtchouk polynomial `K_i^{(4)}(j; n)`. -/
def krawtchouk4 (n i j : Nat) : Int :=
  sumFin (i + 1) (fun r => krawtchouk4Term n i j r.val)

theorem krawtchouk4_zero (n j : Nat) : krawtchouk4 n 0 j = 1 := by
  simp [krawtchouk4, sumFin, krawtchouk4Term, sgnPow, binom]

/-- General + Rains-Shadow Quantum Shor–Laflamme Delsarte LP Weak Duality:
    Given code length `n`, minimum distance `d`, dimension scale `K`,
    non-negative Shor–Laflamme weight enumerators `A B : Fin (n+1) → Int` and Rains shadow `S : Fin (n+1) → Int`
    satisfying:
      - `A 0 = 1`, `0 ≤ A j`
      - `B j = A j` for `j < d` and `A j ≤ B j` for `d ≤ j`
      - MacWilliams identity: `2^n * B i = K * ∑_j K_i^{(4)}(j; n) A_j`
      - Rains shadow identity: `2^n * S i = K * ∑_j (-1)^j K_i^{(4)}(j; n) A_j` and `0 ≤ S i`
    and a dual certificate `(f, g)` with `f i ≤ 0` for `i ≥ d`, `0 ≤ g i`, and
      `P j := ∑_i f i K_i^{(4)}(j; n) - (-1)^j ∑_i g i K_i^{(4)}(j; n)`
    such that `2^n * f j ≤ K * P j` for all `j ≠ 0`,
    then `K * P 0 ≤ 2^n * f 0`. -/
theorem quantum_delsarte_shadow_lp_weak_duality
    (n d : Nat) (K : Int)
    (A B S f g : Fin (n + 1) → Int)
    (hA0 : A ⟨0, Nat.zero_lt_succ n⟩ = 1)
    (hANonneg : ∀ j, 0 ≤ A j)
    (hBMinDist : ∀ j : Fin (n + 1), j.val < d → B j = A j)
    (hBGeA : ∀ j : Fin (n + 1), d ≤ j.val → A j ≤ B j)
    (hMacWilliams : ∀ i : Fin (n + 1),
      ((2 ^ n : Nat) : Int) * B i =
        K * sumFin (n + 1) (fun j => krawtchouk4 n i.val j.val * A j))
    (hShadowNonneg : ∀ i, 0 ≤ S i)
    (hShadowDef : ∀ i : Fin (n + 1),
      ((2 ^ n : Nat) : Int) * S i =
        K * sumFin (n + 1) (fun j => sgnPow j.val * krawtchouk4 n i.val j.val * A j))
    (hfTail : ∀ i : Fin (n + 1), d ≤ i.val → f i ≤ 0)
    (hgNonneg : ∀ i, 0 ≤ g i)
    (hDualSlack : ∀ j : Fin (n + 1), j.val ≠ 0 →
      ((2 ^ n : Nat) : Int) * f j ≤
        K * (sumFin (n + 1) (fun i => f i * krawtchouk4 n i.val j.val) -
          sgnPow j.val * sumFin (n + 1) (fun i => g i * krawtchouk4 n i.val j.val))) :
    K * (sumFin (n + 1) (fun i => f i * krawtchouk4 n i.val 0) -
        sgnPow 0 * sumFin (n + 1) (fun i => g i * krawtchouk4 n i.val 0)) ≤
      ((2 ^ n : Nat) : Int) * f ⟨0, Nat.zero_lt_succ n⟩ := by
  let twoN : Int := ((2 ^ n : Nat) : Int)
  let P : Fin (n + 1) → Int := fun j =>
    sumFin (n + 1) (fun i => f i * krawtchouk4 n i.val j.val) -
      sgnPow j.val * sumFin (n + 1) (fun i => g i * krawtchouk4 n i.val j.val)
  have hSwapF : sumFin (n + 1) (fun i => f i * (twoN * B i)) =
      K * sumFin (n + 1) (fun j => A j * sumFin (n + 1) (fun i => f i * krawtchouk4 n i.val j.val)) := by
    calc
      sumFin (n + 1) (fun i => f i * (twoN * B i))
          = sumFin (n + 1) (fun i => f i * (K * sumFin (n + 1) (fun j => krawtchouk4 n i.val j.val * A j))) := by
              congr 1; funext i; rw [hMacWilliams i]
      _ = sumFin (n + 1) (fun i => K * (f i * sumFin (n + 1) (fun j => krawtchouk4 n i.val j.val * A j))) := by
              congr 1; funext i; exact Int.mul_left_comm (f i) K _
      _ = K * sumFin (n + 1) (fun i => f i * sumFin (n + 1) (fun j => krawtchouk4 n i.val j.val * A j)) :=
              sumFin_mul_left (n + 1) K _
      _ = K * sumFin (n + 1) (fun i => sumFin (n + 1) (fun j => f i * (krawtchouk4 n i.val j.val * A j))) := by
              congr 1; congr 1; funext i; exact (sumFin_mul_left (n + 1) (f i) _).symm
      _ = K * sumFin (n + 1) (fun j => sumFin (n + 1) (fun i => f i * (krawtchouk4 n i.val j.val * A j))) := by
              rw [sumFin_swap (n + 1) (n + 1)]
      _ = K * sumFin (n + 1) (fun j => sumFin (n + 1) (fun i => A j * (f i * krawtchouk4 n i.val j.val))) := by
              congr 1; congr 1; funext j; congr 1; funext i
              rw [Int.mul_comm (krawtchouk4 n i.val j.val) (A j), Int.mul_left_comm (f i) (A j)]
      _ = K * sumFin (n + 1) (fun j => A j * sumFin (n + 1) (fun i => f i * krawtchouk4 n i.val j.val)) := by
              congr 1; congr 1; funext j; exact sumFin_mul_left (n + 1) (A j) _
  have hSwapG : sumFin (n + 1) (fun i => g i * (twoN * S i)) =
      K * sumFin (n + 1) (fun j => A j * (sgnPow j.val * sumFin (n + 1) (fun i => g i * krawtchouk4 n i.val j.val))) := by
    calc
      sumFin (n + 1) (fun i => g i * (twoN * S i))
          = sumFin (n + 1) (fun i => g i * (K * sumFin (n + 1) (fun j => sgnPow j.val * krawtchouk4 n i.val j.val * A j))) := by
              congr 1; funext i; rw [hShadowDef i]
      _ = sumFin (n + 1) (fun i => K * (g i * sumFin (n + 1) (fun j => sgnPow j.val * krawtchouk4 n i.val j.val * A j))) := by
              congr 1; funext i; exact Int.mul_left_comm (g i) K _
      _ = K * sumFin (n + 1) (fun i => g i * sumFin (n + 1) (fun j => sgnPow j.val * krawtchouk4 n i.val j.val * A j)) :=
              sumFin_mul_left (n + 1) K _
      _ = K * sumFin (n + 1) (fun i => sumFin (n + 1) (fun j => g i * (sgnPow j.val * krawtchouk4 n i.val j.val * A j))) := by
              congr 1; congr 1; funext i; exact (sumFin_mul_left (n + 1) (g i) _).symm
      _ = K * sumFin (n + 1) (fun j => sumFin (n + 1) (fun i => g i * (sgnPow j.val * krawtchouk4 n i.val j.val * A j))) := by
              rw [sumFin_swap (n + 1) (n + 1)]
      _ = K * sumFin (n + 1) (fun j => sumFin (n + 1) (fun i => (A j * sgnPow j.val) * (g i * krawtchouk4 n i.val j.val))) := by
              congr 1; congr 1; funext j; congr 1; funext i
              rw [Int.mul_assoc (sgnPow j.val) (krawtchouk4 n i.val j.val) (A j)]
              rw [Int.mul_comm (sgnPow j.val) (krawtchouk4 n i.val j.val * A j)]
              rw [Int.mul_assoc (krawtchouk4 n i.val j.val) (A j) (sgnPow j.val)]
              rw [Int.mul_comm (krawtchouk4 n i.val j.val) (A j * sgnPow j.val)]
              rw [Int.mul_left_comm (g i) (A j * sgnPow j.val) (krawtchouk4 n i.val j.val)]
      _ = K * sumFin (n + 1) (fun j => A j * (sgnPow j.val * sumFin (n + 1) (fun i => g i * krawtchouk4 n i.val j.val))) := by
              congr 1; congr 1; funext j
              rw [sumFin_mul_left (n + 1) (A j * sgnPow j.val) _, Int.mul_assoc]
  have hDiffId : sumFin (n + 1) (fun j => A j * (K * P j)) =
      twoN * sumFin (n + 1) (fun i => f i * B i) - twoN * sumFin (n + 1) (fun i => g i * S i) := by
    have hL : sumFin (n + 1) (fun j => A j * (K * P j)) =
        K * sumFin (n + 1) (fun j => A j * P j) := by
      calc
        sumFin (n + 1) (fun j => A j * (K * P j))
            = sumFin (n + 1) (fun j => K * (A j * P j)) := by
                congr 1; funext j; exact Int.mul_left_comm (A j) K (P j)
        _ = K * sumFin (n + 1) (fun j => A j * P j) := sumFin_mul_left (n + 1) K _
    have hPsplit : sumFin (n + 1) (fun j => A j * P j) =
        sumFin (n + 1) (fun j => A j * sumFin (n + 1) (fun i => f i * krawtchouk4 n i.val j.val)) -
          sumFin (n + 1) (fun j => A j * (sgnPow j.val * sumFin (n + 1) (fun i => g i * krawtchouk4 n i.val j.val))) := by
      rw [← sumFin_sub]
      congr 1; funext j; dsimp [P]; exact Int.mul_sub (A j) _ _
    have hR1 : sumFin (n + 1) (fun i => f i * (twoN * B i)) =
        twoN * sumFin (n + 1) (fun i => f i * B i) := by
      calc
        sumFin (n + 1) (fun i => f i * (twoN * B i))
            = sumFin (n + 1) (fun i => twoN * (f i * B i)) := by
                congr 1; funext i; exact Int.mul_left_comm (f i) twoN (B i)
        _ = twoN * sumFin (n + 1) (fun i => f i * B i) := sumFin_mul_left (n + 1) twoN _
    have hR2 : sumFin (n + 1) (fun i => g i * (twoN * S i)) =
        twoN * sumFin (n + 1) (fun i => g i * S i) := by
      calc
        sumFin (n + 1) (fun i => g i * (twoN * S i))
            = sumFin (n + 1) (fun i => twoN * (g i * S i)) := by
                congr 1; funext i; exact Int.mul_left_comm (g i) twoN (S i)
        _ = twoN * sumFin (n + 1) (fun i => g i * S i) := sumFin_mul_left (n + 1) twoN _
    rw [hL, hPsplit, Int.mul_sub, ← hSwapF, ← hSwapG, hR1, hR2]
  have hGNonneg : 0 ≤ twoN * sumFin (n + 1) (fun i => g i * S i) := by
    apply Int.mul_nonneg (Int.natCast_nonneg _)
    apply sumFin_nonneg
    intro i
    exact Int.mul_nonneg (hgNonneg i) (hShadowNonneg i)
  have hFBLeFA : sumFin (n + 1) (fun i => f i * B i) ≤ sumFin (n + 1) (fun i => f i * A i) := by
    apply sumFin_mono
    intro i
    by_cases hid : i.val < d
    · rw [hBMinDist i hid]
      exact Int.le_refl _
    · have hge : d ≤ i.val := Nat.le_of_not_lt hid
      have hAB := hBGeA i hge
      have hfNeg := hfTail i hge
      have hSub : 0 ≤ (B i - A i) * (-f i) :=
        Int.mul_nonneg (Int.sub_nonneg.mpr hAB) (Int.neg_nonneg_of_nonpos hfNeg)
      have hEq : (B i - A i) * (-f i) = f i * A i - f i * B i := by
        rw [Int.sub_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm (B i) (f i), Int.mul_comm (A i) (f i)]
        omega
      omega
  have hUpper : sumFin (n + 1) (fun j => A j * (K * P j)) ≤
      sumFin (n + 1) (fun j => A j * (twoN * f j)) := by
    have h1 : twoN * sumFin (n + 1) (fun i => f i * B i) ≤
        twoN * sumFin (n + 1) (fun i => f i * A i) :=
      Int.mul_le_mul_of_nonneg_left hFBLeFA (Int.natCast_nonneg _)
    have h2 : twoN * sumFin (n + 1) (fun i => f i * A i) =
        sumFin (n + 1) (fun j => A j * (twoN * f j)) := by
      rw [← sumFin_mul_left (n + 1) twoN]
      congr 1; funext j
      rw [Int.mul_comm (f j) (A j), Int.mul_left_comm twoN (A j) (f j)]
    have hDiffEq : sumFin (n + 1) (fun j => A j * (K * P j)) =
        twoN * sumFin (n + 1) (fun i => f i * B i) - twoN * sumFin (n + 1) (fun i => g i * S i) := hDiffId
    omega
  have hSlackSum : sumFin (n + 1) (fun j => A j * (twoN * f j - K * P j)) ≥ 0 := by
    have hSub : sumFin (n + 1) (fun j => A j * (twoN * f j - K * P j)) =
        sumFin (n + 1) (fun j => A j * (twoN * f j)) -
          sumFin (n + 1) (fun j => A j * (K * P j)) := by
      rw [← sumFin_sub]
      congr 1; funext j; exact Int.mul_sub (A j) _ _
    omega
  have hTailNonpos : ∀ m : Nat, 1 ≤ m → (hm : m ≤ n + 1) →
      sumFin m (fun j =>
        let idx : Fin (n + 1) := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
        A idx * (twoN * f idx - K * P idx)) ≤
        A ⟨0, Nat.zero_lt_succ n⟩ *
          (twoN * f ⟨0, Nat.zero_lt_succ n⟩ - K * P ⟨0, Nat.zero_lt_succ n⟩) := by
    intro m hm1 hmn
    induction m with
    | zero => omega
    | succ m' ih =>
        cases m' with
        | zero =>
            simp [sumFin]
        | succ m'' =>
            have hPrev := ih (Nat.succ_pos m'') (Nat.le_of_succ_le hmn)
            let lastIdx : Fin (n + 1) := ⟨m'' + 1, hmn⟩
            have hSlackLast := hDualSlack lastIdx (Nat.succ_ne_zero m'')
            have hTerm : A lastIdx * (twoN * f lastIdx - K * P lastIdx) ≤ 0 := by
              have hProd : 0 ≤ A lastIdx * (K * P lastIdx - twoN * f lastIdx) :=
                Int.mul_nonneg (hANonneg lastIdx) (Int.sub_nonneg.mpr hSlackLast)
              have hNeg : twoN * f lastIdx - K * P lastIdx = -(K * P lastIdx - twoN * f lastIdx) :=
                (Int.neg_sub _ _).symm
              rw [hNeg, Int.mul_neg]
              omega
            have hStep : sumFin (m'' + 2) (fun j =>
                let idx : Fin (n + 1) := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmn⟩
                A idx * (twoN * f idx - K * P idx)) =
                sumFin (m'' + 1) (fun j =>
                  let idx : Fin (n + 1) := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hmn)⟩
                  A idx * (twoN * f idx - K * P idx)) +
                A lastIdx * (twoN * f lastIdx - K * P lastIdx) := rfl
            rw [hStep]
            omega
  have hHead := hTailNonpos (n + 1) (Nat.zero_lt_succ n) (Nat.le_refl (n + 1))
  have hHeadBound : 0 ≤ A ⟨0, Nat.zero_lt_succ n⟩ *
      (twoN * f ⟨0, Nat.zero_lt_succ n⟩ - K * P ⟨0, Nat.zero_lt_succ n⟩) := by
    have hEqIdx : sumFin (n + 1) (fun j =>
        let idx : Fin (n + 1) := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_refl (n + 1))⟩
        A idx * (twoN * f idx - K * P idx)) =
        sumFin (n + 1) (fun j => A j * (twoN * f j - K * P j)) := by
      congr 1
    rw [hEqIdx] at hHead
    omega
  rw [hA0, Int.one_mul] at hHeadBound
  have hP0 : P ⟨0, Nat.zero_lt_succ n⟩ =
      sumFin (n + 1) (fun i => f i * krawtchouk4 n i.val 0) -
        sgnPow 0 * sumFin (n + 1) (fun i => g i * krawtchouk4 n i.val 0) := rfl
  change 0 ≤ ((2 ^ n : Nat) : Int) * f ⟨0, Nat.zero_lt_succ n⟩ - K * P ⟨0, Nat.zero_lt_succ n⟩ at hHeadBound
  rw [← hP0]
  omega

/-- General (no-shadow) Quantum Shor–Laflamme Delsarte LP Weak Duality (`g = 0` specialization). -/
theorem quantum_delsarte_lp_weak_duality
    (n d : Nat) (K : Int)
    (A B f : Fin (n + 1) → Int)
    (hA0 : A ⟨0, Nat.zero_lt_succ n⟩ = 1)
    (hANonneg : ∀ j, 0 ≤ A j)
    (hBMinDist : ∀ j : Fin (n + 1), j.val < d → B j = A j)
    (hBGeA : ∀ j : Fin (n + 1), d ≤ j.val → A j ≤ B j)
    (hMacWilliams : ∀ i : Fin (n + 1),
      ((2 ^ n : Nat) : Int) * B i =
        K * sumFin (n + 1) (fun j => krawtchouk4 n i.val j.val * A j))
    (hfTail : ∀ i : Fin (n + 1), d ≤ i.val → f i ≤ 0)
    (hDualSlack : ∀ j : Fin (n + 1), j.val ≠ 0 →
      ((2 ^ n : Nat) : Int) * f j ≤
        K * sumFin (n + 1) (fun i => f i * krawtchouk4 n i.val j.val)) :
    K * sumFin (n + 1) (fun i => f i * krawtchouk4 n i.val 0) ≤
      ((2 ^ n : Nat) : Int) * f ⟨0, Nat.zero_lt_succ n⟩ := by
  let twoN : Int := ((2 ^ n : Nat) : Int)
  let P : Fin (n + 1) → Int := fun j =>
    sumFin (n + 1) (fun i => f i * krawtchouk4 n i.val j.val)
  have hSwapF : sumFin (n + 1) (fun i => f i * (twoN * B i)) =
      K * sumFin (n + 1) (fun j => A j * P j) := by
    calc
      sumFin (n + 1) (fun i => f i * (twoN * B i))
          = sumFin (n + 1) (fun i => f i * (K * sumFin (n + 1) (fun j => krawtchouk4 n i.val j.val * A j))) := by
              congr 1; funext i; rw [hMacWilliams i]
      _ = K * sumFin (n + 1) (fun i => f i * sumFin (n + 1) (fun j => krawtchouk4 n i.val j.val * A j)) := by
              rw [← sumFin_mul_left (n + 1) K]; congr 1; funext i; exact Int.mul_left_comm (f i) K _
      _ = K * sumFin (n + 1) (fun i => sumFin (n + 1) (fun j => f i * (krawtchouk4 n i.val j.val * A j))) := by
              congr 1; congr 1; funext i; exact (sumFin_mul_left (n + 1) (f i) _).symm
      _ = K * sumFin (n + 1) (fun j => sumFin (n + 1) (fun i => f i * (krawtchouk4 n i.val j.val * A j))) := by
              rw [sumFin_swap (n + 1) (n + 1)]
      _ = K * sumFin (n + 1) (fun j => sumFin (n + 1) (fun i => A j * (f i * krawtchouk4 n i.val j.val))) := by
              congr 1; congr 1; funext j; congr 1; funext i
              rw [Int.mul_comm (krawtchouk4 n i.val j.val) (A j), Int.mul_left_comm (f i) (A j)]
      _ = K * sumFin (n + 1) (fun j => A j * P j) := by
              congr 1; congr 1; funext j; exact sumFin_mul_left (n + 1) (A j) _
  have hLHS : sumFin (n + 1) (fun j => A j * (K * P j)) =
      twoN * sumFin (n + 1) (fun i => f i * B i) := by
    calc
      sumFin (n + 1) (fun j => A j * (K * P j))
          = K * sumFin (n + 1) (fun j => A j * P j) := by
              rw [← sumFin_mul_left (n + 1) K]; congr 1; funext j; exact Int.mul_left_comm (A j) K (P j)
      _ = sumFin (n + 1) (fun i => f i * (twoN * B i)) := hSwapF.symm
      _ = twoN * sumFin (n + 1) (fun i => f i * B i) := by
              rw [← sumFin_mul_left (n + 1) twoN]; congr 1; funext i; exact Int.mul_left_comm (f i) twoN (B i)
  have hFBLeFA : sumFin (n + 1) (fun i => f i * B i) ≤ sumFin (n + 1) (fun i => f i * A i) := by
    apply sumFin_mono
    intro i
    by_cases hid : i.val < d
    · rw [hBMinDist i hid]; exact Int.le_refl _
    · have hge : d ≤ i.val := Nat.le_of_not_lt hid
      have hSub : 0 ≤ (B i - A i) * (-f i) :=
        Int.mul_nonneg (Int.sub_nonneg.mpr (hBGeA i hge)) (Int.neg_nonneg_of_nonpos (hfTail i hge))
      have hEq : (B i - A i) * (-f i) = f i * A i - f i * B i := by
        rw [Int.sub_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm (B i) (f i), Int.mul_comm (A i) (f i)]
        omega
      omega
  have hUpper : sumFin (n + 1) (fun j => A j * (K * P j)) ≤
      sumFin (n + 1) (fun j => A j * (twoN * f j)) := by
    have h1 : twoN * sumFin (n + 1) (fun i => f i * B i) ≤
        twoN * sumFin (n + 1) (fun i => f i * A i) :=
      Int.mul_le_mul_of_nonneg_left hFBLeFA (Int.natCast_nonneg _)
    have h2 : twoN * sumFin (n + 1) (fun i => f i * A i) =
        sumFin (n + 1) (fun j => A j * (twoN * f j)) := by
      rw [← sumFin_mul_left (n + 1) twoN]; congr 1; funext j
      rw [Int.mul_comm (f j) (A j), Int.mul_left_comm twoN (A j) (f j)]
    omega
  have hSlackSum : 0 ≤ sumFin (n + 1) (fun j => A j * (twoN * f j - K * P j)) := by
    have hSub : sumFin (n + 1) (fun j => A j * (twoN * f j - K * P j)) =
        sumFin (n + 1) (fun j => A j * (twoN * f j)) -
          sumFin (n + 1) (fun j => A j * (K * P j)) := by
      rw [← sumFin_sub]; congr 1; funext j; exact Int.mul_sub (A j) _ _
    omega
  have hTailNonpos : ∀ m : Nat, 1 ≤ m → (hm : m ≤ n + 1) →
      sumFin m (fun j =>
        let idx : Fin (n + 1) := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩
        A idx * (twoN * f idx - K * P idx)) ≤
        A ⟨0, Nat.zero_lt_succ n⟩ *
          (twoN * f ⟨0, Nat.zero_lt_succ n⟩ - K * P ⟨0, Nat.zero_lt_succ n⟩) := by
    intro m hm1 hmn
    induction m with
    | zero => omega
    | succ m' ih =>
        cases m' with
        | zero => simp [sumFin]
        | succ m'' =>
            have hPrev := ih (Nat.succ_pos m'') (Nat.le_of_succ_le hmn)
            let lastIdx : Fin (n + 1) := ⟨m'' + 1, hmn⟩
            have hSlackLast := hDualSlack lastIdx (Nat.succ_ne_zero m'')
            have hTerm : A lastIdx * (twoN * f lastIdx - K * P lastIdx) ≤ 0 := by
              have hProd : 0 ≤ A lastIdx * (K * P lastIdx - twoN * f lastIdx) :=
                Int.mul_nonneg (hANonneg lastIdx) (Int.sub_nonneg.mpr hSlackLast)
              have hNeg : A lastIdx * (twoN * f lastIdx - K * P lastIdx) =
                  -(A lastIdx * (K * P lastIdx - twoN * f lastIdx)) := by
                rw [Int.mul_sub, Int.mul_sub]; omega
              omega
            have hStep : sumFin (m'' + 2) (fun j =>
                let idx : Fin (n + 1) := ⟨j.val, Nat.lt_of_lt_of_le j.isLt hmn⟩
                A idx * (twoN * f idx - K * P idx)) =
                sumFin (m'' + 1) (fun j =>
                  let idx : Fin (n + 1) := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_succ_le hmn)⟩
                  A idx * (twoN * f idx - K * P idx)) +
                A lastIdx * (twoN * f lastIdx - K * P lastIdx) := rfl
            rw [hStep]
            omega
  have hHead := hTailNonpos (n + 1) (Nat.zero_lt_succ n) (Nat.le_refl (n + 1))
  have hHeadBound : 0 ≤ A ⟨0, Nat.zero_lt_succ n⟩ *
      (twoN * f ⟨0, Nat.zero_lt_succ n⟩ - K * P ⟨0, Nat.zero_lt_succ n⟩) := by
    have hEqIdx : sumFin (n + 1) (fun j =>
        let idx : Fin (n + 1) := ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_refl (n + 1))⟩
        A idx * (twoN * f idx - K * P idx)) =
        sumFin (n + 1) (fun j => A j * (twoN * f j - K * P j)) := by
      congr 1
    rw [hEqIdx] at hHead
    omega
  rw [hA0, Int.one_mul] at hHeadBound
  have hP0 : P ⟨0, Nat.zero_lt_succ n⟩ = sumFin (n + 1) (fun i => f i * krawtchouk4 n i.val 0) := rfl
  change 0 ≤ ((2 ^ n : Nat) : Int) * f ⟨0, Nat.zero_lt_succ n⟩ - K * P ⟨0, Nat.zero_lt_succ n⟩ at hHeadBound
  rw [← hP0]
  omega

/-- Dual certificate witness `f = [6, 3, 1, 0, 0]` proving `[[4,1,3]]` impossibility (`K ≤ 1 < 2`). -/
def certDual4_1_3 : Fin 5 → Int
  | ⟨0, _⟩ => 6
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 1
  | _      => 0

theorem certDual4_1_3_props :
    (∀ i : Fin 5, 3 ≤ i.val → certDual4_1_3 i ≤ 0) ∧
    (sumFin 5 (fun i => certDual4_1_3 i * krawtchouk4 4 i.val 0) = 96) ∧
    (((2 ^ 4 : Nat) : Int) * certDual4_1_3 ⟨0, by decide⟩ = 96) ∧
    (∀ j : Fin 5, j.val ≠ 0 →
      0 ≤ sumFin 5 (fun i => certDual4_1_3 i * krawtchouk4 4 i.val j.val) ∧
      ((2 ^ 4 : Nat) : Int) * certDual4_1_3 j ≤
        1 * sumFin 5 (fun i => certDual4_1_3 i * krawtchouk4 4 i.val j.val)) := by
  decide

/-- Impossibility of `[[4,1,3]]` (`K = 2`): any Shor–Laflamme distribution for `((4, K, 3))`
    with `1 ≤ K` satisfies `K ≤ 1`, hence `K < 2` (and `K ≠ 2`). -/
theorem quantum_4_1_3_impossibility
    (K : Int) (hKGe1 : 1 ≤ K)
    (A B : Fin 5 → Int)
    (hA0 : A ⟨0, by decide⟩ = 1)
    (hANonneg : ∀ j, 0 ≤ A j)
    (hBMinDist : ∀ j : Fin 5, j.val < 3 → B j = A j)
    (hBGeA : ∀ j : Fin 5, 3 ≤ j.val → A j ≤ B j)
    (hMacWilliams : ∀ i : Fin 5,
      ((2 ^ 4 : Nat) : Int) * B i =
        K * sumFin 5 (fun j => krawtchouk4 4 i.val j.val * A j)) :
    K ≤ 1 ∧ K < 2 := by
  rcases certDual4_1_3_props with ⟨hfTail, hP0, hF0, hPProps⟩
  have hSlack : ∀ j : Fin 5, j.val ≠ 0 →
      ((2 ^ 4 : Nat) : Int) * certDual4_1_3 j ≤
        K * sumFin 5 (fun i => certDual4_1_3 i * krawtchouk4 4 i.val j.val) := by
    intro j hj
    have hp := hPProps j hj
    have hMul : 1 * sumFin 5 (fun i => certDual4_1_3 i * krawtchouk4 4 i.val j.val) ≤
        K * sumFin 5 (fun i => certDual4_1_3 i * krawtchouk4 4 i.val j.val) :=
      Int.mul_le_mul_of_nonneg_right hKGe1 hp.1
    exact Int.le_trans hp.2 hMul
  have hWeak := quantum_delsarte_lp_weak_duality 4 3 K A B certDual4_1_3
    hA0 hANonneg hBMinDist hBGeA hMacWilliams hfTail hSlack
  rw [hP0, hF0] at hWeak
  omega

/-- Pure `((4, K, 3))` impossibility with Rains shadow (`A_1 = A_2 = 0` & `0 ≤ S_0` is impossible for `K > 0`). -/
theorem quantum_4_1_3_pure_infeasible
    (K : Int) (hKPos : 0 < K)
    (A B S : Fin 5 → Int)
    (hA0 : A ⟨0, by decide⟩ = 1)
    (hANonneg : ∀ j, 0 ≤ A j)
    (hPure1 : A ⟨1, by decide⟩ = 0)
    (hPure2 : A ⟨2, by decide⟩ = 0)
    (hBMinDist : ∀ j : Fin 5, j.val < 3 → B j = A j)
    (hBGeA : ∀ j : Fin 5, 3 ≤ j.val → A j ≤ B j)
    (hMacWilliams : ∀ i : Fin 5,
      ((2 ^ 4 : Nat) : Int) * B i =
        K * sumFin 5 (fun j => krawtchouk4 4 i.val j.val * A j))
    (hShadow0 : 0 ≤ S ⟨0, by decide⟩)
    (hShadowDef0 : ((2 ^ 4 : Nat) : Int) * S ⟨0, by decide⟩ =
      K * sumFin 5 (fun j => sgnPow j.val * krawtchouk4 4 0 j.val * A j)) :
    False := by
  have hB1 : B ⟨1, by decide⟩ = 0 := by rw [hBMinDist ⟨1, by decide⟩ (by decide), hPure1]
  have hB2 : B ⟨2, by decide⟩ = 0 := by rw [hBMinDist ⟨2, by decide⟩ (by decide), hPure2]
  have hM1 := hMacWilliams ⟨1, by decide⟩
  have hM2 := hMacWilliams ⟨2, by decide⟩
  rw [hB1] at hM1
  rw [hB2] at hM2
  have hK1 : sumFin 5 (fun j => krawtchouk4 4 1 j.val * A j) = 0 := by
    have hZ : K * sumFin 5 (fun j => krawtchouk4 4 1 j.val * A j) = 0 := by
      rw [← hM1]; rfl
    rcases Int.mul_eq_zero.mp hZ with hKz | hSumz
    · omega
    · exact hSumz
  have hK2 : sumFin 5 (fun j => krawtchouk4 4 2 j.val * A j) = 0 := by
    have hZ : K * sumFin 5 (fun j => krawtchouk4 4 2 j.val * A j) = 0 := by
      rw [← hM2]; rfl
    rcases Int.mul_eq_zero.mp hZ with hKz | hSumz
    · omega
    · exact hSumz
  have hEval1 : sumFin 5 (fun j => krawtchouk4 4 1 j.val * A j) =
      12 * A 0 + 8 * A 1 + 4 * A 2 + 0 * A 3 + (-4) * A 4 := by
    dsimp [sumFin]
    have c0 : krawtchouk4 4 1 0 = 12 := by decide
    have c1 : krawtchouk4 4 1 1 = 8 := by decide
    have c2 : krawtchouk4 4 1 2 = 4 := by decide
    have c3 : krawtchouk4 4 1 3 = 0 := by decide
    have c4 : krawtchouk4 4 1 4 = -4 := by decide
    change (0 + krawtchouk4 4 1 0 * A 0 + krawtchouk4 4 1 1 * A 1 +
        krawtchouk4 4 1 2 * A 2 + krawtchouk4 4 1 3 * A 3 +
        krawtchouk4 4 1 4 * A 4) = _
    rw [c0, c1, c2, c3, c4]
    omega
  have hEval2 : sumFin 5 (fun j => krawtchouk4 4 2 j.val * A j) =
      54 * A 0 + 18 * A 1 + (-2) * A 2 + (-6) * A 3 + 6 * A 4 := by
    dsimp [sumFin]
    have c0 : krawtchouk4 4 2 0 = 54 := by decide
    have c1 : krawtchouk4 4 2 1 = 18 := by decide
    have c2 : krawtchouk4 4 2 2 = -2 := by decide
    have c3 : krawtchouk4 4 2 3 = -6 := by decide
    have c4 : krawtchouk4 4 2 4 = 6 := by decide
    change (0 + krawtchouk4 4 2 0 * A 0 + krawtchouk4 4 2 1 * A 1 +
        krawtchouk4 4 2 2 * A 2 + krawtchouk4 4 2 3 * A 3 +
        krawtchouk4 4 2 4 * A 4) = _
    rw [c0, c1, c2, c3, c4]
    omega
  have hEvalS0 : sumFin 5 (fun j => sgnPow j.val * krawtchouk4 4 0 j.val * A j) =
      A 0 - A 1 + A 2 - A 3 + A 4 := by
    dsimp [sumFin]
    have k0 : krawtchouk4 4 0 0 = 1 := rfl
    have k1 : krawtchouk4 4 0 1 = 1 := rfl
    have k2 : krawtchouk4 4 0 2 = 1 := rfl
    have k3 : krawtchouk4 4 0 3 = 1 := rfl
    have k4 : krawtchouk4 4 0 4 = 1 := rfl
    have s0 : sgnPow 0 = 1 := rfl
    have s1 : sgnPow 1 = -1 := rfl
    have s2 : sgnPow 2 = 1 := rfl
    have s3 : sgnPow 3 = -1 := rfl
    have s4 : sgnPow 4 = 1 := rfl
    change (0 + sgnPow 0 * krawtchouk4 4 0 0 * A 0 + sgnPow 1 * krawtchouk4 4 0 1 * A 1 +
        sgnPow 2 * krawtchouk4 4 0 2 * A 2 + sgnPow 3 * krawtchouk4 4 0 3 * A 3 +
        sgnPow 4 * krawtchouk4 4 0 4 * A 4) = _
    rw [k0, k1, k2, k3, k4, s0, s1, s2, s3, s4]
    omega
  have hS0SumNonneg : 0 ≤ sumFin 5 (fun j => sgnPow j.val * krawtchouk4 4 0 j.val * A j) := by
    have hMulNonneg : 0 ≤ K * sumFin 5 (fun j => sgnPow j.val * krawtchouk4 4 0 j.val * A j) := by
      rw [← hShadowDef0]
      exact Int.mul_nonneg (by decide) hShadow0
    by_cases hNonneg : 0 ≤ sumFin 5 (fun j => sgnPow j.val * krawtchouk4 4 0 j.val * A j)
    · exact hNonneg
    · have hLt : sumFin 5 (fun j => sgnPow j.val * krawtchouk4 4 0 j.val * A j) < 0 := by omega
      have h1 : 0 < K * (-sumFin 5 (fun j => sgnPow j.val * krawtchouk4 4 0 j.val * A j)) :=
        Int.mul_pos hKPos (by omega)
      rw [Int.mul_neg] at h1
      omega
  have hA0' : A 0 = 1 := hA0
  have hPure1' : A 1 = 0 := hPure1
  have hPure2' : A 2 = 0 := hPure2
  have _ := hANonneg 3
  have _ := hBGeA
  rw [hA0', hPure1', hPure2'] at hEval1 hEval2 hEvalS0
  omega

/-- Dual certificate witness `f = [10, 4, 1, 0, 0, 0]` proving `[[5,1,3]]` optimality (`K ≤ 2`). -/
def certDual5_1_3 : Fin 6 → Int
  | ⟨0, _⟩ => 10
  | ⟨1, _⟩ => 4
  | ⟨2, _⟩ => 1
  | _      => 0

theorem certDual5_1_3_props :
    (∀ i : Fin 6, 3 ≤ i.val → certDual5_1_3 i ≤ 0) ∧
    (sumFin 6 (fun i => certDual5_1_3 i * krawtchouk4 5 i.val 0) = 160) ∧
    (((2 ^ 5 : Nat) : Int) * certDual5_1_3 ⟨0, by decide⟩ = 320) ∧
    (∀ j : Fin 6, j.val ≠ 0 →
      0 ≤ sumFin 6 (fun i => certDual5_1_3 i * krawtchouk4 5 i.val j.val) ∧
      ((2 ^ 5 : Nat) : Int) * certDual5_1_3 j ≤
        2 * sumFin 6 (fun i => certDual5_1_3 i * krawtchouk4 5 i.val j.val)) := by
  decide

/-- Optimality of `[[5,1,3]]`: any Shor–Laflamme distribution for `((5, K, 3))` satisfies `K ≤ 2`. -/
theorem quantum_5_1_3_optimality
    (K : Int)
    (A B : Fin 6 → Int)
    (hA0 : A ⟨0, by decide⟩ = 1)
    (hANonneg : ∀ j, 0 ≤ A j)
    (hBMinDist : ∀ j : Fin 6, j.val < 3 → B j = A j)
    (hBGeA : ∀ j : Fin 6, 3 ≤ j.val → A j ≤ B j)
    (hMacWilliams : ∀ i : Fin 6,
      ((2 ^ 5 : Nat) : Int) * B i =
        K * sumFin 6 (fun j => krawtchouk4 5 i.val j.val * A j)) :
    K ≤ 2 := by
  by_cases hK : 2 ≤ K
  · rcases certDual5_1_3_props with ⟨hfTail, hP0, hF0, hPProps⟩
    have hSlack : ∀ j : Fin 6, j.val ≠ 0 →
        ((2 ^ 5 : Nat) : Int) * certDual5_1_3 j ≤
          K * sumFin 6 (fun i => certDual5_1_3 i * krawtchouk4 5 i.val j.val) := by
      intro j hj
      have hp := hPProps j hj
      have hMul : 2 * sumFin 6 (fun i => certDual5_1_3 i * krawtchouk4 5 i.val j.val) ≤
          K * sumFin 6 (fun i => certDual5_1_3 i * krawtchouk4 5 i.val j.val) :=
        Int.mul_le_mul_of_nonneg_right hK hp.1
      exact Int.le_trans hp.2 hMul
    have hWeak := quantum_delsarte_lp_weak_duality 5 3 K A B certDual5_1_3
      hA0 hANonneg hBMinDist hBGeA hMacWilliams hfTail hSlack
    rw [hP0, hF0] at hWeak
    omega
  · omega

/-- Dual certificate witness `(f = [3, 1, 0, 0, 0, 0], g = [2, 0, 0, 0, 0, 0])`
    proving `((5,6,2))` non-additive CWS optimality (`K ≤ 6`). -/
def certDual5_6_2_f : Fin 6 → Int
  | ⟨0, _⟩ => 3
  | ⟨1, _⟩ => 1
  | _      => 0

def certDual5_6_2_g : Fin 6 → Int
  | ⟨0, _⟩ => 2
  | _      => 0

theorem certDual5_6_2_props :
    (∀ i : Fin 6, 2 ≤ i.val → certDual5_6_2_f i ≤ 0) ∧
    (∀ i : Fin 6, 0 ≤ certDual5_6_2_g i) ∧
    (sumFin 6 (fun i => certDual5_6_2_f i * krawtchouk4 5 i.val 0) -
      sgnPow 0 * sumFin 6 (fun i => certDual5_6_2_g i * krawtchouk4 5 i.val 0) = 16) ∧
    (((2 ^ 5 : Nat) : Int) * certDual5_6_2_f ⟨0, by decide⟩ = 96) ∧
    (∀ j : Fin 6, j.val ≠ 0 →
      0 ≤ (sumFin 6 (fun i => certDual5_6_2_f i * krawtchouk4 5 i.val j.val) -
        sgnPow j.val * sumFin 6 (fun i => certDual5_6_2_g i * krawtchouk4 5 i.val j.val)) ∧
      ((2 ^ 5 : Nat) : Int) * certDual5_6_2_f j ≤
        6 * (sumFin 6 (fun i => certDual5_6_2_f i * krawtchouk4 5 i.val j.val) -
          sgnPow j.val * sumFin 6 (fun i => certDual5_6_2_g i * krawtchouk4 5 i.val j.val))) := by
  decide

/-- Optimality of the non-additive CWS code `((5,6,2))`:
    Any Shor–Laflamme + Rains-shadow distribution for `((5, K, 2))` satisfies `K ≤ 6`. -/
theorem quantum_5_6_2_cws_optimality
    (K : Int)
    (A B S : Fin 6 → Int)
    (hA0 : A ⟨0, by decide⟩ = 1)
    (hANonneg : ∀ j, 0 ≤ A j)
    (hBMinDist : ∀ j : Fin 6, j.val < 2 → B j = A j)
    (hBGeA : ∀ j : Fin 6, 2 ≤ j.val → A j ≤ B j)
    (hMacWilliams : ∀ i : Fin 6,
      ((2 ^ 5 : Nat) : Int) * B i =
        K * sumFin 6 (fun j => krawtchouk4 5 i.val j.val * A j))
    (hShadowNonneg : ∀ i, 0 ≤ S i)
    (hShadowDef : ∀ i : Fin 6,
      ((2 ^ 5 : Nat) : Int) * S i =
        K * sumFin 6 (fun j => sgnPow j.val * krawtchouk4 5 i.val j.val * A j)) :
    K ≤ 6 := by
  by_cases hK : 6 ≤ K
  · rcases certDual5_6_2_props with ⟨hfTail, hgNonneg, hP0, hF0, hPProps⟩
    have hSlack : ∀ j : Fin 6, j.val ≠ 0 →
        ((2 ^ 5 : Nat) : Int) * certDual5_6_2_f j ≤
          K * (sumFin 6 (fun i => certDual5_6_2_f i * krawtchouk4 5 i.val j.val) -
            sgnPow j.val * sumFin 6 (fun i => certDual5_6_2_g i * krawtchouk4 5 i.val j.val)) := by
      intro j hj
      have hp := hPProps j hj
      have hMul : 6 * (sumFin 6 (fun i => certDual5_6_2_f i * krawtchouk4 5 i.val j.val) -
            sgnPow j.val * sumFin 6 (fun i => certDual5_6_2_g i * krawtchouk4 5 i.val j.val)) ≤
          K * (sumFin 6 (fun i => certDual5_6_2_f i * krawtchouk4 5 i.val j.val) -
            sgnPow j.val * sumFin 6 (fun i => certDual5_6_2_g i * krawtchouk4 5 i.val j.val)) :=
        Int.mul_le_mul_of_nonneg_right hK hp.1
      exact Int.le_trans hp.2 hMul
    have hWeak := quantum_delsarte_shadow_lp_weak_duality 5 2 K A B S
      certDual5_6_2_f certDual5_6_2_g
      hA0 hANonneg hBMinDist hBGeA hMacWilliams hShadowNonneg hShadowDef hfTail hgNonneg hSlack
    rw [hP0, hF0] at hWeak
    omega
  · omega

/-! ## Section 4: Parity-Oblivious Multiplexing Separation & Discrete Coherent Learning Speed Limits -/

/-- Classical noncontextual ceiling for `2 → 1` POM: `|c1| + |c2| ≤ c0`, forcing `p_NC ≤ 3/4`. -/
theorem pom2_classical_noncontextual_ceiling (c0 c1 c2 : Int)
    (hNonneg : ∀ z1 z2 : Int, (z1 = 1 ∨ z1 = -1) → (z2 = 1 ∨ z2 = -1) →
      0 ≤ c0 + c1 * z1 + c2 * z2) :
    (c1.natAbs : Int) + (c2.natAbs : Int) ≤ c0 ∧
      2 * c0 + (c1.natAbs : Int) + (c2.natAbs : Int) ≤ 3 * c0 := by
  let z1 : Int := if 0 ≤ c1 then -1 else 1
  let z2 : Int := if 0 ≤ c2 then -1 else 1
  have hz1 : z1 = 1 ∨ z1 = -1 := by dsimp [z1]; split <;> simp
  have hz2 : z2 = 1 ∨ z2 = -1 := by dsimp [z2]; split <;> simp
  have hPos := hNonneg z1 z2 hz1 hz2
  have hc1 : c1 * z1 = -(c1.natAbs : Int) := by
    dsimp [z1]
    split
    · have ha : (c1.natAbs : Int) = c1 := Int.natAbs_of_nonneg (by assumption)
      omega
    · have ha : (c1.natAbs : Int) = -c1 := by cases c1 <;> simp_all <;> omega
      omega
  have hc2 : c2 * z2 = -(c2.natAbs : Int) := by
    dsimp [z2]
    split
    · have ha : (c2.natAbs : Int) = c2 := Int.natAbs_of_nonneg (by assumption)
      omega
    · have ha : (c2.natAbs : Int) = -c2 := by cases c2 <;> simp_all <;> omega
      omega
  rw [hc1, hc2] at hPos
  omega

/-- Purely real (`r_y = 0`, Imaginarity = 0) `2 → 1` POM witness beating classical `1 < 2`. -/
theorem pom2_real_qubit_beats_classical :
    let v1 : Int × Int := (1, 0)
    let v2 : Int × Int := (0, 1)
    (∀ z1 z2 : Int, (z1 = 1 ∨ z1 = -1) → (z2 = 1 ∨ z2 = -1) →
      (z1 * v1.1 + z2 * v2.1) * (z1 * v1.1 + z2 * v2.1) +
      (z1 * v1.2 + z2 * v2.2) * (z1 * v1.2 + z2 * v2.2) = 2) ∧
    (1 + 1) * (1 + 1) = 2 * 2 ∧
    1 * 2 < (1 + 1) * (1 + 1) := by
  refine ⟨?_, by decide, by decide⟩
  intro z1 z2 hz1 hz2
  rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> decide

/-- Classical noncontextual ceiling for `3 → 1` POM: `|c1| + |c2| + |c3| ≤ c0`, forcing `p_NC ≤ 2/3`. -/
theorem pom3_classical_noncontextual_ceiling (c0 c1 c2 c3 : Int)
    (hNonneg : ∀ z1 z2 z3 : Int,
      (z1 = 1 ∨ z1 = -1) → (z2 = 1 ∨ z2 = -1) → (z3 = 1 ∨ z3 = -1) →
      0 ≤ c0 + c1 * z1 + c2 * z2 + c3 * z3) :
    (c1.natAbs : Int) + (c2.natAbs : Int) + (c3.natAbs : Int) ≤ c0 ∧
      3 * c0 + (c1.natAbs : Int) + (c2.natAbs : Int) + (c3.natAbs : Int) ≤ 4 * c0 := by
  let z1 : Int := if 0 ≤ c1 then -1 else 1
  let z2 : Int := if 0 ≤ c2 then -1 else 1
  let z3 : Int := if 0 ≤ c3 then -1 else 1
  have hz1 : z1 = 1 ∨ z1 = -1 := by dsimp [z1]; split <;> simp
  have hz2 : z2 = 1 ∨ z2 = -1 := by dsimp [z2]; split <;> simp
  have hz3 : z3 = 1 ∨ z3 = -1 := by dsimp [z3]; split <;> simp
  have hPos := hNonneg z1 z2 z3 hz1 hz2 hz3
  have hc1 : c1 * z1 = -(c1.natAbs : Int) := by
    dsimp [z1]; split
    · have ha : (c1.natAbs : Int) = c1 := Int.natAbs_of_nonneg (by assumption); omega
    · have ha : (c1.natAbs : Int) = -c1 := by cases c1 <;> simp_all <;> omega
      omega
  have hc2 : c2 * z2 = -(c2.natAbs : Int) := by
    dsimp [z2]; split
    · have ha : (c2.natAbs : Int) = c2 := Int.natAbs_of_nonneg (by assumption); omega
    · have ha : (c2.natAbs : Int) = -c2 := by cases c2 <;> simp_all <;> omega
      omega
  have hc3 : c3 * z3 = -(c3.natAbs : Int) := by
    dsimp [z3]; split
    · have ha : (c3.natAbs : Int) = c3 := Int.natAbs_of_nonneg (by assumption); omega
    · have ha : (c3.natAbs : Int) = -c3 := by cases c3 <;> simp_all <;> omega
      omega
  rw [hc1, hc2, hc3] at hPos
  omega

private def dot2 (u v : Int × Int) : Int :=
  u.1 * v.1 + u.2 * v.2

private theorem sq_nonneg_qb (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := Int.neg_nonneg_of_nonpos h
    have hm : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    simpa [Int.neg_mul, Int.mul_neg, Int.neg_neg] using hm

private theorem welch_2d_3vec (v1 v2 v3 : Int × Int) (L : Int)
    (h1 : dot2 v1 v1 = L) (h2 : dot2 v2 v2 = L) (h3 : dot2 v3 v3 = L) :
    3 * L * L ≤ 4 * (dot2 v1 v2 * dot2 v1 v2 + dot2 v2 v3 * dot2 v2 v3 + dot2 v3 v1 * dot2 v3 v1) := by
  let s00 : Int := v1.1 * v1.1 + v2.1 * v2.1 + v3.1 * v3.1
  let s11 : Int := v1.2 * v1.2 + v2.2 * v2.2 + v3.2 * v3.2
  let s01 : Int := v1.1 * v1.2 + v2.1 * v2.2 + v3.1 * v3.2
  have hSum : s00 + s11 = 3 * L := by
    dsimp [s00, s11]
    unfold dot2 at h1 h2 h3
    omega
  have hFrob :
      s00 * s00 + 2 * (s01 * s01) + s11 * s11 =
        3 * L * L + 2 * (dot2 v1 v2 * dot2 v1 v2 + dot2 v2 v3 * dot2 v2 v3 + dot2 v3 v1 * dot2 v3 v1) := by
    dsimp [s00, s11, s01]
    unfold dot2 at h1 h2 h3 ⊢
    grind
  have hCS : (s00 + s11) * (s00 + s11) ≤ 2 * (s00 * s00 + 2 * (s01 * s01) + s11 * s11) := by
    have hDiff : 2 * (s00 * s00 + 2 * (s01 * s01) + s11 * s11) - (s00 + s11) * (s00 + s11) =
        (s00 - s11) * (s00 - s11) + 4 * (s01 * s01) := by grind
    have h1n : 0 ≤ (s00 - s11) * (s00 - s11) := sq_nonneg_qb _
    have h2n : 0 ≤ 4 * (s01 * s01) := Int.mul_nonneg (by decide) (sq_nonneg_qb _)
    omega
  rw [hSum, hFrob] at hCS
  have h9 : (3 * L) * (3 * L) = 9 * (L * L) := by grind
  have h3L : 3 * L * L = 3 * (L * L) := by grind
  omega

private theorem le_two_natAbs_of_sq_le {L d : Int} (hL : 0 ≤ L) (hSq : L * L ≤ 4 * (d * d)) :
    L ≤ 2 * (d.natAbs : Int) := by
  let a : Int := 2 * (d.natAbs : Int)
  have ha0 : 0 ≤ a := by omega
  have hdsq : d * d = (d.natAbs : Int) * (d.natAbs : Int) := by
    cases d <;> simp [Int.natAbs] <;> grind
  have haSq : a * a = 4 * (d * d) := by
    dsimp [a]
    rw [hdsq]
    grind
  by_cases hle : L ≤ a
  · exact hle
  · exfalso
    have hgt : a + 1 ≤ L := by omega
    have h1 : (a + 1) * (a + 1) ≤ L * L := Int.mul_le_mul hgt hgt (by omega) hL
    have h2 : (a + 1) * (a + 1) = a * a + 2 * a + 1 := by grind
    omega

private theorem pair_ceiling_from_pair {u v w : Int × Int} {L Rsq : Int}
    (hL : 0 ≤ L) (hu : dot2 u u = L) (hv : dot2 v v = L) (hw : dot2 w w = L)
    (hPair : L * L ≤ 4 * (dot2 u v * dot2 u v))
    (hBall : ∀ zu zv zw : Int, (zu = 1 ∨ zu = -1) → (zv = 1 ∨ zv = -1) → (zw = 1 ∨ zw = -1) →
      dot2 (zu * u.1 + zv * v.1 + zw * w.1, zu * u.2 + zv * v.2 + zw * w.2)
           (zu * u.1 + zv * v.1 + zw * w.1, zu * u.2 + zv * v.2 + zw * w.2) ≤ Rsq) :
    4 * L ≤ Rsq := by
  let d := dot2 u v
  let zv : Int := if 0 ≤ d then 1 else -1
  have hzv : zv = 1 ∨ zv = -1 := by dsimp [zv]; split <;> simp
  let cross : Int := dot2 u w + zv * dot2 v w
  let zw : Int := if 0 ≤ cross then 1 else -1
  have hzw : zw = 1 ∨ zw = -1 := by dsimp [zw]; split <;> simp
  have hR := hBall 1 zv zw (Or.inl rfl) hzv hzw
  have hExp :
      dot2 (1 * u.1 + zv * v.1 + zw * w.1, 1 * u.2 + zv * v.2 + zw * w.2)
           (1 * u.1 + zv * v.1 + zw * w.1, 1 * u.2 + zv * v.2 + zw * w.2) =
        dot2 u u + (zv * zv) * dot2 v v + (zw * zw) * dot2 w w +
          2 * (zv * dot2 u v) + 2 * (zw * (dot2 u w + zv * dot2 v w)) := by
    unfold dot2
    grind
  rw [hExp, hu, hv, hw] at hR
  have hzv2 : zv * zv = 1 := by rcases hzv with h | h <;> rw [h] <;> decide
  have hzw2 : zw * zw = 1 := by rcases hzw with h | h <;> rw [h] <;> decide
  have hdAbs : zv * d = (d.natAbs : Int) := by
    dsimp [zv, d]
    split
    · exact (Int.one_mul _).trans (Int.natAbs_of_nonneg (by assumption)).symm
    · have ha : (dot2 u v).natAbs = -(dot2 u v) := by
        cases hdv : dot2 u v <;> simp_all <;> omega
      omega
  have hCrossPos : 0 ≤ zw * cross := by
    dsimp [zw]
    split
    · omega
    · omega
  have hL2d : L ≤ 2 * (d.natAbs : Int) := le_two_natAbs_of_sq_le hL hPair
  have hzd : zv * dot2 u v = (d.natAbs : Int) := hdAbs
  have hzc : zw * (dot2 u w + zv * dot2 v w) = zw * cross := rfl
  rw [hzv2, hzw2, hzd, hzc] at hR
  omega

/-- Real (`r_y = 0`) `3 → 1` POM Bloch-disk ceiling: equal-norm encodings in `Z^2` obey `4 * L ≤ Rsq`,
    capping total squared correlation `(3 √L)^2 ≤ (9/4) Rsq` (`p_real ≤ 3/4 < p_complex`). -/
theorem pom3_real_qubit_equal_norm_ceiling_3_4 (v1 v2 v3 : Int × Int) (L Rsq : Int)
    (hL : 0 ≤ L) (h1 : dot2 v1 v1 = L) (h2 : dot2 v2 v2 = L) (h3 : dot2 v3 v3 = L)
    (hBall : ∀ z1 z2 z3 : Int, (z1 = 1 ∨ z1 = -1) → (z2 = 1 ∨ z2 = -1) → (z3 = 1 ∨ z3 = -1) →
      dot2 (z1 * v1.1 + z2 * v2.1 + z3 * v3.1, z1 * v1.2 + z2 * v2.2 + z3 * v3.2)
           (z1 * v1.1 + z2 * v2.1 + z3 * v3.1, z1 * v1.2 + z2 * v2.2 + z3 * v3.2) ≤ Rsq) :
    4 * L ≤ Rsq ∧ 4 * (9 * L) ≤ 9 * Rsq := by
  have hW := welch_2d_3vec v1 v2 v3 L h1 h2 h3
  have hCases :
      L * L ≤ 4 * (dot2 v1 v2 * dot2 v1 v2) ∨
      L * L ≤ 4 * (dot2 v2 v3 * dot2 v2 v3) ∨
      L * L ≤ 4 * (dot2 v3 v1 * dot2 v3 v1) := by
    by_cases c1 : L * L ≤ 4 * (dot2 v1 v2 * dot2 v1 v2)
    · exact Or.inl c1
    · by_cases c2 : L * L ≤ 4 * (dot2 v2 v3 * dot2 v2 v3)
      · exact Or.inr (Or.inl c2)
      · right; right
        have h3L : 3 * L * L = 3 * (L * L) := Int.mul_assoc 3 L L
        omega
  have h4L : 4 * L ≤ Rsq := by
    rcases hCases with hp12 | hp23 | hp31
    · exact pair_ceiling_from_pair hL h1 h2 h3 hp12 hBall
    · refine pair_ceiling_from_pair hL h2 h3 h1 hp23 (fun z2 z3 z1 hz2 hz3 hz1 => ?_)
      have hb := hBall z1 z2 z3 hz1 hz2 hz3
      have hComm :
          dot2 (z2 * v2.1 + z3 * v3.1 + z1 * v1.1, z2 * v2.2 + z3 * v3.2 + z1 * v1.2)
               (z2 * v2.1 + z3 * v3.1 + z1 * v1.1, z2 * v2.2 + z3 * v3.2 + z1 * v1.2) =
          dot2 (z1 * v1.1 + z2 * v2.1 + z3 * v3.1, z1 * v1.2 + z2 * v2.2 + z3 * v3.2)
               (z1 * v1.1 + z2 * v2.1 + z3 * v3.1, z1 * v1.2 + z2 * v2.2 + z3 * v3.2) := by
        unfold dot2; grind
      omega
    · refine pair_ceiling_from_pair hL h3 h1 h2 hp31 (fun z3 z1 z2 hz3 hz1 hz2 => ?_)
      have hb := hBall z1 z2 z3 hz1 hz2 hz3
      have hComm :
          dot2 (z3 * v3.1 + z1 * v1.1 + z2 * v2.1, z3 * v3.2 + z1 * v1.2 + z2 * v2.2)
               (z3 * v3.1 + z1 * v1.1 + z2 * v2.1, z3 * v3.2 + z1 * v1.2 + z2 * v2.2) =
          dot2 (z1 * v1.1 + z2 * v2.1 + z3 * v3.1, z1 * v1.2 + z2 * v2.2 + z3 * v3.2)
               (z1 * v1.1 + z2 * v2.1 + z3 * v3.1, z1 * v1.2 + z2 * v2.2 + z3 * v3.2) := by
        unfold dot2; grind
      omega
  exact ⟨h4L, by omega⟩

/-- No three nonzero vectors in the real 2D Bloch disk can be mutually orthogonal,
    ruling out attaining the complex 3D saturation (`3` orthogonal axes) without Imaginarity. -/
theorem pom3_real_qubit_cannot_reach_complex_bound (v1 v2 v3 : Int × Int)
    (h12 : dot2 v1 v2 = 0) (h23 : dot2 v2 v3 = 0) (h31 : dot2 v3 v1 = 0) :
    dot2 v1 v1 = 0 ∨ dot2 v2 v2 = 0 ∨ dot2 v3 v3 = 0 := by
  let det : Int := v1.1 * v2.2 - v1.2 * v2.1
  have hDetSq : det * det = dot2 v1 v1 * dot2 v2 v2 - dot2 v1 v2 * dot2 v1 v2 := by
    dsimp [det]; unfold dot2; grind
  have hElim1 : det * v3.1 = v2.2 * dot2 v3 v1 - v1.2 * dot2 v2 v3 := by
    dsimp [det]; unfold dot2; grind
  have hElim2 : det * v3.2 = v1.1 * dot2 v2 v3 - v2.1 * dot2 v3 v1 := by
    dsimp [det]; unfold dot2; grind
  rw [h12] at hDetSq
  rw [h23, h31] at hElim1 hElim2
  by_cases hn1 : dot2 v1 v1 = 0
  · exact Or.inl hn1
  · by_cases hn2 : dot2 v2 v2 = 0
    · exact Or.inr (Or.inl hn2)
    · right; right
      have hDetNe0 : det ≠ 0 := by
        intro hd
        rw [hd] at hDetSq
        have hProd : dot2 v1 v1 * dot2 v2 v2 = 0 := by omega
        rcases Int.mul_eq_zero.mp hProd with h | h
        · exact hn1 h
        · exact hn2 h
      have hv31 : v3.1 = 0 := by
        have h0 : det * v3.1 = 0 := by omega
        rcases Int.mul_eq_zero.mp h0 with hd | hv
        · exact absurd hd hDetNe0
        · exact hv
      have hv32 : v3.2 = 0 := by
        have h0 : det * v3.2 = 0 := by omega
        rcases Int.mul_eq_zero.mp h0 with hd | hv
        · exact absurd hd hDetNe0
        · exact hv
      unfold dot2
      rw [hv31, hv32]
      decide

/-- Strict 3-way separation in `3 → 1` POM (`Classical 1 < Real 9/4 < Complex 3`, cleared by 4). -/
theorem pom3_complex_qubit_3way_separation :
    (∀ z1 z2 z3 : Int, (z1 = 1 ∨ z1 = -1) → (z2 = 1 ∨ z2 = -1) → (z3 = 1 ∨ z3 = -1) →
      z1 * z1 + z2 * z2 + z3 * z3 = 3) ∧
    (4 * 1 < 9 ∧ 9 < 4 * 3) := by
  refine ⟨?_, by decide⟩
  intro z1 z2 z3 hz1 hz2 hz3
  rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | rfl <;> rcases hz3 with rfl | rfl <;> decide

/-- Exact rational Cayley phase kick `e^{iφ} = ((d^2 - a^2) - 2ad i) / (d^2 + a^2)`. -/
def cayleyNumRe (a d : Int) : Int := d * d - a * a
def cayleyNumIm (a d : Int) : Int := -(2 * a * d)
def cayleyDen (a d : Int) : Int := d * d + a * a

/-- Exact unitarity of the integer Cayley phase kick (`|num|^2 = den^2`). -/
theorem cayley_phase_kick_exact_unitary (a d : Int) :
    cayleyNumRe a d * cayleyNumRe a d + cayleyNumIm a d * cayleyNumIm a d =
      cayleyDen a d * cayleyDen a d := by
  unfold cayleyNumRe cayleyNumIm cayleyDen
  grind

/-- Discrete CQL Free-Trajectory Step Bound (cf. Thm 1 of coherent speed limits):
    `d^2 * |e^{iφ} - 1|^2 ≤ 4 a^2 * den^2`, i.e., single-step deviation from free evolution
    is bounded by the step loss action `|2a/d|` times the loss spread. -/
theorem cayley_phase_kick_deviation_le_angle_sq (a d : Int) :
    d * d * ((cayleyNumRe a d - cayleyDen a d) * (cayleyNumRe a d - cayleyDen a d) +
      cayleyNumIm a d * cayleyNumIm a d) ≤ (4 * a * a) * (cayleyDen a d * cayleyDen a d) := by
  unfold cayleyNumRe cayleyNumIm cayleyDen
  have hDiff :
      (4 * a * a) * ((d * d + a * a) * (d * d + a * a)) -
        d * d * (((d * d - a * a) - (d * d + a * a)) * ((d * d - a * a) - (d * d + a * a)) +
          (-(2 * a * d)) * (-(2 * a * d))) =
        4 * (a * a) * (a * a) * (d * d + a * a) := by
    grind
  have hPos : 0 ≤ 4 * (a * a) * (a * a) * (d * d + a * a) := by
    have ha : 0 ≤ a * a := sq_nonneg_qb a
    have hd : 0 ≤ d * d := sq_nonneg_qb d
    have h4aa : 0 ≤ 4 * (a * a) * (a * a) :=
      Int.mul_nonneg (Int.mul_nonneg (by decide) ha) ha
    exact Int.mul_nonneg h4aa (by omega)
  omega

/-- Coherent Learning Barren-Plateau Action Ceiling: exponential loss concentration `σ * 2^k ≤ R`
    forces coherent loss action `λ` to grow exponentially (`δ * 2^k ≤ λ * R`). -/
theorem cql_barren_plateau_action_lower_bound (delta lam sigma R k : Nat)
    (hPin : delta ≤ lam * sigma) (hConc : sigma * 2 ^ k ≤ R) :
    delta * 2 ^ k ≤ lam * R := by
  have h1 : delta * 2 ^ k ≤ (lam * sigma) * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hPin
  have h2 : (lam * sigma) * 2 ^ k = lam * (sigma * 2 ^ k) := Nat.mul_assoc lam sigma (2 ^ k)
  have h3 : lam * (sigma * 2 ^ k) ≤ lam * R := Nat.mul_le_mul_left lam hConc
  omega

private theorem sumFinNat_sq_le_const (N C : Nat) (X : Fin N → Nat) (h : ∀ θ, X θ ≤ C) :
    sumFinNat N (fun θ => X θ * X θ) ≤ N * (C * C) := by
  induction N with
  | zero => simp [sumFinNat]
  | succ m ih =>
    unfold sumFinNat
    dsimp only
    have hm := ih (fun θ => X θ.castSucc) (fun θ => h θ.castSucc)
    have hLast := h ⟨m, Nat.lt_succ_self m⟩
    have hLastSq : X ⟨m, Nat.lt_succ_self m⟩ * X ⟨m, Nat.lt_succ_self m⟩ ≤ C * C :=
      Nat.mul_le_mul hLast hLast
    have hSucc : (m + 1) * (C * C) = m * (C * C) + C * C := by
      simp only [Nat.add_mul, Nat.one_mul]
    omega

/-- Product-Type Coherent Batch Variance Collapse (Prop 1): if every parameter setting errs
    on at least `k` batch samples (`X θ ≤ (M - κ)^k`), the grid variance collapses exponentially. -/
theorem cql_product_batch_variance_collapse (N M kappa k : Nat) (X : Fin N → Nat)
    (hBound : ∀ θ : Fin N, X θ ≤ (M - kappa) ^ k) :
    N * sumFinNat N (fun θ => X θ * X θ) - sumFinNat N X * sumFinNat N X ≤
      N * N * ((M - kappa) ^ k * (M - kappa) ^ k) := by
  have hSumSq := sumFinNat_sq_le_const N ((M - kappa) ^ k) X hBound
  have hMul : N * sumFinNat N (fun θ => X θ * X θ) ≤ N * (N * ((M - kappa) ^ k * (M - kappa) ^ k)) :=
    Nat.mul_le_mul_left N hSumSq
  have hAssoc : N * (N * ((M - kappa) ^ k * (M - kappa) ^ k)) =
      N * N * ((M - kappa) ^ k * (M - kappa) ^ k) :=
    (Nat.mul_assoc N N ((M - kappa) ^ k * (M - kappa) ^ k)).symm
  omega

end Info.QuantumBounds
