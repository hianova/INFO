/-
  Info.SuperpositionStorage — Information-Theoretic Superposition Storage Theory
  ================================================================================
  Pure Lean 4 formalization (`0 sorryAx`, `0 external axioms`, `0 native_decide`, `0 Lean.ofReduceBool`):
    1. Capacity & No-Cloning Red-Line:
       - Holevo single-shot classical capacity ceiling (via `pigeonhole_fin_nogo`)
       - Conjugate Pauli X/Z non-commutation and isometric no-cloning obstruction
    2. Exact Unitary Parseval & Dual-Basis MDL Advantage:
       - Exact 8-point Walsh-Hadamard involutivity (`H_8^2 = 8 I_8`) and Parseval equality
       - Exact Gaussian-integer `Z[i]` 2x2 unitary butterfly (`V†V = 4 I_2`)
       - Strict dual-basis MDL dominance for dense waves sparse in conjugate Walsh basis
    3. Superposed Interference Frame Storage:
       - Linear superposition over orthogonal Walsh-Hadamard slots
       - Exact keyed projection and bounded-error tolerance under slot perturbation
    4. Holographic `AME(4,6)` `[[3, 1, 2]]_6` Perfect-Tensor Erasure Storage:
       - Exact Eisenstein `Z[ω]` encoding over all `c : Fin 6 → EisenInt`
       - Zero 1-shard leakage across every physical shard (`B`, `G`, `H`)
       - Exact 2-of-3 erasure recovery across every single-shard erasure
-/
import Info.Coding
import Info.QuantumBounds

namespace Info.SuperpositionStorage

open Info.Coding
open Info.QuantumBounds

/-! ## 1. Capacity Red-Line & Conjugate No-Cloning Obstruction -/

/-- Single-shot readout of `n` binary basis states cannot losslessly inject `2^n + 1` messages. -/
theorem holevo_single_shot_capacity_ceiling (n : Nat)
    (enc : Fin (2 ^ n + 1) → Fin (2 ^ n)) :
    ¬ Function.Injective enc :=
  pigeonhole_fin_nogo (2 ^ n + 1) (2 ^ n) (Nat.lt_succ_self (2 ^ n)) enc

def pauliX2 (i j : Fin 2) : GaussInt :=
  if i ≠ j then GaussInt.one else GaussInt.zero

def pauliZ2 (i j : Fin 2) : GaussInt :=
  if i = j then (if i.val = 0 then GaussInt.one else GaussInt.neg GaussInt.one)
  else GaussInt.zero

def matMul2 (A B : Fin 2 → Fin 2 → GaussInt) (i j : Fin 2) : GaussInt :=
  A i 0 * B 0 j + A i 1 * B 1 j

theorem conjugate_zx_noncommuting :
    matMul2 pauliX2 pauliZ2 ≠ matMul2 pauliZ2 pauliX2 := by
  intro h
  have h01 := congrArg (fun M : Fin 2 → Fin 2 → GaussInt => M 0 1) h
  revert h01
  decide

private def ket0 : Fin 2 → GaussInt
  | ⟨0, _⟩ => GaussInt.one
  | _      => GaussInt.zero

private def ket1 : Fin 2 → GaussInt
  | ⟨1, _⟩ => GaussInt.one
  | _      => GaussInt.zero

private theorem plus_decomp (j : Fin 2) :
    (GaussInt.one : GaussInt) = GaussInt.one * ket0 j + GaussInt.one * ket1 j := by
  rcases j with ⟨v, hv⟩
  match v, hv with
  | 0, _ => decide +revert
  | 1, _ => decide +revert

/-- No linear copy map cloning computational basis states (`|0> -> |00>`, `|1> -> |11>`)
    can simultaneously clone the conjugate superposition `|+> = |0> + |1>` to `|++>`. -/
theorem conjugate_isometry_no_cloning
    (V : (Fin 2 → GaussInt) → (Fin 4 → GaussInt))
    (hLin : ∀ a b ψ₁ ψ₂ i,
      V (fun j => a * ψ₁ j + b * ψ₂ j) i = a * V ψ₁ i + b * V ψ₂ i)
    (hCopy0 : V (fun j => if j = 0 then GaussInt.one else GaussInt.zero) =
      fun k => if k = 0 then GaussInt.one else GaussInt.zero)
    (hCopy1 : V (fun j => if j = 1 then GaussInt.one else GaussInt.zero) =
      fun k => if k = 3 then GaussInt.one else GaussInt.zero) :
    V (fun _ => GaussInt.one) ≠ (fun _ => GaussInt.one) := by
  intro hEq
  have hPlus : (fun _ : Fin 2 => GaussInt.one) =
      (fun j => GaussInt.one * ket0 j + GaussInt.one * ket1 j) := by
    funext j
    exact plus_decomp j
  have h1 := congrArg (fun f : Fin 4 → GaussInt => f ⟨1, by decide⟩) hEq
  rw [hPlus, hLin GaussInt.one GaussInt.one ket0 ket1 ⟨1, by decide⟩] at h1
  have hk0 : ket0 = (fun j : Fin 2 => if j = 0 then GaussInt.one else GaussInt.zero) := by
    funext j
    rcases j with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
  have hk1 : ket1 = (fun j : Fin 2 => if j = 1 then GaussInt.one else GaussInt.zero) := by
    funext j
    rcases j with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl
    | 1, _ => rfl
  rw [hk0, hk1, hCopy0, hCopy1] at h1
  revert h1
  decide

/-! ## 2. Exact Unitary Parseval & Dual-Basis MDL Advantage -/

def walshSign8 (k j : Fin 8) : Int :=
  let m := Nat.land k.val j.val
  if (((m >>> 2) + (m >>> 1) + m) % 2) = 0 then 1 else -1

def fwht8 (x : Fin 8 → Int) (k : Fin 8) : Int :=
  sumFin 8 (fun j => walshSign8 k j * x j)

theorem walsh8_row_orthogonality :
    ∀ a b : Fin 8,
      sumFin 8 (fun j => walshSign8 a j * walshSign8 b j) = if a = b then 8 else 0 := by
  decide

private theorem walshSign8_symm : ∀ a b : Fin 8, walshSign8 a b = walshSign8 b a := by
  decide

private theorem fin8_cases_s (x : Fin 8) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
  | 6, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
  | 7, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))

private theorem sumFin8_delta (i : Fin 8) (f : Fin 8 → Int) :
    sumFin 8 (fun j => (if i = j then (8 : Int) else 0) * f j) = 8 * f i := by
  rcases fin8_cases_s i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sumFin] <;> omega

theorem fwht8_involutive_scaled (x : Fin 8 → Int) (i : Fin 8) :
    fwht8 (fwht8 x) i = 8 * x i := by
  unfold fwht8
  have hEx :
      sumFin 8 (fun k => walshSign8 i k * sumFin 8 (fun j => walshSign8 k j * x j)) =
      sumFin 8 (fun k => sumFin 8 (fun j => (walshSign8 i k * walshSign8 k j) * x j)) := by
    congr 1
    funext k
    calc
      walshSign8 i k * sumFin 8 (fun j => walshSign8 k j * x j)
        = sumFin 8 (fun j => walshSign8 i k * (walshSign8 k j * x j)) :=
            (sumFin_mul_left 8 (walshSign8 i k) (fun j => walshSign8 k j * x j)).symm
      _ = sumFin 8 (fun j => (walshSign8 i k * walshSign8 k j) * x j) := by
            congr 1
            funext j
            exact (Int.mul_assoc (walshSign8 i k) (walshSign8 k j) (x j)).symm
  rw [hEx, sumFin_swap]
  have hFactor :
      sumFin 8 (fun j => sumFin 8 (fun k => (walshSign8 i k * walshSign8 k j) * x j)) =
      sumFin 8 (fun j => (if i = j then (8 : Int) else 0) * x j) := by
    congr 1
    funext j
    rw [sumFin_mul_right]
    have hOrth :
        sumFin 8 (fun k => walshSign8 i k * walshSign8 k j) =
        sumFin 8 (fun k => walshSign8 i k * walshSign8 j k) := by
      congr 1
      funext k
      rw [walshSign8_symm k j]
    rw [hOrth, walsh8_row_orthogonality i j]
  rw [hFactor, sumFin8_delta i x]

theorem fwht8_parseval_exact (x : Fin 8 → Int) :
    sumFin 8 (fun k => fwht8 x k * fwht8 x k) = 8 * sumFin 8 (fun j => x j * x j) := by
  have hRow : ∀ k : Fin 8,
      fwht8 x k * fwht8 x k = sumFin 8 (fun j => (walshSign8 k j * fwht8 x k) * x j) := by
    intro k
    calc
      fwht8 x k * fwht8 x k
        = fwht8 x k * sumFin 8 (fun j => walshSign8 k j * x j) := rfl
      _ = sumFin 8 (fun j => fwht8 x k * (walshSign8 k j * x j)) :=
            (sumFin_mul_left 8 (fwht8 x k) (fun j => walshSign8 k j * x j)).symm
      _ = sumFin 8 (fun j => (walshSign8 k j * fwht8 x k) * x j) := by
            congr 1
            funext j
            rw [← Int.mul_assoc, Int.mul_comm (fwht8 x k) (walshSign8 k j)]
  have hExpand :
      sumFin 8 (fun k => fwht8 x k * fwht8 x k) =
      sumFin 8 (fun k => sumFin 8 (fun j => (walshSign8 k j * fwht8 x k) * x j)) := by
    congr 1
    funext k
    exact hRow k
  rw [hExpand, sumFin_swap]
  have hColl :
      sumFin 8 (fun j => sumFin 8 (fun k => (walshSign8 k j * fwht8 x k) * x j)) =
      sumFin 8 (fun j => 8 * (x j * x j)) := by
    congr 1
    funext j
    rw [sumFin_mul_right]
    have hSym :
        sumFin 8 (fun k => walshSign8 k j * fwht8 x k) = fwht8 (fwht8 x) j := by
      unfold fwht8
      congr 1
      funext k
      rw [walshSign8_symm k j]
    rw [hSym, fwht8_involutive_scaled x j, Int.mul_assoc]
  rw [hColl, sumFin_mul_left]

def gintNormSq (z : GaussInt) : Int :=
  z.re * z.re + z.im * z.im

def gintButterfly2 (p : GaussInt × GaussInt) : GaussInt × GaussInt :=
  let a := p.1
  let b := p.2
  let aPlus : GaussInt := ⟨a.re - a.im, a.re + a.im⟩
  let bMinus : GaussInt := ⟨b.re + b.im, b.im - b.re⟩
  let aMinus : GaussInt := ⟨a.re + a.im, a.im - a.re⟩
  let bPlus : GaussInt := ⟨b.re - b.im, b.re + b.im⟩
  (aPlus + bMinus, aMinus + bPlus)

def gintButterfly2Adj (p : GaussInt × GaussInt) : GaussInt × GaussInt :=
  let a := p.1
  let b := p.2
  let aPlus : GaussInt := ⟨a.re - a.im, a.re + a.im⟩
  let bMinus : GaussInt := ⟨b.re + b.im, b.im - b.re⟩
  let aMinus : GaussInt := ⟨a.re + a.im, a.im - a.re⟩
  let bPlus : GaussInt := ⟨b.re - b.im, b.re + b.im⟩
  (aMinus + bPlus, aPlus + bMinus)

private theorem gAdd_def (a b : GaussInt) : a + b = GaussInt.add a b := rfl

theorem gintButterfly2_unitary_scaled (x y : GaussInt) :
    gintButterfly2Adj (gintButterfly2 (x, y)) = (GaussInt.smul 4 x, GaussInt.smul 4 y) := by
  rcases x with ⟨xr, xi⟩
  rcases y with ⟨yr, yi⟩
  simp only [gintButterfly2, gintButterfly2Adj, gAdd_def, GaussInt.add, GaussInt.smul,
    Prod.mk.injEq, GaussInt.mk.injEq]
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private theorem sq_cancel_bridge (a b c d : Int) :
    ((a - b) + (c + d)) * ((a - b) + (c + d)) +
    ((a + b) + (d - c)) * ((a + b) + (d - c)) +
    (((a + b) + (c - d)) * ((a + b) + (c - d)) +
     ((b - a) + (c + d)) * ((b - a) + (c + d))) =
    4 * (a * a + b * b + (c * c + d * d)) := by
  have hL :
      ((a - b) + (c + d)) * ((a - b) + (c + d)) +
      ((a + b) + (d - c)) * ((a + b) + (d - c)) +
      (((a + b) + (c - d)) * ((a + b) + (c - d)) +
       ((b - a) + (c + d)) * ((b - a) + (c + d))) =
      4 * (a * a) + 4 * (b * b) + 4 * (c * c) + 4 * (d * d) := by
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
    have hc1 : a * b = b * a := Int.mul_comm a b
    have hc2 : a * c = c * a := Int.mul_comm a c
    have hc3 : a * d = d * a := Int.mul_comm a d
    have hc4 : b * c = c * b := Int.mul_comm b c
    have hc5 : b * d = d * b := Int.mul_comm b d
    have hc6 : c * d = d * c := Int.mul_comm c d
    omega
  rw [hL]
  simp only [Int.mul_add]
  omega

theorem gintButterfly2_norm_preserved (x y : GaussInt) :
    gintNormSq (gintButterfly2 (x, y)).1 + gintNormSq (gintButterfly2 (x, y)).2 =
      4 * (gintNormSq x + gintNormSq y) := by
  rcases x with ⟨xr, xi⟩
  rcases y with ⟨yr, yi⟩
  simp only [gintButterfly2, gAdd_def, GaussInt.add, gintNormSq]
  exact sq_cancel_bridge xr xi yr yi

def nnz8 (x : Fin 8 → Int) : Nat :=
  (List.finRange 8).foldl (fun acc i => if x i = 0 then acc else acc + 1) 0

def waveVec8 (j : Fin 8) : Int :=
  walshSign8 ⟨5, by decide⟩ j

theorem dual_basis_mdl_strict_dominance (cSym bHdr : Nat) (hHdr : bHdr < 7 * cSym) :
    nnz8 waveVec8 = 8 ∧
    nnz8 (fwht8 waveVec8) = 1 ∧
    bHdr + nnz8 (fwht8 waveVec8) * cSym < nnz8 waveVec8 * cSym := by
  have h1 : nnz8 waveVec8 = 8 := by decide
  have h2 : nnz8 (fwht8 waveVec8) = 1 := by decide
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  omega

/-! ## 3. Superposed Interference Frame Storage -/

def sframeEncode8 (vals : Fin 8 → Int) (slot : Fin 8) : Int :=
  sumFin 8 (fun k => vals k * walshSign8 k slot)

def sframeProject8 (frame : Fin 8 → Int) (key : Fin 8) : Int :=
  sumFin 8 (fun slot => walshSign8 key slot * frame slot)

theorem sframe8_exact_projection (vals : Fin 8 → Int) (key : Fin 8) :
    sframeProject8 (sframeEncode8 vals) key = 8 * vals key := by
  have hEq : sframeEncode8 vals = fwht8 vals := by
    funext slot
    unfold sframeEncode8 fwht8
    congr 1
    funext k
    rw [walshSign8_symm k slot, Int.mul_comm]
  rw [hEq]
  exact fwht8_involutive_scaled vals key

theorem sframe8_linear_superposition (f1 f2 : Fin 8 → Int) (key : Fin 8) :
    sframeProject8 (fun s => f1 s + f2 s) key = sframeProject8 f1 key + sframeProject8 f2 key := by
  unfold sframeProject8
  have hAdd :
      sumFin 8 (fun slot => walshSign8 key slot * (f1 slot + f2 slot)) =
      sumFin 8 (fun slot => walshSign8 key slot * f1 slot + walshSign8 key slot * f2 slot) := by
    congr 1
    funext slot
    exact Int.mul_add (walshSign8 key slot) (f1 slot) (f2 slot)
  rw [hAdd, sumFin_add]

private theorem walshSign8_cases (k s : Fin 8) : walshSign8 k s = 1 ∨ walshSign8 k s = -1 := by
  unfold walshSign8
  dsimp only
  split <;> simp

private theorem int_abs_bounds (z : Int) : -(z.natAbs : Int) ≤ z ∧ z ≤ (z.natAbs : Int) := by
  cases z <;> omega

private theorem walsh_err_bounds (k s : Fin 8) (e : Int) :
    -(e.natAbs : Int) ≤ walshSign8 k s * e ∧ walshSign8 k s * e ≤ (e.natAbs : Int) := by
  have hb := int_abs_bounds e
  rcases walshSign8_cases k s with h | h <;> rw [h] <;> omega

theorem sframe8_noise_perturbation_bound (f e : Fin 8 → Int) (key : Fin 8) (B : Int)
    (hB : sumFin 8 (fun s => (e s).natAbs) ≤ B) :
    -B ≤ sframeProject8 (fun s => f s + e s) key - sframeProject8 f key ∧
      sframeProject8 (fun s => f s + e s) key - sframeProject8 f key ≤ B := by
  have hDiff :
      sframeProject8 (fun s => f s + e s) key - sframeProject8 f key =
      sframeProject8 e key := by
    rw [sframe8_linear_superposition f e key]
    omega
  rw [hDiff]
  unfold sframeProject8
  have hSumAbs :
      sumFin 8 (fun s => -(e s).natAbs) = -sumFin 8 (fun s => (e s).natAbs) := by
    have hZ : sumFin 8 (fun s => -(e s).natAbs) =
        sumFin 8 (fun s => (-1 : Int) * (e s).natAbs) := by
      congr 1
      funext s
      omega
    rw [hZ, sumFin_mul_left]
    omega
  have hHi : sumFin 8 (fun s => walshSign8 key s * e s) ≤ sumFin 8 (fun s => (e s).natAbs) :=
    sumFin_mono 8 _ _ (fun s => (walsh_err_bounds key s (e s)).2)
  have hLo : sumFin 8 (fun s => -(e s).natAbs) ≤ sumFin 8 (fun s => walshSign8 key s * e s) :=
    sumFin_mono 8 _ _ (fun s => (walsh_err_bounds key s (e s)).1)
  rw [hSumAbs] at hLo
  omega

/-! ## 4. Holographic `AME(4,6)` `[[3, 1, 2]]_6` Perfect-Tensor Erasure Storage -/

structure EisenInt where
  re : Int
  om : Int
  deriving DecidableEq, Repr

def eZero : EisenInt := ⟨0, 0⟩
def eOne : EisenInt := ⟨1, 0⟩
def eAdd (x y : EisenInt) : EisenInt := ⟨x.re + y.re, x.om + y.om⟩
def eMul (x y : EisenInt) : EisenInt :=
  ⟨x.re * y.re - x.om * y.om, x.re * y.om + x.om * y.re - x.om * y.om⟩
def eConj (x : EisenInt) : EisenInt := ⟨x.re - x.om, -x.om⟩
def eSmul (k : Int) (x : EisenInt) : EisenInt := ⟨k * x.re, k * x.om⟩
def eNorm (x : EisenInt) : Int := x.re * x.re - x.re * x.om + x.om * x.om

def sum6 {α : Type} (add : α → α → α) (f : Fin 6 → α) : α :=
  add (add (add (add (add (f 0) (f 1)) (f 2)) (f 3)) (f 4)) (f 5)

def uBlockFast (a f g : Nat) : EisenInt :=
  match a % 6, f % 6, g % 6 with
  | 0, 0, 0 => ⟨3, 0⟩   | 0, 0, 1 => ⟨1, -1⟩  | 0, 0, 2 => ⟨0, 0⟩   | 0, 0, 3 => ⟨1, 2⟩   | 0, 0, 4 => ⟨-3, -3⟩ | 0, 0, _ => ⟨4, 2⟩
  | 0, 1, 0 => ⟨-1, 1⟩  | 0, 1, 1 => ⟨-3, 0⟩  | 0, 1, 2 => ⟨2, -2⟩  | 0, 1, 3 => ⟨-3, -3⟩ | 0, 1, 4 => ⟨-1, -2⟩ | 0, 1, _ => ⟨0, 0⟩
  | 0, 2, 0 => ⟨-3, -3⟩ | 0, 2, 1 => ⟨1, -1⟩  | 0, 2, 2 => ⟨0, 0⟩   | 0, 2, 3 => ⟨1, -1⟩  | 0, 2, 4 => ⟨-3, -3⟩ | 0, 2, _ => ⟨-2, 2⟩
  | 0, 3, 0 => ⟨-1, -2⟩ | 0, 3, 1 => ⟨3, 3⟩   | 0, 3, 2 => ⟨2, -2⟩  | 0, 3, 3 => ⟨3, 0⟩   | 0, 3, 4 => ⟨-1, 1⟩  | 0, 3, _ => ⟨0, 0⟩
  | 0, 4, 0 => ⟨-3, -3⟩ | 0, 4, 1 => ⟨1, 2⟩   | 0, 4, 2 => ⟨0, 0⟩   | 0, 4, 3 => ⟨1, -1⟩  | 0, 4, 4 => ⟨3, 0⟩   | 0, 4, _ => ⟨4, 2⟩
  | 0, _, 0 => ⟨-1, 1⟩  | 0, _, 1 => ⟨3, 3⟩   | 0, _, 2 => ⟨2, 4⟩   | 0, _, 3 => ⟨-3, -3⟩ | 0, _, 4 => ⟨-1, 1⟩  | 0, _, _ => ⟨0, 0⟩
  | 1, 0, 0 => ⟨1, -1⟩  | 1, 0, 1 => ⟨0, 0⟩   | 1, 0, 2 => ⟨1, 2⟩   | 1, 0, 3 => ⟨-3, -3⟩ | 1, 0, 4 => ⟨4, 2⟩   | 1, 0, _ => ⟨3, 0⟩
  | 1, 1, 0 => ⟨-3, 0⟩  | 1, 1, 1 => ⟨2, -2⟩  | 1, 1, 2 => ⟨-3, -3⟩ | 1, 1, 3 => ⟨-1, -2⟩ | 1, 1, 4 => ⟨0, 0⟩   | 1, 1, _ => ⟨-1, 1⟩
  | 1, 2, 0 => ⟨1, -1⟩  | 1, 2, 1 => ⟨0, 0⟩   | 1, 2, 2 => ⟨1, -1⟩  | 1, 2, 3 => ⟨-3, -3⟩ | 1, 2, 4 => ⟨-2, 2⟩  | 1, 2, _ => ⟨-3, -3⟩
  | 1, 3, 0 => ⟨3, 3⟩   | 1, 3, 1 => ⟨2, -2⟩  | 1, 3, 2 => ⟨3, 0⟩   | 1, 3, 3 => ⟨-1, 1⟩  | 1, 3, 4 => ⟨0, 0⟩   | 1, 3, _ => ⟨-1, -2⟩
  | 1, 4, 0 => ⟨1, 2⟩   | 1, 4, 1 => ⟨0, 0⟩   | 1, 4, 2 => ⟨1, -1⟩  | 1, 4, 3 => ⟨3, 0⟩   | 1, 4, 4 => ⟨4, 2⟩   | 1, 4, _ => ⟨-3, -3⟩
  | 1, _, 0 => ⟨3, 3⟩   | 1, _, 1 => ⟨2, 4⟩   | 1, _, 2 => ⟨-3, -3⟩ | 1, _, 3 => ⟨-1, 1⟩  | 1, _, 4 => ⟨0, 0⟩   | 1, _, _ => ⟨-1, 1⟩
  | 2, 0, 0 => ⟨0, 0⟩   | 2, 0, 1 => ⟨1, 2⟩   | 2, 0, 2 => ⟨-3, -3⟩ | 2, 0, 3 => ⟨4, 2⟩   | 2, 0, 4 => ⟨3, 0⟩   | 2, 0, _ => ⟨1, -1⟩
  | 2, 1, 0 => ⟨2, -2⟩  | 2, 1, 1 => ⟨-3, -3⟩ | 2, 1, 2 => ⟨-1, -2⟩ | 2, 1, 3 => ⟨0, 0⟩   | 2, 1, 4 => ⟨-1, 1⟩  | 2, 1, _ => ⟨-3, 0⟩
  | 2, 2, 0 => ⟨0, 0⟩   | 2, 2, 1 => ⟨1, -1⟩  | 2, 2, 2 => ⟨-3, -3⟩ | 2, 2, 3 => ⟨-2, 2⟩  | 2, 2, 4 => ⟨-3, -3⟩ | 2, 2, _ => ⟨1, -1⟩
  | 2, 3, 0 => ⟨2, -2⟩  | 2, 3, 1 => ⟨3, 0⟩   | 2, 3, 2 => ⟨-1, 1⟩  | 2, 3, 3 => ⟨0, 0⟩   | 2, 3, 4 => ⟨-1, -2⟩ | 2, 3, _ => ⟨3, 3⟩
  | 2, 4, 0 => ⟨0, 0⟩   | 2, 4, 1 => ⟨1, -1⟩  | 2, 4, 2 => ⟨3, 0⟩   | 2, 4, 3 => ⟨4, 2⟩   | 2, 4, 4 => ⟨-3, -3⟩ | 2, 4, _ => ⟨1, 2⟩
  | 2, _, 0 => ⟨2, 4⟩   | 2, _, 1 => ⟨-3, -3⟩ | 2, _, 2 => ⟨-1, 1⟩  | 2, _, 3 => ⟨0, 0⟩   | 2, _, 4 => ⟨-1, 1⟩  | 2, _, _ => ⟨3, 3⟩
  | 3, 0, 0 => ⟨1, 2⟩   | 3, 0, 1 => ⟨-3, -3⟩ | 3, 0, 2 => ⟨4, 2⟩   | 3, 0, 3 => ⟨3, 0⟩   | 3, 0, 4 => ⟨1, -1⟩  | 3, 0, _ => ⟨0, 0⟩
  | 3, 1, 0 => ⟨-3, -3⟩ | 3, 1, 1 => ⟨-1, -2⟩ | 3, 1, 2 => ⟨0, 0⟩   | 3, 1, 3 => ⟨-1, 1⟩  | 3, 1, 4 => ⟨-3, 0⟩  | 3, 1, _ => ⟨2, -2⟩
  | 3, 2, 0 => ⟨1, -1⟩  | 3, 2, 1 => ⟨-3, -3⟩ | 3, 2, 2 => ⟨-2, 2⟩  | 3, 2, 3 => ⟨-3, -3⟩ | 3, 2, 4 => ⟨1, -1⟩  | 3, 2, _ => ⟨0, 0⟩
  | 3, 3, 0 => ⟨3, 0⟩   | 3, 3, 1 => ⟨-1, 1⟩  | 3, 3, 2 => ⟨0, 0⟩   | 3, 3, 3 => ⟨-1, -2⟩ | 3, 3, 4 => ⟨3, 3⟩   | 3, 3, _ => ⟨2, -2⟩
  | 3, 4, 0 => ⟨1, -1⟩  | 3, 4, 1 => ⟨3, 0⟩   | 3, 4, 2 => ⟨4, 2⟩   | 3, 4, 3 => ⟨-3, -3⟩ | 3, 4, 4 => ⟨1, 2⟩   | 3, 4, _ => ⟨0, 0⟩
  | 3, _, 0 => ⟨-3, -3⟩ | 3, _, 1 => ⟨-1, 1⟩  | 3, _, 2 => ⟨0, 0⟩   | 3, _, 3 => ⟨-1, 1⟩  | 3, _, 4 => ⟨3, 3⟩   | 3, _, _ => ⟨2, 4⟩
  | 4, 0, 0 => ⟨-3, -3⟩ | 4, 0, 1 => ⟨4, 2⟩   | 4, 0, 2 => ⟨3, 0⟩   | 4, 0, 3 => ⟨1, -1⟩  | 4, 0, 4 => ⟨0, 0⟩   | 4, 0, _ => ⟨1, 2⟩
  | 4, 1, 0 => ⟨-1, -2⟩ | 4, 1, 1 => ⟨0, 0⟩   | 4, 1, 2 => ⟨-1, 1⟩  | 4, 1, 3 => ⟨-3, 0⟩  | 4, 1, 4 => ⟨2, -2⟩  | 4, 1, _ => ⟨-3, -3⟩
  | 4, 2, 0 => ⟨-3, -3⟩ | 4, 2, 1 => ⟨-2, 2⟩  | 4, 2, 2 => ⟨-3, -3⟩ | 4, 2, 3 => ⟨1, -1⟩  | 4, 2, 4 => ⟨0, 0⟩   | 4, 2, _ => ⟨1, -1⟩
  | 4, 3, 0 => ⟨-1, 1⟩  | 4, 3, 1 => ⟨0, 0⟩   | 4, 3, 2 => ⟨-1, -2⟩ | 4, 3, 3 => ⟨3, 3⟩   | 4, 3, 4 => ⟨2, -2⟩  | 4, 3, _ => ⟨3, 0⟩
  | 4, 4, 0 => ⟨3, 0⟩   | 4, 4, 1 => ⟨4, 2⟩   | 4, 4, 2 => ⟨-3, -3⟩ | 4, 4, 3 => ⟨1, 2⟩   | 4, 4, 4 => ⟨0, 0⟩   | 4, 4, _ => ⟨1, -1⟩
  | 4, _, 0 => ⟨-1, 1⟩  | 4, _, 1 => ⟨0, 0⟩   | 4, _, 2 => ⟨-1, 1⟩  | 4, _, 3 => ⟨3, 3⟩   | 4, _, 4 => ⟨2, 4⟩   | 4, _, _ => ⟨-3, -3⟩
  | _, 0, 0 => ⟨4, 2⟩   | _, 0, 1 => ⟨3, 0⟩   | _, 0, 2 => ⟨1, -1⟩  | _, 0, 3 => ⟨0, 0⟩   | _, 0, 4 => ⟨1, 2⟩   | _, 0, _ => ⟨-3, -3⟩
  | _, 1, 0 => ⟨0, 0⟩   | _, 1, 1 => ⟨-1, 1⟩  | _, 1, 2 => ⟨-3, 0⟩  | _, 1, 3 => ⟨2, -2⟩  | _, 1, 4 => ⟨-3, -3⟩ | _, 1, _ => ⟨-1, -2⟩
  | _, 2, 0 => ⟨-2, 2⟩  | _, 2, 1 => ⟨-3, -3⟩ | _, 2, 2 => ⟨1, -1⟩  | _, 2, 3 => ⟨0, 0⟩   | _, 2, 4 => ⟨1, -1⟩  | _, 2, _ => ⟨-3, -3⟩
  | _, 3, 0 => ⟨0, 0⟩   | _, 3, 1 => ⟨-1, -2⟩ | _, 3, 2 => ⟨3, 3⟩   | _, 3, 3 => ⟨2, -2⟩  | _, 3, 4 => ⟨3, 0⟩   | _, 3, _ => ⟨-1, 1⟩
  | _, 4, 0 => ⟨4, 2⟩   | _, 4, 1 => ⟨-3, -3⟩ | _, 4, 2 => ⟨1, 2⟩   | _, 4, 3 => ⟨0, 0⟩   | _, 4, 4 => ⟨1, -1⟩  | _, 4, _ => ⟨3, 0⟩
  | _, _, 0 => ⟨0, 0⟩   | _, _, 1 => ⟨-1, 1⟩  | _, _, 2 => ⟨3, 3⟩   | _, _, 3 => ⟨2, 4⟩   | _, _, 4 => ⟨-3, -3⟩ | _, _, _ => ⟨-1, 1⟩

def T_ame46 (a b g h : Fin 6) : EisenInt :=
  if h.val = (a.val + b.val + g.val) % 6 then
    uBlockFast a.val ((a.val + b.val) % 6) g.val
  else
    eZero

def holoEncode (c : Fin 6 → EisenInt) (b g h : Fin 6) : EisenInt :=
  sum6 eAdd fun a => eMul (c a) (T_ame46 a b g h)

def rhoShardB (c : Fin 6 → EisenInt) (b1 b2 : Fin 6) : EisenInt :=
  sum6 eAdd fun g => sum6 eAdd fun h => eMul (holoEncode c b1 g h) (eConj (holoEncode c b2 g h))

def rhoShardG (c : Fin 6 → EisenInt) (g1 g2 : Fin 6) : EisenInt :=
  sum6 eAdd fun b => sum6 eAdd fun h => eMul (holoEncode c b g1 h) (eConj (holoEncode c b g2 h))

def rhoShardH (c : Fin 6 → EisenInt) (h1 h2 : Fin 6) : EisenInt :=
  sum6 eAdd fun b => sum6 eAdd fun g => eMul (holoEncode c b g h1) (eConj (holoEncode c b g h2))

def recoverEraseB (c : Fin 6 → EisenInt) (a b b_env : Fin 6) : EisenInt :=
  sum6 eAdd fun g => sum6 eAdd fun h => eMul (eConj (T_ame46 a b g h)) (holoEncode c b_env g h)

def recoverEraseG (c : Fin 6 → EisenInt) (a g g_env : Fin 6) : EisenInt :=
  sum6 eAdd fun b => sum6 eAdd fun h => eMul (eConj (T_ame46 a b g h)) (holoEncode c b g_env h)

def recoverEraseH (c : Fin 6 → EisenInt) (a h h_env : Fin 6) : EisenInt :=
  sum6 eAdd fun b => sum6 eAdd fun g => eMul (eConj (T_ame46 a b g h)) (holoEncode c b g h_env)

def normSum6 (c : Fin 6 → EisenInt) : Int :=
  sum6 (· + ·) fun a => eNorm (c a)

private theorem eAdd_comm (x y : EisenInt) : eAdd x y = eAdd y x := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; simp [eAdd]; omega

private theorem eAdd_assoc (x y z : EisenInt) : eAdd (eAdd x y) z = eAdd x (eAdd y z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩; simp [eAdd]; omega

private theorem eAdd_zeroL (x : EisenInt) : eAdd eZero x = x := by
  rcases x with ⟨a, b⟩; simp [eAdd, eZero]

private theorem eAdd_zeroR (x : EisenInt) : eAdd x eZero = x := by
  rcases x with ⟨a, b⟩; simp [eAdd, eZero]

private theorem eMul_zeroL (x : EisenInt) : eMul eZero x = eZero := by
  rcases x with ⟨a, b⟩; simp [eMul, eZero]

private theorem eMul_zeroR (x : EisenInt) : eMul x eZero = eZero := by
  rcases x with ⟨a, b⟩; simp [eMul, eZero]

private theorem eConj_zero : eConj eZero = eZero := rfl

private theorem eConj_add (x y : EisenInt) : eConj (eAdd x y) = eAdd (eConj x) (eConj y) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; simp [eConj, eAdd]; omega

private theorem eConj_mul (x y : EisenInt) : eConj (eMul x y) = eMul (eConj x) (eConj y) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [eConj, eMul, EisenInt.mk.injEq]
  constructor
  · simp only [Int.mul_sub, Int.sub_mul, Int.neg_mul, Int.mul_neg]
    omega
  · simp only [Int.mul_sub, Int.sub_mul, Int.neg_mul, Int.mul_neg]
    omega

private theorem eMul_addL (x y z : EisenInt) : eMul (eAdd x y) z = eAdd (eMul x z) (eMul y z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  simp only [eAdd, eMul, EisenInt.mk.injEq]
  constructor
  · simp only [Int.add_mul]
    omega
  · simp only [Int.add_mul]
    omega

private theorem eMul_addR (x y z : EisenInt) : eMul x (eAdd y z) = eAdd (eMul x y) (eMul x z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  simp only [eAdd, eMul, EisenInt.mk.injEq]
  constructor
  · simp only [Int.mul_add]
    omega
  · simp only [Int.mul_add]
    omega

private theorem eMul_assoc (x y z : EisenInt) : eMul (eMul x y) z = eMul x (eMul y z) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩; rcases z with ⟨e, f⟩
  simp only [eMul, EisenInt.mk.injEq]
  constructor
  · simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_assoc]
    omega
  · simp only [Int.mul_sub, Int.sub_mul, Int.mul_add, Int.add_mul, Int.mul_assoc]
    omega

private theorem eMul_comm (x y : EisenInt) : eMul x y = eMul y x := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [eMul, EisenInt.mk.injEq]
  have h1 : a * c = c * a := Int.mul_comm a c
  have h2 : b * d = d * b := Int.mul_comm b d
  have h3 : a * d = d * a := Int.mul_comm a d
  have h4 : b * c = c * b := Int.mul_comm b c
  exact ⟨by omega, by omega⟩

private theorem eMul_conj_self (x : EisenInt) : eMul x (eConj x) = ⟨eNorm x, 0⟩ := by
  rcases x with ⟨a, b⟩
  simp only [eMul, eConj, eNorm, EisenInt.mk.injEq]
  constructor
  · simp only [Int.mul_sub, Int.mul_neg]
    have h1 : a * b = b * a := Int.mul_comm a b
    omega
  · simp only [Int.mul_neg, Int.mul_sub]
    have h1 : a * b = b * a := Int.mul_comm a b
    omega

private theorem eMul_36 (x : EisenInt) : eMul x ⟨36, 0⟩ = eSmul 36 x := by
  rcases x with ⟨a, b⟩
  simp [eMul, eSmul, Int.mul_comm]

private theorem sum6_mul_left (x : EisenInt) (f : Fin 6 → EisenInt) :
    eMul x (sum6 eAdd f) = sum6 eAdd (fun i => eMul x (f i)) := by
  simp only [sum6, eMul_addR]

private theorem sum6_mul_right (f : Fin 6 → EisenInt) (x : EisenInt) :
    eMul (sum6 eAdd f) x = sum6 eAdd (fun i => eMul (f i) x) := by
  simp only [sum6, eMul_addL]

private theorem sum6_eConj (f : Fin 6 → EisenInt) :
    eConj (sum6 eAdd f) = sum6 eAdd (fun i => eConj (f i)) := by
  simp only [sum6, eConj_add]

private theorem sum6_add_distrib (f g : Fin 6 → EisenInt) :
    sum6 eAdd (fun j => eAdd (f j) (g j)) = eAdd (sum6 eAdd f) (sum6 eAdd g) := by
  simp only [sum6, eAdd, EisenInt.mk.injEq]
  exact ⟨by omega, by omega⟩

private theorem sum6_swap (h : Fin 6 → Fin 6 → EisenInt) :
    sum6 eAdd (fun i => sum6 eAdd (fun j => h i j)) =
    sum6 eAdd (fun j => sum6 eAdd (fun i => h i j)) := by
  have s01 : eAdd (sum6 eAdd (h 0)) (sum6 eAdd (h 1)) =
      sum6 eAdd (fun j => eAdd (h 0 j) (h 1 j)) := (sum6_add_distrib (h 0) (h 1)).symm
  have s02 : eAdd (sum6 eAdd (fun j => eAdd (h 0 j) (h 1 j))) (sum6 eAdd (h 2)) =
      sum6 eAdd (fun j => eAdd (eAdd (h 0 j) (h 1 j)) (h 2 j)) :=
    (sum6_add_distrib (fun j => eAdd (h 0 j) (h 1 j)) (h 2)).symm
  have s03 : eAdd (sum6 eAdd (fun j => eAdd (eAdd (h 0 j) (h 1 j)) (h 2 j))) (sum6 eAdd (h 3)) =
      sum6 eAdd (fun j => eAdd (eAdd (eAdd (h 0 j) (h 1 j)) (h 2 j)) (h 3 j)) :=
    (sum6_add_distrib (fun j => eAdd (eAdd (h 0 j) (h 1 j)) (h 2 j)) (h 3)).symm
  have s04 : eAdd (sum6 eAdd (fun j => eAdd (eAdd (eAdd (h 0 j) (h 1 j)) (h 2 j)) (h 3 j))) (sum6 eAdd (h 4)) =
      sum6 eAdd (fun j => eAdd (eAdd (eAdd (eAdd (h 0 j) (h 1 j)) (h 2 j)) (h 3 j)) (h 4 j)) :=
    (sum6_add_distrib (fun j => eAdd (eAdd (eAdd (h 0 j) (h 1 j)) (h 2 j)) (h 3 j)) (h 4)).symm
  have s05 : eAdd (sum6 eAdd (fun j => eAdd (eAdd (eAdd (eAdd (h 0 j) (h 1 j)) (h 2 j)) (h 3 j)) (h 4 j))) (sum6 eAdd (h 5)) =
      sum6 eAdd (fun j => eAdd (eAdd (eAdd (eAdd (eAdd (h 0 j) (h 1 j)) (h 2 j)) (h 3 j)) (h 4 j)) (h 5 j)) :=
    (sum6_add_distrib (fun j => eAdd (eAdd (eAdd (eAdd (h 0 j) (h 1 j)) (h 2 j)) (h 3 j)) (h 4 j)) (h 5)).symm
  change eAdd (eAdd (eAdd (eAdd (eAdd (sum6 eAdd (h 0)) (sum6 eAdd (h 1))) (sum6 eAdd (h 2))) (sum6 eAdd (h 3))) (sum6 eAdd (h 4))) (sum6 eAdd (h 5)) = _
  rw [s01, s02, s03, s04, s05]
  rfl

private theorem sum6_4_swap (k : Fin 6 → Fin 6 → Fin 6 → Fin 6 → EisenInt) :
    (sum6 eAdd fun i => sum6 eAdd fun j => sum6 eAdd fun u => sum6 eAdd fun v => k i j u v) =
    (sum6 eAdd fun u => sum6 eAdd fun v => sum6 eAdd fun i => sum6 eAdd fun j => k i j u v) := by
  have h1 :
      (sum6 eAdd fun i => sum6 eAdd fun j => sum6 eAdd fun u => sum6 eAdd fun v => k i j u v) =
      (sum6 eAdd fun i => sum6 eAdd fun u => sum6 eAdd fun j => sum6 eAdd fun v => k i j u v) :=
    congrArg (sum6 eAdd) (funext fun i => sum6_swap (fun j u => sum6 eAdd fun v => k i j u v))
  have h2 :
      (sum6 eAdd fun i => sum6 eAdd fun u => sum6 eAdd fun j => sum6 eAdd fun v => k i j u v) =
      (sum6 eAdd fun u => sum6 eAdd fun i => sum6 eAdd fun j => sum6 eAdd fun v => k i j u v) :=
    sum6_swap (fun i u => sum6 eAdd fun j => sum6 eAdd fun v => k i j u v)
  have h3 :
      (sum6 eAdd fun u => sum6 eAdd fun i => sum6 eAdd fun j => sum6 eAdd fun v => k i j u v) =
      (sum6 eAdd fun u => sum6 eAdd fun i => sum6 eAdd fun v => sum6 eAdd fun j => k i j u v) :=
    congrArg (sum6 eAdd) (funext fun u =>
      congrArg (sum6 eAdd) (funext fun i => sum6_swap (fun j v => k i j u v)))
  have h4 :
      (sum6 eAdd fun u => sum6 eAdd fun i => sum6 eAdd fun v => sum6 eAdd fun j => k i j u v) =
      (sum6 eAdd fun u => sum6 eAdd fun v => sum6 eAdd fun i => sum6 eAdd fun j => k i j u v) :=
    congrArg (sum6 eAdd) (funext fun u => sum6_swap (fun i v => sum6 eAdd fun j => k i j u v))
  exact Eq.trans h1 (Eq.trans h2 (Eq.trans h3 h4))

private theorem fin6_cases_s (x : Fin 6) :
    x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
  rcases x with ⟨v, hv⟩
  match v, hv with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

private theorem sum6_eAdd_zero_else (f : Fin 6 → EisenInt) (k0 : Fin 6)
    (hz : ∀ k : Fin 6, k ≠ k0 → f k = eZero) :
    sum6 eAdd f = f k0 := by
  rcases fin6_cases_s k0 with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [sum6, hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide), hz 5 (by decide), eAdd_zeroR]
  · simp [sum6, hz 0 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide), hz 5 (by decide), eAdd_zeroL, eAdd_zeroR]
  · simp [sum6, hz 0 (by decide), hz 1 (by decide), hz 3 (by decide), hz 4 (by decide), hz 5 (by decide), eAdd_zeroL, eAdd_zeroR]
  · simp [sum6, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 4 (by decide), hz 5 (by decide), eAdd_zeroL, eAdd_zeroR]
  · simp [sum6, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 5 (by decide), eAdd_zeroL, eAdd_zeroR]
  · simp [sum6, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide), hz 3 (by decide), hz 4 (by decide), eAdd_zeroL]

private theorem sum6_eAdd_all_zero (f : Fin 6 → EisenInt) (hz : ∀ k : Fin 6, f k = eZero) :
    sum6 eAdd f = eZero := by
  simp [sum6, hz, eAdd_zeroL]

private theorem sum6_norm_pack (c : Fin 6 → EisenInt) :
    sum6 eAdd (fun a => ⟨36 * eNorm (c a), 0⟩) = ⟨36 * normSum6 c, 0⟩ := by
  simp only [sum6, eAdd, normSum6, EisenInt.mk.injEq]
  exact ⟨by omega, rfl⟩

private def kernelB (b1 b2 a1 a2 : Fin 6) : EisenInt :=
  sum6 eAdd fun g => sum6 eAdd fun h => eMul (T_ame46 a1 b1 g h) (eConj (T_ame46 a2 b2 g h))

private def kernelB6 (b1 b2 a1 a2 : Fin 6) : EisenInt :=
  sum6 eAdd fun g =>
    let h : Fin 6 := ⟨(a1.val + b1.val + g.val) % 6, Nat.mod_lt _ (by omega)⟩
    eMul (T_ame46 a1 b1 g h) (eConj (T_ame46 a2 b2 g h))

private theorem kernelB_eq_sparse (b1 b2 a1 a2 : Fin 6) :
    kernelB b1 b2 a1 a2 = kernelB6 b1 b2 a1 a2 := by
  unfold kernelB kernelB6
  congr 1
  funext g
  let h0 : Fin 6 := ⟨(a1.val + b1.val + g.val) % 6, Nat.mod_lt _ (by omega)⟩
  refine sum6_eAdd_zero_else _ h0 (fun h hh => ?_)
  have hNe : h.val ≠ (a1.val + b1.val + g.val) % 6 := fun heq => hh (Fin.ext heq)
  simp [T_ame46, hNe, eMul_zeroL]

private theorem kernelB6_exact :
    ∀ b1 b2 a1 a2 : Fin 6,
      kernelB6 b1 b2 a1 a2 = if b1 = b2 ∧ a1 = a2 then ⟨36, 0⟩ else eZero := by
  decide

private theorem kernelB_exact (b1 b2 a1 a2 : Fin 6) :
    kernelB b1 b2 a1 a2 = if b1 = b2 ∧ a1 = a2 then ⟨36, 0⟩ else eZero := by
  rw [kernelB_eq_sparse, kernelB6_exact]

private theorem rhoShardB_factor (c : Fin 6 → EisenInt) (b1 b2 : Fin 6) :
    rhoShardB c b1 b2 =
      sum6 eAdd (fun a1 => sum6 eAdd (fun a2 => eMul (eMul (c a1) (eConj (c a2))) (kernelB b1 b2 a1 a2))) := by
  unfold rhoShardB holoEncode
  have h1 :
      (sum6 eAdd fun g => sum6 eAdd fun h =>
        eMul (sum6 eAdd fun a1 => eMul (c a1) (T_ame46 a1 b1 g h))
             (eConj (sum6 eAdd fun a2 => eMul (c a2) (T_ame46 a2 b2 g h)))) =
      (sum6 eAdd fun g => sum6 eAdd fun h =>
        sum6 eAdd fun a1 => sum6 eAdd fun a2 =>
          eMul (eMul (c a1) (eConj (c a2))) (eMul (T_ame46 a1 b1 g h) (eConj (T_ame46 a2 b2 g h)))) := by
    congr 1; funext g; congr 1; funext h
    rw [sum6_eConj, sum6_mul_right]
    congr 1; funext a1
    rw [sum6_mul_left]
    congr 1; funext a2
    rw [eConj_mul, ← eMul_assoc, eMul_assoc (c a1) (T_ame46 a1 b1 g h) (eConj (c a2)),
        eMul_comm (T_ame46 a1 b1 g h) (eConj (c a2)), ← eMul_assoc, eMul_assoc (eMul (c a1) (eConj (c a2)))]
  rw [h1]
  rw [sum6_4_swap (fun g h a1 a2 =>
    eMul (eMul (c a1) (eConj (c a2))) (eMul (T_ame46 a1 b1 g h) (eConj (T_ame46 a2 b2 g h))))]
  congr 1; funext a1
  congr 1; funext a2
  unfold kernelB
  have hPull :
      (sum6 eAdd fun g => sum6 eAdd fun h =>
        eMul (eMul (c a1) (eConj (c a2))) (eMul (T_ame46 a1 b1 g h) (eConj (T_ame46 a2 b2 g h)))) =
      (sum6 eAdd fun g =>
        eMul (eMul (c a1) (eConj (c a2))) (sum6 eAdd fun h => eMul (T_ame46 a1 b1 g h) (eConj (T_ame46 a2 b2 g h)))) := by
    congr 1; funext g; rw [sum6_mul_left]
  rw [hPull, sum6_mul_left]

/-- Exact 1-shard reduced density matrix on shard `B` equals maximally mixed `36 * ||c||^2 I_6`. -/
theorem holo_ame46_zero_leakage_B (c : Fin 6 → EisenInt) (b1 b2 : Fin 6) :
    rhoShardB c b1 b2 = if b1 = b2 then ⟨36 * normSum6 c, 0⟩ else eZero := by
  rw [rhoShardB_factor]
  by_cases hb : b1 = b2
  · simp only [hb, ↓reduceIte]
    have hDiag :
        (sum6 eAdd fun a1 => sum6 eAdd fun a2 =>
          eMul (eMul (c a1) (eConj (c a2))) (kernelB b2 b2 a1 a2)) =
        sum6 eAdd fun a1 => ⟨36 * eNorm (c a1), 0⟩ := by
      congr 1; funext a1
      rw [sum6_eAdd_zero_else _ a1 (fun a2 ha2 => by
        rw [kernelB_exact]
        simp [ha2.symm, eMul_zeroR])]
      rw [kernelB_exact]
      simp only [true_and, ↓reduceIte, eMul_conj_self]
      simp [eMul, Int.mul_comm]
    rw [hDiag, sum6_norm_pack]
  · simp only [hb, ↓reduceIte]
    refine sum6_eAdd_all_zero _ (fun a1 => sum6_eAdd_all_zero _ (fun a2 => ?_))
    rw [kernelB_exact]
    simp [hb, eMul_zeroR]

private def kernelG (g1 g2 a1 a2 : Fin 6) : EisenInt :=
  sum6 eAdd fun b => sum6 eAdd fun h => eMul (T_ame46 a1 b g1 h) (eConj (T_ame46 a2 b g2 h))

private def kernelG6 (g1 g2 a1 a2 : Fin 6) : EisenInt :=
  sum6 eAdd fun b =>
    let h : Fin 6 := ⟨(a1.val + b.val + g1.val) % 6, Nat.mod_lt _ (by omega)⟩
    eMul (T_ame46 a1 b g1 h) (eConj (T_ame46 a2 b g2 h))

private theorem kernelG_eq_sparse (g1 g2 a1 a2 : Fin 6) :
    kernelG g1 g2 a1 a2 = kernelG6 g1 g2 a1 a2 := by
  unfold kernelG kernelG6
  congr 1
  funext b
  let h0 : Fin 6 := ⟨(a1.val + b.val + g1.val) % 6, Nat.mod_lt _ (by omega)⟩
  refine sum6_eAdd_zero_else _ h0 (fun h hh => ?_)
  have hNe : h.val ≠ (a1.val + b.val + g1.val) % 6 := fun heq => hh (Fin.ext heq)
  simp [T_ame46, hNe, eMul_zeroL]

private theorem kernelG6_exact :
    ∀ g1 g2 a1 a2 : Fin 6,
      kernelG6 g1 g2 a1 a2 = if g1 = g2 ∧ a1 = a2 then ⟨36, 0⟩ else eZero := by
  decide

private theorem kernelG_exact (g1 g2 a1 a2 : Fin 6) :
    kernelG g1 g2 a1 a2 = if g1 = g2 ∧ a1 = a2 then ⟨36, 0⟩ else eZero := by
  rw [kernelG_eq_sparse, kernelG6_exact]

private theorem rhoShardG_factor (c : Fin 6 → EisenInt) (g1 g2 : Fin 6) :
    rhoShardG c g1 g2 =
      sum6 eAdd (fun a1 => sum6 eAdd (fun a2 => eMul (eMul (c a1) (eConj (c a2))) (kernelG g1 g2 a1 a2))) := by
  unfold rhoShardG holoEncode
  have h1 :
      (sum6 eAdd fun b => sum6 eAdd fun h =>
        eMul (sum6 eAdd fun a1 => eMul (c a1) (T_ame46 a1 b g1 h))
             (eConj (sum6 eAdd fun a2 => eMul (c a2) (T_ame46 a2 b g2 h)))) =
      (sum6 eAdd fun b => sum6 eAdd fun h =>
        sum6 eAdd fun a1 => sum6 eAdd fun a2 =>
          eMul (eMul (c a1) (eConj (c a2))) (eMul (T_ame46 a1 b g1 h) (eConj (T_ame46 a2 b g2 h)))) := by
    congr 1; funext b; congr 1; funext h
    rw [sum6_eConj, sum6_mul_right]
    congr 1; funext a1
    rw [sum6_mul_left]
    congr 1; funext a2
    rw [eConj_mul, ← eMul_assoc, eMul_assoc (c a1) (T_ame46 a1 b g1 h) (eConj (c a2)),
        eMul_comm (T_ame46 a1 b g1 h) (eConj (c a2)), ← eMul_assoc, eMul_assoc (eMul (c a1) (eConj (c a2)))]
  rw [h1]
  rw [sum6_4_swap (fun b h a1 a2 =>
    eMul (eMul (c a1) (eConj (c a2))) (eMul (T_ame46 a1 b g1 h) (eConj (T_ame46 a2 b g2 h))))]
  congr 1; funext a1
  congr 1; funext a2
  unfold kernelG
  have hPull :
      (sum6 eAdd fun b => sum6 eAdd fun h =>
        eMul (eMul (c a1) (eConj (c a2))) (eMul (T_ame46 a1 b g1 h) (eConj (T_ame46 a2 b g2 h)))) =
      (sum6 eAdd fun b =>
        eMul (eMul (c a1) (eConj (c a2))) (sum6 eAdd fun h => eMul (T_ame46 a1 b g1 h) (eConj (T_ame46 a2 b g2 h)))) := by
    congr 1; funext b; rw [sum6_mul_left]
  rw [hPull, sum6_mul_left]

/-- Exact 1-shard reduced density matrix on shard `G` equals maximally mixed `36 * ||c||^2 I_6`. -/
theorem holo_ame46_zero_leakage_G (c : Fin 6 → EisenInt) (g1 g2 : Fin 6) :
    rhoShardG c g1 g2 = if g1 = g2 then ⟨36 * normSum6 c, 0⟩ else eZero := by
  rw [rhoShardG_factor]
  by_cases hg : g1 = g2
  · simp only [hg, ↓reduceIte]
    have hDiag :
        (sum6 eAdd fun a1 => sum6 eAdd fun a2 =>
          eMul (eMul (c a1) (eConj (c a2))) (kernelG g2 g2 a1 a2)) =
        sum6 eAdd fun a1 => ⟨36 * eNorm (c a1), 0⟩ := by
      congr 1; funext a1
      rw [sum6_eAdd_zero_else _ a1 (fun a2 ha2 => by
        rw [kernelG_exact]
        simp [ha2.symm, eMul_zeroR])]
      rw [kernelG_exact]
      simp only [true_and, ↓reduceIte, eMul_conj_self]
      simp [eMul, Int.mul_comm]
    rw [hDiag, sum6_norm_pack]
  · simp only [hg, ↓reduceIte]
    refine sum6_eAdd_all_zero _ (fun a1 => sum6_eAdd_all_zero _ (fun a2 => ?_))
    rw [kernelG_exact]
    simp [hg, eMul_zeroR]

private def kernelH (h1 h2 a1 a2 : Fin 6) : EisenInt :=
  sum6 eAdd fun b => sum6 eAdd fun g => eMul (T_ame46 a1 b g h1) (eConj (T_ame46 a2 b g h2))

private def kernelH6 (h1 h2 a1 a2 : Fin 6) : EisenInt :=
  sum6 eAdd fun b =>
    let g : Fin 6 := ⟨(6 + h1.val - (a1.val + b.val) % 6) % 6, Nat.mod_lt _ (by omega)⟩
    eMul (T_ame46 a1 b g h1) (eConj (T_ame46 a2 b g h2))

private theorem mod_add_sub6 (a b g h : Fin 6) :
    h.val ≠ (a.val + b.val + g.val) % 6 → g.val ≠ (6 + h.val - (a.val + b.val) % 6) % 6 := by
  intro h1 h2
  have ha := a.isLt
  have hb := b.isLt
  have hg := g.isLt
  have hh := h.isLt
  omega

private theorem kernelH_eq_sparse (h1 h2 a1 a2 : Fin 6) :
    kernelH h1 h2 a1 a2 = kernelH6 h1 h2 a1 a2 := by
  unfold kernelH kernelH6
  congr 1
  funext b
  let g0 : Fin 6 := ⟨(6 + h1.val - (a1.val + b.val) % 6) % 6, Nat.mod_lt _ (by omega)⟩
  refine sum6_eAdd_zero_else _ g0 (fun g hg => ?_)
  have hNeG : g.val ≠ (6 + h1.val - (a1.val + b.val) % 6) % 6 := fun heq => hg (Fin.ext heq)
  have hNeH : h1.val ≠ (a1.val + b.val + g.val) % 6 := fun heq => hNeG (by
    have := a1.isLt; have := b.isLt; have := g.isLt; have := h1.isLt; omega)
  simp [T_ame46, hNeH, eMul_zeroL]

private theorem kernelH6_exact :
    ∀ h1 h2 a1 a2 : Fin 6,
      kernelH6 h1 h2 a1 a2 = if h1 = h2 ∧ a1 = a2 then ⟨36, 0⟩ else eZero := by
  decide

private theorem kernelH_exact (h1 h2 a1 a2 : Fin 6) :
    kernelH h1 h2 a1 a2 = if h1 = h2 ∧ a1 = a2 then ⟨36, 0⟩ else eZero := by
  rw [kernelH_eq_sparse, kernelH6_exact]

private theorem rhoShardH_factor (c : Fin 6 → EisenInt) (h1 h2 : Fin 6) :
    rhoShardH c h1 h2 =
      sum6 eAdd (fun a1 => sum6 eAdd (fun a2 => eMul (eMul (c a1) (eConj (c a2))) (kernelH h1 h2 a1 a2))) := by
  unfold rhoShardH holoEncode
  have hStep1 :
      (sum6 eAdd fun b => sum6 eAdd fun g =>
        eMul (sum6 eAdd fun a1 => eMul (c a1) (T_ame46 a1 b g h1))
             (eConj (sum6 eAdd fun a2 => eMul (c a2) (T_ame46 a2 b g h2)))) =
      (sum6 eAdd fun b => sum6 eAdd fun g =>
        sum6 eAdd fun a1 => sum6 eAdd fun a2 =>
          eMul (eMul (c a1) (eConj (c a2))) (eMul (T_ame46 a1 b g h1) (eConj (T_ame46 a2 b g h2)))) := by
    congr 1; funext b; congr 1; funext g
    rw [sum6_eConj, sum6_mul_right]
    congr 1; funext a1
    rw [sum6_mul_left]
    congr 1; funext a2
    rw [eConj_mul, ← eMul_assoc, eMul_assoc (c a1) (T_ame46 a1 b g h1) (eConj (c a2)),
        eMul_comm (T_ame46 a1 b g h1) (eConj (c a2)), ← eMul_assoc, eMul_assoc (eMul (c a1) (eConj (c a2)))]
  rw [hStep1]
  rw [sum6_4_swap (fun b g a1 a2 =>
    eMul (eMul (c a1) (eConj (c a2))) (eMul (T_ame46 a1 b g h1) (eConj (T_ame46 a2 b g h2))))]
  congr 1; funext a1
  congr 1; funext a2
  unfold kernelH
  have hPull :
      (sum6 eAdd fun b => sum6 eAdd fun g =>
        eMul (eMul (c a1) (eConj (c a2))) (eMul (T_ame46 a1 b g h1) (eConj (T_ame46 a2 b g h2)))) =
      (sum6 eAdd fun b =>
        eMul (eMul (c a1) (eConj (c a2))) (sum6 eAdd fun g => eMul (T_ame46 a1 b g h1) (eConj (T_ame46 a2 b g h2)))) := by
    congr 1; funext b; rw [sum6_mul_left]
  rw [hPull, sum6_mul_left]

/-- Exact 1-shard reduced density matrix on shard `H` equals maximally mixed `36 * ||c||^2 I_6`. -/
theorem holo_ame46_zero_leakage_H (c : Fin 6 → EisenInt) (h1 h2 : Fin 6) :
    rhoShardH c h1 h2 = if h1 = h2 then ⟨36 * normSum6 c, 0⟩ else eZero := by
  rw [rhoShardH_factor]
  by_cases hh : h1 = h2
  · simp only [hh, ↓reduceIte]
    have hDiag :
        (sum6 eAdd fun a1 => sum6 eAdd fun a2 =>
          eMul (eMul (c a1) (eConj (c a2))) (kernelH h2 h2 a1 a2)) =
        sum6 eAdd fun a1 => ⟨36 * eNorm (c a1), 0⟩ := by
      congr 1; funext a1
      rw [sum6_eAdd_zero_else _ a1 (fun a2 ha2 => by
        rw [kernelH_exact]
        simp [ha2.symm, eMul_zeroR])]
      rw [kernelH_exact]
      simp only [true_and, ↓reduceIte, eMul_conj_self]
      simp [eMul, Int.mul_comm]
    rw [hDiag, sum6_norm_pack]
  · simp only [hh, ↓reduceIte]
    refine sum6_eAdd_all_zero _ (fun a1 => sum6_eAdd_all_zero _ (fun a2 => ?_))
    rw [kernelH_exact]
    simp [hh, eMul_zeroR]

private def recKernelB (a b b_env a' : Fin 6) : EisenInt :=
  sum6 eAdd fun g => sum6 eAdd fun h => eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b_env g h)

private def recKernelB6 (a b b_env a' : Fin 6) : EisenInt :=
  sum6 eAdd fun g =>
    let h : Fin 6 := ⟨(a.val + b.val + g.val) % 6, Nat.mod_lt _ (by omega)⟩
    eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b_env g h)

private theorem recKernelB_eq_sparse (a b b_env a' : Fin 6) :
    recKernelB a b b_env a' = recKernelB6 a b b_env a' := by
  unfold recKernelB recKernelB6
  congr 1
  funext g
  let h0 : Fin 6 := ⟨(a.val + b.val + g.val) % 6, Nat.mod_lt _ (by omega)⟩
  refine sum6_eAdd_zero_else _ h0 (fun h hh => ?_)
  have hNe : h.val ≠ (a.val + b.val + g.val) % 6 := fun heq => hh (Fin.ext heq)
  simp [T_ame46, hNe, eConj_zero, eMul_zeroL]

private theorem recKernelB6_exact :
    ∀ a b b_env a' : Fin 6,
      recKernelB6 a b b_env a' = if a = a' ∧ b = b_env then ⟨36, 0⟩ else eZero := by
  decide

private theorem recKernelB_exact (a b b_env a' : Fin 6) :
    recKernelB a b b_env a' = if a = a' ∧ b = b_env then ⟨36, 0⟩ else eZero := by
  rw [recKernelB_eq_sparse, recKernelB6_exact]

/-- Exact 2-of-3 erasure recovery using surviving shards `(G, H)` when shard `B` is erased. -/
theorem holo_ame46_recover_erase_B (c : Fin 6 → EisenInt) (a b b_env : Fin 6) :
    recoverEraseB c a b b_env = if b = b_env then eSmul 36 (c a) else eZero := by
  unfold recoverEraseB holoEncode
  have h1 :
      (sum6 eAdd fun g => sum6 eAdd fun h =>
        eMul (eConj (T_ame46 a b g h)) (sum6 eAdd fun a' => eMul (c a') (T_ame46 a' b_env g h))) =
      sum6 eAdd fun a' => eMul (c a') (recKernelB a b b_env a') := by
    have hDist :
        (sum6 eAdd fun g => sum6 eAdd fun h =>
          eMul (eConj (T_ame46 a b g h)) (sum6 eAdd fun a' => eMul (c a') (T_ame46 a' b_env g h))) =
        (sum6 eAdd fun g => sum6 eAdd fun h =>
          sum6 eAdd fun a' => eMul (c a') (eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b_env g h))) := by
      congr 1; funext g; congr 1; funext h
      rw [sum6_mul_left]
      congr 1; funext a'
      rw [← eMul_assoc, eMul_comm (eConj (T_ame46 a b g h)) (c a'), eMul_assoc]
    rw [hDist]
    have hSw :
        (sum6 eAdd fun g => sum6 eAdd fun h => sum6 eAdd fun a' =>
          eMul (c a') (eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b_env g h))) =
        (sum6 eAdd fun g => sum6 eAdd fun a' => sum6 eAdd fun h =>
          eMul (c a') (eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b_env g h))) := by
      congr 1; funext g; exact sum6_swap _
    rw [hSw, sum6_swap]
    congr 1; funext a'
    unfold recKernelB
    have hPull :
        (sum6 eAdd fun g => sum6 eAdd fun h =>
          eMul (c a') (eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b_env g h))) =
        (sum6 eAdd fun g => eMul (c a') (sum6 eAdd fun h => eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b_env g h))) := by
      congr 1; funext g; rw [sum6_mul_left]
    rw [hPull, sum6_mul_left]
  rw [h1]
  by_cases hb : b = b_env
  · simp only [hb, ↓reduceIte]
    rw [sum6_eAdd_zero_else _ a (fun a' ha' => by
      rw [recKernelB_exact]
      simp [ha'.symm, eMul_zeroR])]
    rw [recKernelB_exact]
    simp only [and_self, ↓reduceIte, eMul_36]
  · simp only [hb, ↓reduceIte]
    refine sum6_eAdd_all_zero _ (fun a' => ?_)
    rw [recKernelB_exact]
    simp [hb, eMul_zeroR]

private def recKernelG (a g g_env a' : Fin 6) : EisenInt :=
  sum6 eAdd fun b => sum6 eAdd fun h => eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b g_env h)

private def recKernelG6 (a g g_env a' : Fin 6) : EisenInt :=
  sum6 eAdd fun b =>
    let h : Fin 6 := ⟨(a.val + b.val + g.val) % 6, Nat.mod_lt _ (by omega)⟩
    eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b g_env h)

private theorem recKernelG_eq_sparse (a g g_env a' : Fin 6) :
    recKernelG a g g_env a' = recKernelG6 a g g_env a' := by
  unfold recKernelG recKernelG6
  congr 1
  funext b
  let h0 : Fin 6 := ⟨(a.val + b.val + g.val) % 6, Nat.mod_lt _ (by omega)⟩
  refine sum6_eAdd_zero_else _ h0 (fun h hh => ?_)
  have hNe : h.val ≠ (a.val + b.val + g.val) % 6 := fun heq => hh (Fin.ext heq)
  simp [T_ame46, hNe, eConj_zero, eMul_zeroL]

private theorem recKernelG6_exact :
    ∀ a g g_env a' : Fin 6,
      recKernelG6 a g g_env a' = if a = a' ∧ g = g_env then ⟨36, 0⟩ else eZero := by
  decide

private theorem recKernelG_exact (a g g_env a' : Fin 6) :
    recKernelG a g g_env a' = if a = a' ∧ g = g_env then ⟨36, 0⟩ else eZero := by
  rw [recKernelG_eq_sparse, recKernelG6_exact]

/-- Exact 2-of-3 erasure recovery using surviving shards `(B, H)` when shard `G` is erased. -/
theorem holo_ame46_recover_erase_G (c : Fin 6 → EisenInt) (a g g_env : Fin 6) :
    recoverEraseG c a g g_env = if g = g_env then eSmul 36 (c a) else eZero := by
  unfold recoverEraseG holoEncode
  have h1 :
      (sum6 eAdd fun b => sum6 eAdd fun h =>
        eMul (eConj (T_ame46 a b g h)) (sum6 eAdd fun a' => eMul (c a') (T_ame46 a' b g_env h))) =
      sum6 eAdd fun a' => eMul (c a') (recKernelG a g g_env a') := by
    have hDist :
        (sum6 eAdd fun b => sum6 eAdd fun h =>
          eMul (eConj (T_ame46 a b g h)) (sum6 eAdd fun a' => eMul (c a') (T_ame46 a' b g_env h))) =
        (sum6 eAdd fun b => sum6 eAdd fun h =>
          sum6 eAdd fun a' => eMul (c a') (eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b g_env h))) := by
      congr 1; funext b; congr 1; funext h
      rw [sum6_mul_left]
      congr 1; funext a'
      rw [← eMul_assoc, eMul_comm (eConj (T_ame46 a b g h)) (c a'), eMul_assoc]
    rw [hDist]
    have hSw :
        (sum6 eAdd fun b => sum6 eAdd fun h => sum6 eAdd fun a' =>
          eMul (c a') (eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b g_env h))) =
        (sum6 eAdd fun b => sum6 eAdd fun a' => sum6 eAdd fun h =>
          eMul (c a') (eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b g_env h))) := by
      congr 1; funext b; exact sum6_swap _
    rw [hSw, sum6_swap]
    congr 1; funext a'
    unfold recKernelG
    have hPull :
        (sum6 eAdd fun b => sum6 eAdd fun h =>
          eMul (c a') (eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b g_env h))) =
        (sum6 eAdd fun b => eMul (c a') (sum6 eAdd fun h => eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b g_env h))) := by
      congr 1; funext b; rw [sum6_mul_left]
    rw [hPull, sum6_mul_left]
  rw [h1]
  by_cases hg : g = g_env
  · simp only [hg, ↓reduceIte]
    rw [sum6_eAdd_zero_else _ a (fun a' ha' => by
      rw [recKernelG_exact]
      simp [ha'.symm, eMul_zeroR])]
    rw [recKernelG_exact]
    simp only [and_self, ↓reduceIte, eMul_36]
  · simp only [hg, ↓reduceIte]
    refine sum6_eAdd_all_zero _ (fun a' => ?_)
    rw [recKernelG_exact]
    simp [hg, eMul_zeroR]

private def recKernelH (a h h_env a' : Fin 6) : EisenInt :=
  sum6 eAdd fun b => sum6 eAdd fun g => eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b g h_env)

private def recKernelH6 (a h h_env a' : Fin 6) : EisenInt :=
  sum6 eAdd fun b =>
    let g : Fin 6 := ⟨(6 + h.val - (a.val + b.val) % 6) % 6, Nat.mod_lt _ (by omega)⟩
    eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b g h_env)

private theorem recKernelH_eq_sparse (a h h_env a' : Fin 6) :
    recKernelH a h h_env a' = recKernelH6 a h h_env a' := by
  unfold recKernelH recKernelH6
  congr 1
  funext b
  let g0 : Fin 6 := ⟨(6 + h.val - (a.val + b.val) % 6) % 6, Nat.mod_lt _ (by omega)⟩
  refine sum6_eAdd_zero_else _ g0 (fun g hg => ?_)
  have hNeG : g.val ≠ (6 + h.val - (a.val + b.val) % 6) % 6 := fun heq => hg (Fin.ext heq)
  have hNeH : h.val ≠ (a.val + b.val + g.val) % 6 := fun heq => hNeG (by
    have := a.isLt; have := b.isLt; have := g.isLt; have := h.isLt; omega)
  simp [T_ame46, hNeH, eConj_zero, eMul_zeroL]

private theorem recKernelH6_exact :
    ∀ a h h_env a' : Fin 6,
      recKernelH6 a h h_env a' = if a = a' ∧ h = h_env then ⟨36, 0⟩ else eZero := by
  decide

private theorem recKernelH_exact (a h h_env a' : Fin 6) :
    recKernelH a h h_env a' = if a = a' ∧ h = h_env then ⟨36, 0⟩ else eZero := by
  rw [recKernelH_eq_sparse, recKernelH6_exact]

/-- Exact 2-of-3 erasure recovery using surviving shards `(B, G)` when shard `H` is erased. -/
theorem holo_ame46_recover_erase_H (c : Fin 6 → EisenInt) (a h h_env : Fin 6) :
    recoverEraseH c a h h_env = if h = h_env then eSmul 36 (c a) else eZero := by
  unfold recoverEraseH holoEncode
  have h1 :
      (sum6 eAdd fun b => sum6 eAdd fun g =>
        eMul (eConj (T_ame46 a b g h)) (sum6 eAdd fun a' => eMul (c a') (T_ame46 a' b g h_env))) =
      sum6 eAdd fun a' => eMul (c a') (recKernelH a h h_env a') := by
    have hDist :
        (sum6 eAdd fun b => sum6 eAdd fun g =>
          eMul (eConj (T_ame46 a b g h)) (sum6 eAdd fun a' => eMul (c a') (T_ame46 a' b g h_env))) =
        (sum6 eAdd fun b => sum6 eAdd fun g =>
          sum6 eAdd fun a' => eMul (c a') (eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b g h_env))) := by
      congr 1; funext b; congr 1; funext g
      rw [sum6_mul_left]
      congr 1; funext a'
      rw [← eMul_assoc, eMul_comm (eConj (T_ame46 a b g h)) (c a'), eMul_assoc]
    rw [hDist]
    have hSw :
        (sum6 eAdd fun b => sum6 eAdd fun g => sum6 eAdd fun a' =>
          eMul (c a') (eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b g h_env))) =
        (sum6 eAdd fun b => sum6 eAdd fun a' => sum6 eAdd fun g =>
          eMul (c a') (eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b g h_env))) := by
      congr 1; funext b; exact sum6_swap _
    rw [hSw, sum6_swap]
    congr 1; funext a'
    unfold recKernelH
    have hPull :
        (sum6 eAdd fun b => sum6 eAdd fun g =>
          eMul (c a') (eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b g h_env))) =
        (sum6 eAdd fun b => eMul (c a') (sum6 eAdd fun g => eMul (eConj (T_ame46 a b g h)) (T_ame46 a' b g h_env))) := by
      congr 1; funext b; rw [sum6_mul_left]
    rw [hPull, sum6_mul_left]
  rw [h1]
  by_cases hh : h = h_env
  · simp only [hh, ↓reduceIte]
    rw [sum6_eAdd_zero_else _ a (fun a' ha' => by
      rw [recKernelH_exact]
      simp [ha'.symm, eMul_zeroR])]
    rw [recKernelH_exact]
    simp only [and_self, ↓reduceIte, eMul_36]
  · simp only [hh, ↓reduceIte]
    refine sum6_eAdd_all_zero _ (fun a' => ?_)
    rw [recKernelH_exact]
    simp [hh, eMul_zeroR]

/-! ## 5. Routable Superposed Interference Index (`cdDB` Pointer-Mux Convergence) -/

def srouteEncode8 (nextHop payload : Fin 8 → Int) (slot : Fin 8) : GaussInt :=
  ⟨sframeEncode8 nextHop slot, sframeEncode8 payload slot⟩

def srouteProject8 (frame : Fin 8 → GaussInt) (key : Fin 8) : GaussInt :=
  ⟨sframeProject8 (fun s => (frame s).re) key, sframeProject8 (fun s => (frame s).im) key⟩

theorem sroute8_exact_mux_projection (nextHop payload : Fin 8 → Int) (key : Fin 8) :
    srouteProject8 (srouteEncode8 nextHop payload) key =
      ⟨8 * nextHop key, 8 * payload key⟩ := by
  unfold srouteProject8 srouteEncode8
  simp only [sframe8_exact_projection]

theorem sroute8_two_hop_link_exact (nextHop : Fin 8 → Fin 8) (payload : Fin 8 → Int)
    (start : Fin 8) :
    let frame := srouteEncode8 (fun k => (nextHop k).val) payload
    (srouteProject8 frame start).re = 8 * (nextHop start).val ∧
      (srouteProject8 frame (nextHop start)).im = 8 * payload (nextHop start) := by
  dsimp only
  rw [sroute8_exact_mux_projection, sroute8_exact_mux_projection]
  exact ⟨rfl, rfl⟩

theorem sroute8_additive_route_update (f1 f2 : Fin 8 → GaussInt) (key : Fin 8) :
    srouteProject8 (fun s => f1 s + f2 s) key =
      srouteProject8 f1 key + srouteProject8 f2 key := by
  unfold srouteProject8
  have hRe : (fun s => (f1 s + f2 s).re) = (fun s => (f1 s).re + (f2 s).re) := by
    funext s
    rw [gAdd_def]
    rfl
  have hIm : (fun s => (f1 s + f2 s).im) = (fun s => (f1 s).im + (f2 s).im) := by
    funext s
    rw [gAdd_def]
    rfl
  rw [hRe, hIm, sframe8_linear_superposition, sframe8_linear_superposition, gAdd_def]
  rfl

/-! ## 6. Combinatorial Rank, Integer Orthogonal Pursuit & Amortized Generative Priors -/

def binom : Nat → Nat → Nat
  | _, 0         => 1
  | 0, _ + 1     => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_pascal_downward (n k : Nat) :
    binom n (k + 1) = binom (n + 1) (k + 1) - binom n k := by
  simp [binom]

theorem binom_le_pow2 (n k : Nat) : binom n k ≤ 2 ^ n := by
  induction n generalizing k with
  | zero =>
    cases k <;> simp [binom]
  | succ n ih =>
    cases k with
    | zero =>
      simp only [binom]
      exact Nat.one_le_pow _ _ (by decide)
    | succ k =>
      simp only [binom, Nat.pow_succ]
      have h1 := ih k
      have h2 := ih (k + 1)
      omega

theorem turbo_ddcm_signed_subset_bound (n m bits : Nat) (h : binom n m ≤ 2 ^ bits) :
    binom n m * 2 ^ m ≤ 2 ^ (bits + m) := by
  calc
    binom n m * 2 ^ m ≤ 2 ^ bits * 2 ^ m := Nat.mul_le_mul_right (2 ^ m) h
    _ = 2 ^ (bits + m) := (Nat.pow_add 2 bits m).symm

theorem omp_signed_step_energy_monotone (normSqR innerRU normSqU g : Int)
    (hOpt : 0 ≤ g ∧ normSqU * g ≤ 2 * innerRU) :
    normSqR - 2 * g * innerRU + g * g * normSqU ≤ normSqR := by
  have hScaled : g * (normSqU * g) ≤ g * (2 * innerRU) :=
    Int.mul_le_mul_of_nonneg_left hOpt.2 hOpt.1
  have hL : g * g * normSqU = g * (normSqU * g) := by
    rw [Int.mul_assoc, Int.mul_comm g normSqU]
  have hR : 2 * g * innerRU = g * (2 * innerRU) := by
    rw [Int.mul_comm 2 g, Int.mul_assoc]
  omega

theorem omp_signed_step_strict_decrease (normSqR innerRU normSqU g : Int)
    (hG : 1 ≤ g) (hStrict : normSqU * g < 2 * innerRU) :
    normSqR - 2 * g * innerRU + g * g * normSqU < normSqR := by
  have hPos : (0 : Int) < g := by omega
  have hScaled : g * (normSqU * g) < g * (2 * innerRU) :=
    Int.mul_lt_mul_of_pos_left hStrict hPos
  have hL : g * g * normSqU = g * (normSqU * g) := by
    rw [Int.mul_assoc, Int.mul_comm g normSqU]
  have hR : 2 * g * innerRU = g * (2 * innerRU) := by
    rw [Int.mul_comm 2 g, Int.mul_assoc]
  omega

theorem generative_prior_amortized_breakeven (mGen mBase bGen bBase nClips : Nat)
    (hSave : bGen < bBase) (_hModel : mBase ≤ mGen) :
    (mGen + nClips * bGen < mBase + nClips * bBase) ↔
      (mGen - mBase < nClips * (bBase - bGen)) := by
  have hSplit : nClips * bBase = nClips * bGen + nClips * (bBase - bGen) := by
    calc
      nClips * bBase = nClips * (bGen + (bBase - bGen)) := by congr 1; omega
      _ = nClips * bGen + nClips * (bBase - bGen) := Nat.mul_add _ _ _
  omega

theorem generative_prior_levin_kt_amortized_bound (mGen mBase bGen bBase tGen tBase nClips : Nat)
    (hSave : bGen < bBase) (hModel : mBase ≤ mGen) (hTime : tBase ≤ tGen)
    (hWin : mGen + nClips * (bGen + tGen) < mBase + nClips * (bBase + tBase)) :
    tGen - tBase < bBase - bGen ∧ mGen - mBase < nClips * ((bBase - bGen) - (tGen - tBase)) := by
  have hTimeLt : tGen - tBase < bBase - bGen := by
    by_cases hCmp : tGen - tBase < bBase - bGen
    · exact hCmp
    · exfalso
      have hGe : bBase + tBase ≤ bGen + tGen := by omega
      have hMul : nClips * (bBase + tBase) ≤ nClips * (bGen + tGen) :=
        Nat.mul_le_mul_left nClips hGe
      omega
  have hSplit : nClips * (bBase + tBase) =
      nClips * (bGen + tGen) + nClips * ((bBase - bGen) - (tGen - tBase)) := by
    calc
      nClips * (bBase + tBase)
          = nClips * ((bGen + tGen) + ((bBase - bGen) - (tGen - tBase))) := by
              congr 1; omega
      _ = nClips * (bGen + tGen) + nClips * ((bBase - bGen) - (tGen - tBase)) :=
            Nat.mul_add _ _ _
  exact ⟨hTimeLt, by omega⟩

/-! ## 7. Hidden Matching Cut-Rank Separation, Encoding Complexity Conservation & Bent Anti-Dual-Basis Floor -/

private def sumCompRank : List Nat → Nat
  | [] => 0
  | s :: rest => (s - 1) + sumCompRank rest

private def sumCompMaxEdges2 : List Nat → Nat
  | [] => 0
  | s :: rest => s * (s - 1) + sumCompMaxEdges2 rest

/-- Cut-rank triangular edge bound: any forest-rank `r = ∑ (s_c - 1)` graph has at most
    `r * (r + 1) / 2` edges (`2 * |E| ≤ r * (r + 1)`). -/
theorem component_edges_le_cut_rank_tri (sz : List Nat) (hpos : ∀ s ∈ sz, 1 ≤ s) :
    sumCompMaxEdges2 sz ≤ sumCompRank sz * (sumCompRank sz + 1) := by
  induction sz with
  | nil => simp [sumCompMaxEdges2, sumCompRank]
  | cons s rest ih =>
    have hs1 : 1 ≤ s := hpos s (by simp)
    have hrest := ih (fun t ht => hpos t (by simp [ht]))
    unfold sumCompMaxEdges2 sumCompRank
    let a := s - 1
    have hs : s = a + 1 := by omega
    have hStep : (a + 1) * a + sumCompRank rest * (sumCompRank rest + 1) ≤
        (a + sumCompRank rest) * (a + sumCompRank rest + 1) := by
      have hId : (a + 1) * a + sumCompRank rest * (sumCompRank rest + 1) +
          2 * a * sumCompRank rest = (a + sumCompRank rest) * (a + sumCompRank rest + 1) := by
        grind
      omega
    have h1 : s * (s - 1) = (a + 1) * a := by rw [hs]; simp
    change s * (s - 1) + sumCompMaxEdges2 rest ≤ (a + sumCompRank rest) * (a + sumCompRank rest + 1)
    omega

/-- Any `edges`-edge graph whose capacity bound `b*(b+1) < 2*edges` fails must have cut rank `b < r`. -/
theorem cut_rank_lower_bound_of_edges (edges r b : Nat)
    (hGraph : 2 * edges ≤ r * (r + 1)) (hSmall : b * (b + 1) < 2 * edges) :
    b < r := by
  by_cases hbr : b < r
  · exact hbr
  · exfalso
    have hrb : r ≤ b := by omega
    have hMono : r * (r + 1) ≤ b * (b + 1) :=
      Nat.mul_le_mul hrb (Nat.add_le_add_right hrb 1)
    omega

/-- Acyclic spanning-forest elimination structure on `n` vertices (`parent v < v`). -/
structure ForestElim (n : Nat) where
  parent : Fin n → Option (Fin n)
  acyclic : ∀ v u, parent v = some u → u.val < v.val

/-- Fixing the `c` root spins and all `r = n - c` forest-edge parities uniquely determines
    the entire `n`-bit history `x` (so each message matches at most `2^(n - r)` histories). -/
theorem forest_root_projection_injective {n : Nat} (F : ForestElim n) (x y : Fin n → Bool)
    (hRoots : ∀ v, F.parent v = none → x v = y v)
    (hEdges : ∀ v u, F.parent v = some u → (x v != x u) = (y v != y u)) :
    x = y := by
  funext v
  have hRec : ∀ k (hk : k < n), x ⟨k, hk⟩ = y ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      let vk : Fin n := ⟨k, hk⟩
      cases hp : F.parent vk with
      | none => exact hRoots vk hp
      | some u =>
        have hlt : u.val < k := F.acyclic vk u hp
        have huEq : x u = y u := ih u.val hlt u.isLt
        have he := hEdges vk u hp
        rw [huEq] at he
        cases hx : x vk <;> cases hy : y vk <;> cases hyu : y u <;> simp_all
  exact hRec v.val v.isLt

/-- Exact-answer Hidden Matching classical bit lower bound: any `b`-bit classical memory
    answering all `2^q - 1` masks across all `2^(2^q)` histories satisfies `2 * (2^q - 1) ≤ b * (b + 1)`,
    forcing `b = Ω(√n)` against `q = log2 n` qubits. -/
theorem hidden_matching_exact_classical_bit_lower_bound (q b r : Nat)
    (hRank : 2 * (2 ^ q - 1) ≤ r * (r + 1))
    (hCover : 2 ^ (2 ^ q) ≤ 2 ^ b * 2 ^ (2 ^ q - r))
    (hrLe : r ≤ 2 ^ q) :
    r ≤ b ∧ 2 * (2 ^ q - 1) ≤ b * (b + 1) := by
  have hPowSum : 2 ^ b * 2 ^ (2 ^ q - r) = 2 ^ (b + (2 ^ q - r)) := (Nat.pow_add 2 b (2 ^ q - r)).symm
  rw [hPowSum] at hCover
  have hExp : 2 ^ q ≤ b + (2 ^ q - r) := by
    by_cases hlt : b + (2 ^ q - r) < 2 ^ q
    · have hPowLt := Nat.pow_lt_pow_right (by decide : 1 < 2) hlt
      omega
    · omega
  have hrb : r ≤ b := by omega
  have hTri : r * (r + 1) ≤ b * (b + 1) :=
    Nat.mul_le_mul hrb (Nat.add_le_add_right hrb 1)
  exact ⟨hrb, Nat.le_trans hRank hTri⟩

/-- Minimal-scale strict separation (`q = 3, n = 8, N = 7`): any `3`-bit classical memory
    has cut rank `r ≥ 4`, solves at most `128 / 256` histories exactly, and achieves average
    success strictly bounded by `13 / 14 < 1`. -/
theorem hidden_matching_q3_classical_ceiling_13_14 (r exactCount totalCorrect : Nat)
    (hGraph : 2 * 7 ≤ r * (r + 1))
    (hExactBound : exactCount ≤ 8 * 2 ^ (8 - r))
    (hTotal : totalCorrect ≤ exactCount * 7 + (256 - exactCount) * 6) :
    4 ≤ r ∧ exactCount ≤ 128 ∧ totalCorrect ≤ 1664 ∧ totalCorrect * 14 ≤ 13 * (256 * 7) := by
  have hr4 : 4 ≤ r := by
    by_cases hr : 4 ≤ r
    · exact hr
    · exfalso
      have hle : r ≤ 3 := by omega
      have hmul : r * (r + 1) ≤ 3 * 4 := Nat.mul_le_mul hle (Nat.add_le_add_right hle 1)
      omega
  have hSub : 8 - r ≤ 4 := by omega
  have hPowLe : 2 ^ (8 - r) ≤ 2 ^ 4 := by
    by_cases hlt : 8 - r = 4
    · rw [hlt]
      exact Nat.le_refl _
    · have hlt' : 8 - r < 4 := by omega
      exact Nat.le_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt')
  have hExact128 : exactCount ≤ 128 := by
    have h8 : 8 * 2 ^ (8 - r) ≤ 8 * 2 ^ 4 := Nat.mul_le_mul_left 8 hPowLe
    have h128 : 8 * 2 ^ 4 = 128 := by decide
    omega
  have hTot1664 : totalCorrect ≤ 1664 := by
    have hE : exactCount ≤ 128 := hExact128
    omega
  refine ⟨hr4, hExact128, hTot1664, ?_⟩
  omega

/-- Universal exactness of the `q`-qubit phase superposition `|ψ_x⟩ = ∑ (-1)^{x_i} |i⟩`:
    for every `q`, every history `x`, and every mask `s`, rotating `(i, i ⊕ s)` produces
    constructive `(±2)^2 = 4` on the matching parity outcome and `0` on the opposite parity. -/
theorem hidden_matching_quantum_phase_exact_universal (q : Nat)
    (x : Fin (2 ^ q) → Bool) (s i : Fin (2 ^ q)) :
    let j : Fin (2 ^ q) := ⟨i.val ^^^ s.val, Nat.xor_lt_two_pow i.isLt s.isLt⟩
    let ψ : Fin (2 ^ q) → Int := fun k => if x k then -1 else 1
    (x i = x j → (ψ i + ψ j) * (ψ i + ψ j) = 4 ∧ (ψ i - ψ j) * (ψ i - ψ j) = 0) ∧
    (x i ≠ x j → (ψ i + ψ j) * (ψ i + ψ j) = 0 ∧ (ψ i - ψ j) * (ψ i - ψ j) = 4) := by
  dsimp only
  cases hxi : x i <;> cases hxj : x ⟨i.val ^^^ s.val, Nat.xor_lt_two_pow i.isLt s.isLt⟩ <;>
    simp

/-- Encoding Complexity Conservation: compressing `2^(n - 1)` equivalence classes of
    relational states into `log2 n` qubits cannot use fewer than `n - 1` description bits. -/
theorem superposition_encoding_description_lower_bound (n k : Nat) (_hn : 1 ≤ n)
    (hk : k < n - 1) (enc : Fin (2 ^ (n - 1)) → Fin (2 ^ k)) :
    ¬ Function.Injective enc :=
  pigeonhole_fin_nogo (2 ^ (n - 1)) (2 ^ k) (Nat.pow_lt_pow_right (by decide : 1 < 2) hk) enc

private def walshSign16 (k j : Fin 16) : Int :=
  let m := Nat.land k.val j.val
  if (((m >>> 3) + (m >>> 2) + (m >>> 1) + m) % 2) = 0 then 1 else -1

private def sum16 (f : Fin 16 → Int) : Int :=
  (List.finRange 16).foldl (fun acc i => acc + f i) 0

private def fwht16 (x : Fin 16 → Int) (k : Fin 16) : Int :=
  sum16 (fun j => walshSign16 k j * x j)

private def nnz16 (x : Fin 16 → Int) : Nat :=
  (List.finRange 16).foldl (fun acc i => if x i = 0 then acc else acc + 1) 0

private def bentVec16 (j : Fin 16) : Int :=
  if ((0x0356 >>> j.val) &&& 1) = 1 then -1 else 1

/-- Anti-Dual-Basis Floor (`Bent-1 0x0356`): unlike `waveVec8` which collapses to `nnz = 1`
    under FWHT, a Bent sign superposition has full `16/16` support in BOTH bases (`|W(a)| = 4`),
    so dual-basis encoding strictly loses to raw storage for any `bHdr > 0`. -/
theorem anti_dual_basis_bent4_mdl_floor (cSym bHdr : Nat) (hHdr : 0 < bHdr) :
    nnz16 bentVec16 = 16 ∧
      nnz16 (fwht16 bentVec16) = 16 ∧
      (∀ a : Fin 16, (fwht16 bentVec16 a).natAbs = 4) ∧
      nnz16 bentVec16 * cSym < bHdr + nnz16 (fwht16 bentVec16) * cSym := by
  have h1 : nnz16 bentVec16 = 16 := by decide
  have h2 : nnz16 (fwht16 bentVec16) = 16 := by decide
  have h3 : ∀ a : Fin 16, (fwht16 bentVec16 a).natAbs = 4 := by decide
  refine ⟨h1, h2, h3, ?_⟩
  rw [h1, h2]
  omega

/-! ## 8. Basis-Symmetry Specificity, Complex Imaginarity Time-Arrow & Iso-Spectral Phase Fiber -/

/-- Squared norm `re^2 + im^2` of a `GaussInt` amplitude. -/
def gNormSq (z : GaussInt) : Int :=
  z.re * z.re + z.im * z.im

private def walshSign4 (k j : Fin 4) : Int :=
  let m := Nat.land k.val j.val
  if (((m >>> 1) + m) % 2) = 0 then 1 else -1

private def fwht4 (x : Fin 4 → Int) (k : Fin 4) : Int :=
  walshSign4 k 0 * x 0 + walshSign4 k 1 * x 1 + walshSign4 k 2 * x 2 + walshSign4 k 3 * x 3

private def cycShift4 (s : Fin 4) (x : Fin 4 → Int) (t : Fin 4) : Int :=
  x ⟨(t.val + (4 - s.val)) % 4, Nat.mod_lt _ (by decide)⟩

private def cycRev4 (x : Fin 4 → Int) (t : Fin 4) : Int :=
  x ⟨(4 - t.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Exact 4-point DFT over `GaussInt` (`Z[i]`). -/
def dft4G (x : Fin 4 → Int) (k : Fin 4) : GaussInt :=
  match k.val with
  | 0 => ⟨x 0 + x 1 + x 2 + x 3, 0⟩
  | 1 => ⟨x 0 - x 2, x 3 - x 1⟩
  | 2 => ⟨x 0 - x 1 + x 2 - x 3, 0⟩
  | _ => ⟨x 0 - x 2, x 1 - x 3⟩

/-- 4-point DFT power spectrum `|X(k)|^2`. -/
def power4G (x : Fin 4 → Int) (k : Fin 4) : Int :=
  gNormSq (dft4G x k)

/-- Exact 3rd-order Bispectrum `B_x(k1, k2) = X(k1) * X(k2) * conj(X(k1 + k2))` over `GaussInt`. -/
def bispec4G (x : Fin 4 → Int) (k1 k2 : Fin 4) : GaussInt :=
  dft4G x k1 * dft4G x k2 * GaussInt.conj (dft4G x ⟨(k1.val + k2.val) % 4, Nat.mod_lt _ (by decide)⟩)

private def powNegIG (m : Fin 4) : GaussInt :=
  match m.val with
  | 0 => ⟨1, 0⟩
  | 1 => ⟨0, -1⟩
  | 2 => ⟨-1, 0⟩
  | _ => ⟨0, 1⟩

private def bentOrth16 (j : Fin 16) : Int :=
  if ((0xd222 >>> j.val) &&& 1) = 1 then -1 else 1

private def xorAutocorr16 (x : Fin 16 → Int) (s : Fin 16) : Int :=
  sum16 (fun j => x j * x ⟨(j.val ^^^ s.val) % 16, Nat.mod_lt _ (by decide)⟩)

/-- Phase-signed amplitude vector `i ↦ (-1)^{bits i} * A i`. -/
def phaseSignVec {m : Nat} (A : Fin m → Int) (bits : Fin m → Bool) : Fin m → Int :=
  fun i => (if bits i then -1 else 1) * A i

/-- Basis-symmetry specificity: Walsh-4 lacks cyclic time-shift invariance (`9 ≠ 1` on mode 2),
    whereas cyclic DFT-4 power spectrum is strictly invariant under cyclic shifts. -/
theorem walsh4_not_cyclic_time_shift_invariant :
    let x : Fin 4 → Int := fun t => match t.val with | 0 => 1 | 1 => 2 | _ => 0
    let xs := cycShift4 1 x
    (∀ k : Fin 4, power4G xs k = power4G x k) ∧
      fwht4 x 2 * fwht4 x 2 = 9 ∧
      fwht4 xs 2 * fwht4 xs 2 = 1 ∧
      fwht4 x 2 * fwht4 x 2 ≠ fwht4 xs 2 * fwht4 xs 2 := by
  decide

private theorem fin4_cases_st : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  decide

private theorem butterfly2_sq (a b : Int) :
    (a + b) * (a + b) + (a - b) * (a - b) = 2 * (a * a + b * b) := by
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  have hba : b * a = a * b := Int.mul_comm b a
  omega

private theorem dft4G_rev_conj (x : Fin 4 → Int) (k : Fin 4) :
    dft4G (cycRev4 x) k = GaussInt.conj (dft4G x k) := by
  rcases fin4_cases_st k with rfl | rfl | rfl | rfl
  · change (⟨x 0 + x 3 + x 2 + x 1, 0⟩ : GaussInt) = ⟨x 0 + x 1 + x 2 + x 3, -0⟩
    congr 1; omega
  · change (⟨x 0 - x 2, x 1 - x 3⟩ : GaussInt) = ⟨x 0 - x 2, -(x 3 - x 1)⟩
    congr 1; omega
  · change (⟨x 0 - x 3 + x 2 - x 1, 0⟩ : GaussInt) = ⟨x 0 - x 1 + x 2 - x 3, -0⟩
    congr 1; omega
  · change (⟨x 0 - x 2, x 3 - x 1⟩ : GaussInt) = ⟨x 0 - x 2, -(x 1 - x 3)⟩
    congr 1; omega

/-- Complex DFT imaginarity is necessary and sufficient for broken time-reversal symmetry,
    while exact Parseval conservation holds and `|X(k)|^2` stays blind to reversal. -/
theorem dft4_gint_imaginarity_iff_time_asymmetry (x : Fin 4 → Int) :
    (power4G x 0 + power4G x 1 + power4G x 2 + power4G x 3 =
        4 * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3)) ∧
      (∀ k : Fin 4, dft4G (cycRev4 x) k = GaussInt.conj (dft4G x k) ∧
        power4G (cycRev4 x) k = power4G x k) ∧
      ((∀ k : Fin 4, (dft4G x k).im = 0) ↔ (∀ t : Fin 4, cycRev4 x t = x t)) := by
  refine ⟨?_, ?_, ?_⟩
  · have hp0 : power4G x 0 = (x 0 + x 1 + x 2 + x 3) * (x 0 + x 1 + x 2 + x 3) := by
      change (x 0 + x 1 + x 2 + x 3) * (x 0 + x 1 + x 2 + x 3) + 0 * 0 = _
      omega
    have hp1 : power4G x 1 = (x 0 - x 2) * (x 0 - x 2) + (x 3 - x 1) * (x 3 - x 1) := rfl
    have hp2 : power4G x 2 = (x 0 - x 1 + x 2 - x 3) * (x 0 - x 1 + x 2 - x 3) := by
      change (x 0 - x 1 + x 2 - x 3) * (x 0 - x 1 + x 2 - x 3) + 0 * 0 = _
      omega
    have hp3 : power4G x 3 = (x 0 - x 2) * (x 0 - x 2) + (x 1 - x 3) * (x 1 - x 3) := rfl
    rw [hp0, hp1, hp2, hp3]
    have h02 := butterfly2_sq (x 0 + x 2) (x 1 + x 3)
    have hA := butterfly2_sq (x 0) (x 2)
    have hB := butterfly2_sq (x 1) (x 3)
    have he0 : x 0 + x 1 + x 2 + x 3 = (x 0 + x 2) + (x 1 + x 3) := by omega
    have he2 : x 0 - x 1 + x 2 - x 3 = (x 0 + x 2) - (x 1 + x 3) := by omega
    have he3 : (x 1 - x 3) * (x 1 - x 3) = (x 3 - x 1) * (x 3 - x 1) := by
      have hm : x 1 - x 3 = -(x 3 - x 1) := by omega
      rw [hm, Int.neg_mul_neg]
    rw [he0, he2, he3]
    omega
  · intro k
    refine ⟨dft4G_rev_conj x k, ?_⟩
    unfold power4G gNormSq
    rw [dft4G_rev_conj x k]
    change (dft4G x k).re * (dft4G x k).re + (-(dft4G x k).im) * (-(dft4G x k).im) =
      (dft4G x k).re * (dft4G x k).re + (dft4G x k).im * (dft4G x k).im
    rw [Int.neg_mul_neg]
  · constructor
    · intro hIm t
      have h1 := hIm 1
      change x 3 - x 1 = 0 at h1
      rcases fin4_cases_st t with rfl | rfl | rfl | rfl
      · rfl
      · change x 3 = x 1; omega
      · rfl
      · change x 1 = x 3; omega
    · intro hSym k
      have hk := congrArg GaussInt.im (dft4G_rev_conj x k)
      have hx : cycRev4 x = x := funext hSym
      rw [hx] at hk
      change (dft4G x k).im = -(dft4G x k).im at hk
      omega

private theorem gint_mul_comm (a b : GaussInt) : a * b = b * a := by
  change GaussInt.mul a b = GaussInt.mul b a
  unfold GaussInt.mul
  have h1 : a.re * b.re = b.re * a.re := Int.mul_comm _ _
  have h2 : a.im * b.im = b.im * a.im := Int.mul_comm _ _
  have h3 : a.re * b.im = b.im * a.re := Int.mul_comm _ _
  have h4 : a.im * b.re = b.re * a.im := Int.mul_comm _ _
  congr 1 <;> omega

private theorem gint_mul_assoc (a b c : GaussInt) : (a * b) * c = a * (b * c) := by
  change GaussInt.mul (GaussInt.mul a b) c = GaussInt.mul a (GaussInt.mul b c)
  unfold GaussInt.mul
  dsimp only
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add]
  have m1 : a.re * b.re * c.re = a.re * (b.re * c.re) := Int.mul_assoc _ _ _
  have m2 : a.im * b.im * c.re = a.im * (b.im * c.re) := Int.mul_assoc _ _ _
  have m3 : a.re * b.im * c.im = a.re * (b.im * c.im) := Int.mul_assoc _ _ _
  have m4 : a.im * b.re * c.im = a.im * (b.re * c.im) := Int.mul_assoc _ _ _
  have m5 : a.re * b.re * c.im = a.re * (b.re * c.im) := Int.mul_assoc _ _ _
  have m6 : a.im * b.im * c.im = a.im * (b.im * c.im) := Int.mul_assoc _ _ _
  have m7 : a.re * b.im * c.re = a.re * (b.im * c.re) := Int.mul_assoc _ _ _
  have m8 : a.im * b.re * c.re = a.im * (b.re * c.re) := Int.mul_assoc _ _ _
  congr 1 <;> omega

private theorem gint_conj_mul (a b : GaussInt) :
    GaussInt.conj (a * b) = GaussInt.conj a * GaussInt.conj b := by
  change GaussInt.conj (GaussInt.mul a b) = GaussInt.mul (GaussInt.conj a) (GaussInt.conj b)
  unfold GaussInt.conj GaussInt.mul
  dsimp only
  simp only [Int.neg_mul, Int.mul_neg, Int.neg_neg]
  congr 1 <;> omega

private theorem gint_one_mul_left (a : GaussInt) : (⟨1, 0⟩ : GaussInt) * a = a := by
  change GaussInt.mul ⟨1, 0⟩ a = a
  unfold GaussInt.mul
  dsimp only
  simp only [Int.one_mul, Int.zero_mul, Int.sub_zero, Int.add_zero]

private theorem dft4G_shift_eigen (x : Fin 4 → Int) (s k : Fin 4) :
    dft4G (cycShift4 s x) k =
      powNegIG ⟨(k.val * s.val) % 4, Nat.mod_lt _ (by decide)⟩ * dft4G x k := by
  rcases fin4_cases_st s with rfl | rfl | rfl | rfl <;>
    rcases fin4_cases_st k with rfl | rfl | rfl | rfl
  · change (⟨x 0 + x 1 + x 2 + x 3, 0⟩ : GaussInt) =
      GaussInt.mul ⟨1, 0⟩ ⟨x 0 + x 1 + x 2 + x 3, 0⟩
    unfold GaussInt.mul; dsimp only; simp only [Int.zero_mul, Int.one_mul, Int.sub_zero, Int.add_zero]
  · change (⟨x 0 - x 2, x 3 - x 1⟩ : GaussInt) = GaussInt.mul ⟨1, 0⟩ ⟨x 0 - x 2, x 3 - x 1⟩
    unfold GaussInt.mul; dsimp only; simp only [Int.zero_mul, Int.one_mul, Int.sub_zero, Int.add_zero]
  · change (⟨x 0 - x 1 + x 2 - x 3, 0⟩ : GaussInt) =
      GaussInt.mul ⟨1, 0⟩ ⟨x 0 - x 1 + x 2 - x 3, 0⟩
    unfold GaussInt.mul; dsimp only; simp only [Int.zero_mul, Int.one_mul, Int.sub_zero, Int.add_zero]
  · change (⟨x 0 - x 2, x 1 - x 3⟩ : GaussInt) = GaussInt.mul ⟨1, 0⟩ ⟨x 0 - x 2, x 1 - x 3⟩
    unfold GaussInt.mul; dsimp only; simp only [Int.zero_mul, Int.one_mul, Int.sub_zero, Int.add_zero]
  · change (⟨x 3 + x 0 + x 1 + x 2, 0⟩ : GaussInt) =
      GaussInt.mul ⟨1, 0⟩ ⟨x 0 + x 1 + x 2 + x 3, 0⟩
    unfold GaussInt.mul; dsimp only; simp only [Int.zero_mul, Int.one_mul, Int.sub_zero, Int.add_zero]
    congr 1; omega
  · change (⟨x 3 - x 1, x 2 - x 0⟩ : GaussInt) = GaussInt.mul ⟨0, -1⟩ ⟨x 0 - x 2, x 3 - x 1⟩
    unfold GaussInt.mul; dsimp only; simp only [Int.zero_mul, Int.neg_mul, Int.one_mul]
    congr 1 <;> omega
  · change (⟨x 3 - x 0 + x 1 - x 2, 0⟩ : GaussInt) =
      GaussInt.mul ⟨-1, 0⟩ ⟨x 0 - x 1 + x 2 - x 3, 0⟩
    unfold GaussInt.mul; dsimp only; simp only [Int.zero_mul, Int.neg_mul, Int.one_mul]
    congr 1; omega
  · change (⟨x 3 - x 1, x 0 - x 2⟩ : GaussInt) = GaussInt.mul ⟨0, 1⟩ ⟨x 0 - x 2, x 1 - x 3⟩
    unfold GaussInt.mul; dsimp only; simp only [Int.zero_mul, Int.one_mul]
    congr 1 <;> omega
  · change (⟨x 2 + x 3 + x 0 + x 1, 0⟩ : GaussInt) =
      GaussInt.mul ⟨1, 0⟩ ⟨x 0 + x 1 + x 2 + x 3, 0⟩
    unfold GaussInt.mul; dsimp only; simp only [Int.zero_mul, Int.one_mul]
    congr 1; omega
  · change (⟨x 2 - x 0, x 1 - x 3⟩ : GaussInt) = GaussInt.mul ⟨-1, 0⟩ ⟨x 0 - x 2, x 3 - x 1⟩
    unfold GaussInt.mul; dsimp only; simp only [Int.zero_mul, Int.neg_mul, Int.one_mul]
    congr 1 <;> omega
  · change (⟨x 2 - x 3 + x 0 - x 1, 0⟩ : GaussInt) =
      GaussInt.mul ⟨1, 0⟩ ⟨x 0 - x 1 + x 2 - x 3, 0⟩
    unfold GaussInt.mul; dsimp only; simp only [Int.zero_mul, Int.one_mul]
    congr 1; omega
  · change (⟨x 2 - x 0, x 3 - x 1⟩ : GaussInt) = GaussInt.mul ⟨-1, 0⟩ ⟨x 0 - x 2, x 1 - x 3⟩
    unfold GaussInt.mul; dsimp only; simp only [Int.zero_mul, Int.neg_mul, Int.one_mul]
    congr 1 <;> omega
  · change (⟨x 1 + x 2 + x 3 + x 0, 0⟩ : GaussInt) =
      GaussInt.mul ⟨1, 0⟩ ⟨x 0 + x 1 + x 2 + x 3, 0⟩
    unfold GaussInt.mul; dsimp only; simp only [Int.zero_mul, Int.one_mul]
    congr 1; omega
  · change (⟨x 1 - x 3, x 0 - x 2⟩ : GaussInt) = GaussInt.mul ⟨0, 1⟩ ⟨x 0 - x 2, x 3 - x 1⟩
    unfold GaussInt.mul; dsimp only; simp only [Int.zero_mul, Int.one_mul]
    congr 1 <;> omega
  · change (⟨x 1 - x 2 + x 3 - x 0, 0⟩ : GaussInt) =
      GaussInt.mul ⟨-1, 0⟩ ⟨x 0 - x 1 + x 2 - x 3, 0⟩
    unfold GaussInt.mul; dsimp only; simp only [Int.zero_mul, Int.neg_mul, Int.one_mul]
    congr 1; omega
  · change (⟨x 1 - x 3, x 2 - x 0⟩ : GaussInt) = GaussInt.mul ⟨0, -1⟩ ⟨x 0 - x 2, x 1 - x 3⟩
    unfold GaussInt.mul; dsimp only; simp only [Int.zero_mul, Int.neg_mul, Int.one_mul]
    congr 1 <;> omega

private theorem powNegIG_bispec_cancel :
    ∀ s k1 k2 : Fin 4,
      powNegIG ⟨(k1.val * s.val) % 4, Nat.mod_lt _ (by decide)⟩ *
        powNegIG ⟨(k2.val * s.val) % 4, Nat.mod_lt _ (by decide)⟩ *
        GaussInt.conj (powNegIG ⟨(((k1.val + k2.val) % 4) * s.val) % 4, Nat.mod_lt _ (by decide)⟩) =
        ⟨1, 0⟩ := by
  decide

private theorem bispec4G_rev_im_neg (x : Fin 4 → Int) (k1 k2 : Fin 4) :
    (bispec4G (cycRev4 x) k1 k2).im = -(bispec4G x k1 k2).im := by
  have hConj : bispec4G (cycRev4 x) k1 k2 = GaussInt.conj (bispec4G x k1 k2) := by
    unfold bispec4G
    rw [dft4G_rev_conj x k1, dft4G_rev_conj x k2,
        dft4G_rev_conj x ⟨(k1.val + k2.val) % 4, Nat.mod_lt _ (by decide)⟩]
    rw [gint_conj_mul, gint_conj_mul]
  rw [hConj]
  rfl

/-- 3rd-order `GaussInt` Bispectrum is shift-invariant, odd under time reversal, separates
    iso-spectral `(1, 2, 0, 0)` from `(1, 0, 0, 2)` (`+4 ≠ -4`), and forces positive residual `16`
    against any time-symmetric surrogate. -/
theorem dft4_gint_bispectrum_separates_isospectral_time_arrow :
    (∀ (x : Fin 4 → Int) (s k1 k2 : Fin 4), bispec4G (cycShift4 s x) k1 k2 = bispec4G x k1 k2) ∧
      (∀ (x : Fin 4 → Int) (k1 k2 : Fin 4),
        (bispec4G (cycRev4 x) k1 k2).im = -(bispec4G x k1 k2).im) ∧
      (let x : Fin 4 → Int := fun t => match t.val with | 0 => 1 | 1 => 2 | _ => 0
       (∀ k : Fin 4, power4G x k = power4G (cycRev4 x) k) ∧
         (bispec4G x 1 1).im = 4 ∧
         (bispec4G (cycRev4 x) 1 1).im = -4 ∧
         (∀ y : Fin 4 → Int, (∀ t : Fin 4, cycRev4 y t = y t) →
           ((bispec4G x 1 1).im - (bispec4G y 1 1).im) *
             ((bispec4G x 1 1).im - (bispec4G y 1 1).im) = 16)) := by
  refine ⟨?_, bispec4G_rev_im_neg, ?_⟩
  · intro x s k1 k2
    unfold bispec4G
    rw [dft4G_shift_eigen x s k1, dft4G_shift_eigen x s k2,
        dft4G_shift_eigen x s ⟨(k1.val + k2.val) % 4, Nat.mod_lt _ (by decide)⟩, gint_conj_mul]
    let p1 := powNegIG ⟨(k1.val * s.val) % 4, Nat.mod_lt _ (by decide)⟩
    let p2 := powNegIG ⟨(k2.val * s.val) % 4, Nat.mod_lt _ (by decide)⟩
    let p3 := GaussInt.conj (powNegIG ⟨(((k1.val + k2.val) % 4) * s.val) % 4, Nat.mod_lt _ (by decide)⟩)
    let x1 := dft4G x k1
    let x2 := dft4G x k2
    let x3 := GaussInt.conj (dft4G x ⟨(k1.val + k2.val) % 4, Nat.mod_lt _ (by decide)⟩)
    change ((p1 * x1) * (p2 * x2)) * (p3 * x3) = (x1 * x2) * x3
    have h12 : (p1 * x1) * (p2 * x2) = (p1 * p2) * (x1 * x2) := by
      rw [gint_mul_assoc p1 x1 (p2 * x2), gint_mul_comm x1 (p2 * x2)]
      rw [gint_mul_assoc p2 x2 x1, gint_mul_comm x2 x1, ← gint_mul_assoc p1 p2 (x1 * x2)]
    rw [h12, gint_mul_assoc (p1 * p2) (x1 * x2) (p3 * x3)]
    rw [gint_mul_comm (x1 * x2) (p3 * x3), gint_mul_assoc p3 x3 (x1 * x2)]
    rw [← gint_mul_assoc (p1 * p2) p3 (x3 * (x1 * x2))]
    have hcan : (p1 * p2) * p3 = ⟨1, 0⟩ := powNegIG_bispec_cancel s k1 k2
    rw [hcan, gint_one_mul_left, gint_mul_comm]
  · intro x
    have hPow : ∀ k : Fin 4, power4G x k = power4G (cycRev4 x) k := by decide
    have hxIm : (bispec4G x 1 1).im = 4 := by decide
    have hrIm : (bispec4G (cycRev4 x) 1 1).im = -4 := by decide
    refine ⟨hPow, hxIm, hrIm, ?_⟩
    intro y hy
    have hRev := bispec4G_rev_im_neg y 1 1
    have hyEq : cycRev4 y = y := funext hy
    rw [hyEq] at hRev
    have hy0 : (bispec4G y 1 1).im = 0 := by omega
    rw [hxIm, hy0]
    decide

/-- Two maximally flat `4`-bit Bent superpositions (`0x0356` vs `0xd222`) share IDENTICAL
    unit time power `1`, IDENTICAL flat Walsh power `16`, and IDENTICAL XOR autocorrelation `(16, 0..0)`,
    yet are strictly orthogonal (`dot = 0`) and separated by 3rd-order Walsh triple product (`+64 ≠ -64`). -/
theorem bent4_isospectral_orthogonal_phase_separation :
    (∀ t : Fin 16, bentVec16 t * bentVec16 t = 1 ∧ bentOrth16 t * bentOrth16 t = 1) ∧
      (∀ a : Fin 16, fwht16 bentVec16 a * fwht16 bentVec16 a = 16 ∧
        fwht16 bentOrth16 a * fwht16 bentOrth16 a = 16) ∧
      (∀ s : Fin 16, xorAutocorr16 bentVec16 s = xorAutocorr16 bentOrth16 s) ∧
      sum16 (fun t => bentVec16 t * bentOrth16 t) = 0 ∧
      fwht16 bentVec16 1 * fwht16 bentVec16 2 * fwht16 bentVec16 3 = 64 ∧
      fwht16 bentOrth16 1 * fwht16 bentOrth16 2 * fwht16 bentOrth16 3 = -64 := by
  decide

/-- Exponential iso-spectral phase fiber capacity: flipping signs on any non-vanishing amplitude vector `A`
    produces `2^m` distinct states sharing identical pointwise magnitudes `(±A_i)^2 = A_i^2`, which cannot
    be losslessly injected into `< m` bits by any single-shot magnitude-blind readout. -/
theorem isospectral_phase_fiber_capacity_exponential (m k : Nat) (A : Fin m → Int)
    (hNz : ∀ i, A i ≠ 0) (hk : k < m) :
    (∀ (bits : Fin m → Bool) (i : Fin m),
        phaseSignVec A bits i * phaseSignVec A bits i = A i * A i) ∧
      (∀ b1 b2 : Fin m → Bool, phaseSignVec A b1 = phaseSignVec A b2 → b1 = b2) ∧
      (∀ readout : Fin (2 ^ m) → Fin (2 ^ k), ¬ Function.Injective readout) := by
  refine ⟨?_, ?_, ?_⟩
  · intro bits i
    unfold phaseSignVec
    cases hbi : bits i <;> simp only [ite_true, ite_false, Bool.false_eq_true]
    · rw [Int.one_mul]
    · rw [Int.neg_mul, Int.one_mul, Int.neg_mul_neg]
  · intro b1 b2 hEq
    funext i
    have hi := congrFun hEq i
    unfold phaseSignVec at hi
    have hne := hNz i
    cases h1 : b1 i <;> cases h2 : b2 i <;> simp only [h1, h2, ite_true, ite_false, Bool.false_eq_true] at hi
    · rfl
    · rw [Int.one_mul, Int.neg_mul, Int.one_mul] at hi
      omega
    · rw [Int.one_mul, Int.neg_mul, Int.one_mul] at hi
      omega
    · rfl
  · intro readout
    exact pigeonhole_fin_nogo (2 ^ m) (2 ^ k) (Nat.pow_lt_pow_right (by decide : 1 < 2) hk) readout

/-! ## 9. Depth-2 Concatenated `AME(4,6)` 9-Shard Holographic Bulk Code (`Z[ω]`) -/

/-- Layer-1+2 shard `B` projection inside the 9-shard Depth-2 concatenated `AME(4,6)` code. -/
def holo2StageB (c : Fin 6 → EisenInt) (b0 b1 b2 g h : Fin 6) : EisenInt :=
  holoEncode (fun b => holoEncode c b g h) b0 b1 b2

/-- Intermediate bulk-to-`G` projection before the final `H`-branch encoding. -/
def holo2StageBG (c : Fin 6 → EisenInt) (b0 b1 b2 g0 g1 g2 h : Fin 6) : EisenInt :=
  holoEncode (fun g => holo2StageB c b0 b1 b2 g h) g0 g1 g2

/-- Full 9-shard Depth-2 concatenated holographic `AME(4,6)` codeword over `Z[ω]` (`6^9` states). -/
def holo2Encode (c : Fin 6 → EisenInt) (b0 b1 b2 g0 g1 g2 h0 h1 h2 : Fin 6) : EisenInt :=
  holoEncode (fun h => holo2StageBG c b0 b1 b2 g0 g1 g2 h) h0 h1 h2

/-- 4-shard-from-5-erasure recovery kernel using physical leaves `(b0_env, g0_env, h0_env, h1_env, h2_env)`. -/
def holo2Recover4Shards (c : Fin 6 → EisenInt)
    (a b0 g0 h_rec b0_env g0_env h0_env h1_env h2_env : Fin 6) : EisenInt :=
  sum6 eAdd fun b => sum6 eAdd fun g =>
    eMul (eConj (T_ame46 a b g h_rec))
      (sum6 eAdd fun b1 => sum6 eAdd fun b2 =>
        eMul (eConj (T_ame46 b b0 b1 b2))
          (sum6 eAdd fun g1 => sum6 eAdd fun g2 =>
            eMul (eConj (T_ame46 g g0 g1 g2))
              (holo2Encode c b0_env b1 b2 g0_env g1 g2 h0_env h1_env h2_env)))

/-- Reduced density matrix on the full 3-leaf `B`-branch `(b0, b1, b2)` tracing out `(g0,g1,g2,h0,h1,h2)`. -/
def rho2BranchB (c : Fin 6 → EisenInt) (b0 b1 b2 b0' b1' b2' : Fin 6) : EisenInt :=
  sum6 eAdd fun g0 => sum6 eAdd fun g1 => sum6 eAdd fun g2 =>
    sum6 eAdd fun h0 => sum6 eAdd fun h1 => sum6 eAdd fun h2 =>
      eMul (holo2Encode c b0 b1 b2 g0 g1 g2 h0 h1 h2)
           (eConj (holo2Encode c b0' b1' b2' g0 g1 g2 h0 h1 h2))

/-- Fixed 3-shard projector onto the `B`-branch boundary space (`∑_b T(b,b0,b1,b2) conj(T(b,b0',b1',b2'))`). -/
def branchBProj (b0 b1 b2 b0' b1' b2' : Fin 6) : EisenInt :=
  sum6 eAdd fun b => eMul (T_ame46 b b0 b1 b2) (eConj (T_ame46 b b0' b1' b2'))

/-- Reduced density matrix on 3 cross-branch shards `(b0, g0, h0)` tracing out the remaining 6 leaves. -/
def rho2CrossB0G0H0 (c : Fin 6 → EisenInt) (b0 g0 h0 b0' g0' h0' : Fin 6) : EisenInt :=
  sum6 eAdd fun b1 => sum6 eAdd fun b2 =>
    sum6 eAdd fun g1 => sum6 eAdd fun g2 =>
      sum6 eAdd fun h1 => sum6 eAdd fun h2 =>
        eMul (holo2Encode c b0 b1 b2 g0 g1 g2 h0 h1 h2)
             (eConj (holo2Encode c b0' b1 b2 g0' g1 g2 h0' h1 h2))

private theorem eSmul_zero (k : Int) : eSmul k eZero = eZero := by
  simp [eSmul, eZero]

private theorem eSmul_add (k : Int) (x y : EisenInt) :
    eSmul k (eAdd x y) = eAdd (eSmul k x) (eSmul k y) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [eSmul, eAdd, EisenInt.mk.injEq]
  constructor <;> rw [Int.mul_add]

private theorem eSmul_mulL (k : Int) (x y : EisenInt) :
    eMul (eSmul k x) y = eSmul k (eMul x y) := by
  rcases x with ⟨a, b⟩; rcases y with ⟨c, d⟩
  simp only [eSmul, eMul, EisenInt.mk.injEq]
  constructor
  · simp only [Int.mul_sub, Int.mul_assoc]
  · rw [Int.mul_sub, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]

private theorem eSmul_mulR (k : Int) (x y : EisenInt) :
    eMul x (eSmul k y) = eSmul k (eMul x y) := by
  rw [eMul_comm, eSmul_mulL, eMul_comm]

private theorem eSmul_eSmul (k1 k2 : Int) (x : EisenInt) :
    eSmul k1 (eSmul k2 x) = eSmul (k1 * k2) x := by
  rcases x with ⟨a, b⟩
  simp only [eSmul, EisenInt.mk.injEq]
  constructor <;> rw [Int.mul_assoc]

private theorem sum6_eSmul (k : Int) (f : Fin 6 → EisenInt) :
    sum6 eAdd (fun i => eSmul k (f i)) = eSmul k (sum6 eAdd f) := by
  simp only [sum6, eSmul_add]

private theorem sum6_2_eSmul (k : Int) (f : Fin 6 → Fin 6 → EisenInt) :
    sum6 eAdd (fun a => sum6 eAdd fun b => eSmul k (f a b)) =
      eSmul k (sum6 eAdd fun a => sum6 eAdd fun b => f a b) := by
  simp only [sum6_eSmul]

private theorem sum6_3_eSmul (k : Int) (f : Fin 6 → Fin 6 → Fin 6 → EisenInt) :
    sum6 eAdd (fun a => sum6 eAdd fun b => sum6 eAdd fun c => eSmul k (f a b c)) =
      eSmul k (sum6 eAdd fun a => sum6 eAdd fun b => sum6 eAdd fun c => f a b c) := by
  simp only [sum6_eSmul]

private theorem eMul_int_left (k : Int) (x : EisenInt) : eMul ⟨k, 0⟩ x = eSmul k x := by
  rcases x with ⟨a, b⟩
  simp [eMul, eSmul]

private theorem sum6_eNorm_eq_normSum6 (c : Fin 6 → EisenInt) :
    sum6 eAdd (fun a => eMul (c a) (eConj (c a))) = ⟨normSum6 c, 0⟩ := by
  have h1 : (fun a : Fin 6 => eMul (c a) (eConj (c a))) = (fun a : Fin 6 => ⟨eNorm (c a), 0⟩) := by
    funext a
    exact eMul_conj_self (c a)
  rw [h1]
  simp only [sum6, eAdd, normSum6]
  rfl

private theorem sum6_const_eAdd (x : EisenInt) :
    sum6 eAdd (fun _ => x) = eSmul 6 x := by
  rcases x with ⟨a, b⟩
  simp only [sum6, eAdd, eSmul, EisenInt.mk.injEq]
  constructor <;> omega

private theorem holoEncode_trace_gh (v w : Fin 6 → EisenInt) (b1 b2 : Fin 6) :
    sum6 eAdd (fun g => sum6 eAdd fun h =>
        eMul (holoEncode v b1 g h) (eConj (holoEncode w b2 g h))) =
      if b1 = b2 then eSmul 36 (sum6 eAdd fun a => eMul (v a) (eConj (w a))) else eZero := by
  unfold holoEncode
  have h1 :
      (sum6 eAdd fun g => sum6 eAdd fun h =>
        eMul (sum6 eAdd fun a1 => eMul (v a1) (T_ame46 a1 b1 g h))
             (eConj (sum6 eAdd fun a2 => eMul (w a2) (T_ame46 a2 b2 g h)))) =
      (sum6 eAdd fun g => sum6 eAdd fun h =>
        sum6 eAdd fun a1 => sum6 eAdd fun a2 =>
          eMul (eMul (v a1) (eConj (w a2))) (eMul (T_ame46 a1 b1 g h) (eConj (T_ame46 a2 b2 g h)))) := by
    congr 1; funext g; congr 1; funext h
    rw [sum6_eConj, sum6_mul_right]
    congr 1; funext a1
    rw [sum6_mul_left]
    congr 1; funext a2
    rw [eConj_mul, ← eMul_assoc, eMul_assoc (v a1) (T_ame46 a1 b1 g h) (eConj (w a2)),
        eMul_comm (T_ame46 a1 b1 g h) (eConj (w a2)), ← eMul_assoc,
        eMul_assoc (eMul (v a1) (eConj (w a2)))]
  rw [h1]
  rw [sum6_4_swap (fun g h a1 a2 =>
    eMul (eMul (v a1) (eConj (w a2))) (eMul (T_ame46 a1 b1 g h) (eConj (T_ame46 a2 b2 g h))))]
  have hFac :
      (sum6 eAdd fun a1 => sum6 eAdd fun a2 => sum6 eAdd fun g => sum6 eAdd fun h =>
        eMul (eMul (v a1) (eConj (w a2))) (eMul (T_ame46 a1 b1 g h) (eConj (T_ame46 a2 b2 g h)))) =
      (sum6 eAdd fun a1 => sum6 eAdd fun a2 =>
        eMul (eMul (v a1) (eConj (w a2))) (kernelB b1 b2 a1 a2)) := by
    congr 1; funext a1; congr 1; funext a2
    unfold kernelB
    have hPull :
        (sum6 eAdd fun g => sum6 eAdd fun h =>
          eMul (eMul (v a1) (eConj (w a2))) (eMul (T_ame46 a1 b1 g h) (eConj (T_ame46 a2 b2 g h)))) =
        (sum6 eAdd fun g =>
          eMul (eMul (v a1) (eConj (w a2)))
               (sum6 eAdd fun h => eMul (T_ame46 a1 b1 g h) (eConj (T_ame46 a2 b2 g h)))) := by
      congr 1; funext g; rw [sum6_mul_left]
    rw [hPull, sum6_mul_left]
  rw [hFac]
  by_cases hb : b1 = b2
  · simp only [hb, ↓reduceIte]
    have hDiag :
        (sum6 eAdd fun a1 => sum6 eAdd fun a2 =>
          eMul (eMul (v a1) (eConj (w a2))) (kernelB b2 b2 a1 a2)) =
        sum6 eAdd fun a1 => eSmul 36 (eMul (v a1) (eConj (w a1))) := by
      congr 1; funext a1
      rw [sum6_eAdd_zero_else _ a1 (fun a2 ha2 => by
        rw [kernelB_exact]
        simp [ha2.symm, eMul_zeroR])]
      rw [kernelB_exact]
      simp only [true_and, ↓reduceIte, eMul_36]
    rw [hDiag, sum6_eSmul]
  · simp only [hb, ↓reduceIte]
    refine sum6_eAdd_all_zero _ (fun a1 => sum6_eAdd_all_zero _ (fun a2 => ?_))
    rw [kernelB_exact]
    simp [hb, eMul_zeroR]

private theorem holoEncode_inner_isometry (v w : Fin 6 → EisenInt) :
    sum6 eAdd (fun b => sum6 eAdd fun g => sum6 eAdd fun h =>
        eMul (holoEncode v b g h) (eConj (holoEncode w b g h))) =
      eSmul 216 (sum6 eAdd fun a => eMul (v a) (eConj (w a))) := by
  have h1 :
      (sum6 eAdd fun b => sum6 eAdd fun g => sum6 eAdd fun h =>
        eMul (holoEncode v b g h) (eConj (holoEncode w b g h))) =
      sum6 eAdd fun _ => eSmul 36 (sum6 eAdd fun a => eMul (v a) (eConj (w a))) := by
    congr 1; funext b
    rw [holoEncode_trace_gh v w b b]
    simp only [↓reduceIte]
  rw [h1, sum6_const_eAdd, eSmul_eSmul]
  have h216 : (6 : Int) * 36 = 216 := by decide
  rw [h216]

private theorem sum6_swap3_last (k : Fin 6 → Fin 6 → Fin 6 → EisenInt) :
    (sum6 eAdd fun a => sum6 eAdd fun b => sum6 eAdd fun c => k a b c) =
      sum6 eAdd fun c => sum6 eAdd fun a => sum6 eAdd fun b => k a b c :=
  Eq.trans
    (congrArg (sum6 eAdd) (funext fun a => sum6_swap (fun b c => k a b c)))
    (sum6_swap (fun a c => sum6 eAdd fun b => k a b c))

private theorem sum6_swap4_last (k : Fin 6 → Fin 6 → Fin 6 → Fin 6 → EisenInt) :
    (sum6 eAdd fun a => sum6 eAdd fun b => sum6 eAdd fun c => sum6 eAdd fun d => k a b c d) =
      sum6 eAdd fun d => sum6 eAdd fun a => sum6 eAdd fun b => sum6 eAdd fun c => k a b c d :=
  Eq.trans
    (congrArg (sum6 eAdd) (funext fun a => sum6_swap3_last (fun b c d => k a b c d)))
    (sum6_swap (fun a d => sum6 eAdd fun b => sum6 eAdd fun c => k a b c d))

private theorem holo_sum_pull2_h (T : Fin 6 → Fin 6 → EisenInt)
    (F : Fin 6 → Fin 6 → Fin 6 → EisenInt) (W : Fin 6 → EisenInt) :
    (sum6 eAdd fun x1 => sum6 eAdd fun x2 =>
        eMul (T x1 x2) (sum6 eAdd fun h => eMul (F x1 x2 h) (W h))) =
      sum6 eAdd fun h =>
        eMul (sum6 eAdd fun x1 => sum6 eAdd fun x2 => eMul (T x1 x2) (F x1 x2 h)) (W h) := by
  have hDist :
      (sum6 eAdd fun x1 => sum6 eAdd fun x2 =>
        eMul (T x1 x2) (sum6 eAdd fun h => eMul (F x1 x2 h) (W h))) =
      sum6 eAdd fun x1 => sum6 eAdd fun x2 => sum6 eAdd fun h =>
        eMul (eMul (T x1 x2) (F x1 x2 h)) (W h) := by
    refine congrArg (sum6 eAdd) (funext fun x1 => congrArg (sum6 eAdd) (funext fun x2 => ?_))
    rw [sum6_mul_left]
    exact congrArg (sum6 eAdd) (funext fun h => (eMul_assoc (T x1 x2) (F x1 x2 h) (W h)).symm)
  rw [hDist]
  have hSw :
      (sum6 eAdd fun x1 => sum6 eAdd fun x2 => sum6 eAdd fun h =>
        eMul (eMul (T x1 x2) (F x1 x2 h)) (W h)) =
      sum6 eAdd fun x1 => sum6 eAdd fun h => sum6 eAdd fun x2 =>
        eMul (eMul (T x1 x2) (F x1 x2 h)) (W h) :=
    congrArg (sum6 eAdd) (funext fun x1 => sum6_swap _)
  rw [hSw, sum6_swap]
  refine congrArg (sum6 eAdd) (funext fun h => ?_)
  have hPull1 :
      (sum6 eAdd fun x1 => sum6 eAdd fun x2 => eMul (eMul (T x1 x2) (F x1 x2 h)) (W h)) =
      sum6 eAdd fun x1 => eMul (sum6 eAdd fun x2 => eMul (T x1 x2) (F x1 x2 h)) (W h) :=
    congrArg (sum6 eAdd) (funext fun x1 => (sum6_mul_right (fun x2 => eMul (T x1 x2) (F x1 x2 h)) (W h)).symm)
  rw [hPull1, sum6_mul_right]

/-- Exact Depth-2 4-shard-from-5-erasure recovery: recovering bulk amplitudes on branch `H`
    and selecting shard `a` succeeds identically across `(4 + 5)` boundaries when `(b0, g0) = (b0_env, g0_env)`,
    with coherent amplification `36^3 = 46656` (strictly expanding Depth-1's 2-of-3 threshold to 4-of-9). -/
theorem holo2_ame46_recover_5_erasures_from_4_shards (c : Fin 6 → EisenInt)
    (a b0 g0 h_rec b0_env g0_env h0_env h1_env h2_env : Fin 6) :
    holo2Recover4Shards c a b0 g0 h_rec b0_env g0_env h0_env h1_env h2_env =
      if b0 = b0_env ∧ g0 = g0_env then
        eSmul 46656 (eMul (c a) (T_ame46 h_rec h0_env h1_env h2_env))
      else eZero := by
  unfold holo2Recover4Shards
  have stepG : ∀ g b1 b2 : Fin 6,
      (sum6 eAdd fun g1 => sum6 eAdd fun g2 =>
        eMul (eConj (T_ame46 g g0 g1 g2))
          (holo2Encode c b0_env b1 b2 g0_env g1 g2 h0_env h1_env h2_env)) =
      sum6 eAdd fun h' =>
        eMul (if g0 = g0_env then eSmul 36 (holo2StageB c b0_env b1 b2 g h') else eZero)
             (T_ame46 h' h0_env h1_env h2_env) := by
    intro g b1 b2
    have hExp : ∀ g1 g2 : Fin 6,
        holo2Encode c b0_env b1 b2 g0_env g1 g2 h0_env h1_env h2_env =
          sum6 eAdd fun h' =>
            eMul (holoEncode (fun g' => holo2StageB c b0_env b1 b2 g' h') g0_env g1 g2)
                 (T_ame46 h' h0_env h1_env h2_env) :=
      fun _ _ => rfl
    simp only [hExp]
    rw [holo_sum_pull2_h (fun g1 g2 => eConj (T_ame46 g g0 g1 g2))
          (fun g1 g2 h' => holoEncode (fun g' => holo2StageB c b0_env b1 b2 g' h') g0_env g1 g2)
          (fun h' => T_ame46 h' h0_env h1_env h2_env)]
    refine congrArg (sum6 eAdd) (funext fun h' => ?_)
    change eMul (recoverEraseB (fun g' => holo2StageB c b0_env b1 b2 g' h') g g0 g0_env)
        (T_ame46 h' h0_env h1_env h2_env) = _
    rw [holo_ame46_recover_erase_B]
  simp only [stepG]
  by_cases hg : g0 = g0_env
  · simp only [hg, and_true, ↓reduceIte]
    have stepB : ∀ g b : Fin 6,
        (sum6 eAdd fun b1 => sum6 eAdd fun b2 =>
          eMul (eConj (T_ame46 b b0 b1 b2))
            (sum6 eAdd fun h' =>
              eMul (eSmul 36 (holo2StageB c b0_env b1 b2 g h'))
                   (T_ame46 h' h0_env h1_env h2_env))) =
        sum6 eAdd fun h' =>
          eMul (if b0 = b0_env then eSmul 1296 (holoEncode c b g h') else eZero)
               (T_ame46 h' h0_env h1_env h2_env) := by
      intro g b
      rw [holo_sum_pull2_h (fun b1 b2 => eConj (T_ame46 b b0 b1 b2))
            (fun b1 b2 h' => eSmul 36 (holo2StageB c b0_env b1 b2 g h'))
            (fun h' => T_ame46 h' h0_env h1_env h2_env)]
      refine congrArg (sum6 eAdd) (funext fun h' => ?_)
      have h36 :
          (sum6 eAdd fun b1 => sum6 eAdd fun b2 =>
            eMul (eConj (T_ame46 b b0 b1 b2)) (eSmul 36 (holo2StageB c b0_env b1 b2 g h'))) =
          eSmul 36 (recoverEraseB (fun b' => holoEncode c b' g h') b b0 b0_env) := by
        unfold recoverEraseB holo2StageB
        rw [← sum6_eSmul]
        refine congrArg (sum6 eAdd) (funext fun b1 => ?_)
        rw [← sum6_eSmul]
        exact congrArg (sum6 eAdd) (funext fun b2 => eSmul_mulR _ _ _)
      rw [h36, holo_ame46_recover_erase_B]
      by_cases hb : b0 = b0_env
      · simp only [hb, ↓reduceIte, eSmul_eSmul]
        have h1296 : (36 : Int) * 36 = 1296 := by decide
        rw [h1296]
      · simp only [hb, ↓reduceIte, eSmul_zero]
    simp only [stepB]
    by_cases hb : b0 = b0_env
    · simp only [hb, ↓reduceIte]
      rw [holo_sum_pull2_h (fun b g => eConj (T_ame46 a b g h_rec))
            (fun b g h' => eSmul 1296 (holoEncode c b g h'))
            (fun h' => T_ame46 h' h0_env h1_env h2_env)]
      have h1296 :
          (fun h' : Fin 6 =>
            eMul (sum6 eAdd fun b => sum6 eAdd fun g =>
              eMul (eConj (T_ame46 a b g h_rec)) (eSmul 1296 (holoEncode c b g h')))
              (T_ame46 h' h0_env h1_env h2_env)) =
          (fun h' : Fin 6 =>
            eMul (eSmul 1296 (recoverEraseH c a h_rec h')) (T_ame46 h' h0_env h1_env h2_env)) := by
        funext h'
        apply congrArg (fun z => eMul z (T_ame46 h' h0_env h1_env h2_env))
        unfold recoverEraseH
        rw [← sum6_eSmul]
        refine congrArg (sum6 eAdd) (funext fun b => ?_)
        rw [← sum6_eSmul]
        exact congrArg (sum6 eAdd) (funext fun g => eSmul_mulR _ _ _)
      rw [h1296]
      rw [sum6_eAdd_zero_else _ h_rec (fun h' hh' => by
        rw [holo_ame46_recover_erase_H]
        simp [hh'.symm, eSmul_zero, eMul_zeroL])]
      rw [holo_ame46_recover_erase_H]
      simp only [↓reduceIte, eSmul_eSmul, eSmul_mulL]
      have h46656 : (1296 : Int) * 36 = 46656 := by decide
      rw [h46656]
    · simp only [hb, ↓reduceIte, eMul_zeroL]
      refine sum6_eAdd_all_zero _ (fun _ => sum6_eAdd_all_zero _ (fun _ => ?_))
      rw [sum6_eAdd_all_zero _ (fun _ => rfl), eMul_zeroR]
  · simp only [hg, and_false, ↓reduceIte, eMul_zeroL]
    refine sum6_eAdd_all_zero _ (fun _ => sum6_eAdd_all_zero _ (fun _ => ?_))
    rw [sum6_eAdd_all_zero _ (fun _ => sum6_eAdd_all_zero _ (fun _ => ?_)), eMul_zeroR]
    rw [sum6_eAdd_all_zero _ (fun _ => rfl), eMul_zeroR]

/-- Depth-2 Zero-Leakage Across Full Branch `B`: even giving an adversary all 3 boundary shards
    `(b0, b1, b2)` yields ONLY `1679616 * ||c||^2 * branchBProj`, completely independent of the logical
    payload `c` aside from its global norm (zero bulk leakage, `216 * 216 * 36 = 1679616`). -/
theorem holo2_ame46_zero_leakage_full_branch_B (c : Fin 6 → EisenInt)
    (b0 b1 b2 b0' b1' b2' : Fin 6) :
    rho2BranchB c b0 b1 b2 b0' b1' b2' =
      eSmul (1679616 * normSum6 c) (branchBProj b0 b1 b2 b0' b1' b2') := by
  unfold rho2BranchB
  have hStepH : ∀ g0 g1 g2 : Fin 6,
      (sum6 eAdd fun h0 => sum6 eAdd fun h1 => sum6 eAdd fun h2 =>
        eMul (holo2Encode c b0 b1 b2 g0 g1 g2 h0 h1 h2)
             (eConj (holo2Encode c b0' b1' b2' g0 g1 g2 h0 h1 h2))) =
      eSmul 216 (sum6 eAdd fun h =>
        eMul (holo2StageBG c b0 b1 b2 g0 g1 g2 h)
             (eConj (holo2StageBG c b0' b1' b2' g0 g1 g2 h))) :=
    fun g0 g1 g2 => holoEncode_inner_isometry (holo2StageBG c b0 b1 b2 g0 g1 g2) (holo2StageBG c b0' b1' b2' g0 g1 g2)
  simp only [hStepH]
  rw [sum6_3_eSmul]
  rw [sum6_swap4_last (fun g0 g1 g2 h =>
    eMul (holo2StageBG c b0 b1 b2 g0 g1 g2 h)
         (eConj (holo2StageBG c b0' b1' b2' g0 g1 g2 h)))]
  have hStepG : ∀ h : Fin 6,
      (sum6 eAdd fun g0 => sum6 eAdd fun g1 => sum6 eAdd fun g2 =>
        eMul (holo2StageBG c b0 b1 b2 g0 g1 g2 h)
             (eConj (holo2StageBG c b0' b1' b2' g0 g1 g2 h))) =
      eSmul 216 (sum6 eAdd fun g =>
        eMul (holo2StageB c b0 b1 b2 g h)
             (eConj (holo2StageB c b0' b1' b2' g h))) :=
    fun h => holoEncode_inner_isometry (fun g => holo2StageB c b0 b1 b2 g h) (fun g => holo2StageB c b0' b1' b2' g h)
  simp only [hStepG]
  rw [sum6_eSmul]
  have hExpB : ∀ h g : Fin 6,
      eMul (holo2StageB c b0 b1 b2 g h) (eConj (holo2StageB c b0' b1' b2' g h)) =
      sum6 eAdd fun b => sum6 eAdd fun b' =>
        eMul (eMul (holoEncode c b g h) (eConj (holoEncode c b' g h)))
             (eMul (T_ame46 b b0 b1 b2) (eConj (T_ame46 b' b0' b1' b2'))) := by
    intro h g
    change eMul (sum6 eAdd fun b => eMul (holoEncode c b g h) (T_ame46 b b0 b1 b2))
        (eConj (sum6 eAdd fun b' => eMul (holoEncode c b' g h) (T_ame46 b' b0' b1' b2'))) = _
    rw [sum6_eConj, sum6_mul_right]
    refine congrArg (sum6 eAdd) (funext fun b => ?_)
    rw [sum6_mul_left]
    refine congrArg (sum6 eAdd) (funext fun b' => ?_)
    rw [eConj_mul, ← eMul_assoc,
        eMul_assoc (holoEncode c b g h) (T_ame46 b b0 b1 b2) (eConj (holoEncode c b' g h)),
        eMul_comm (T_ame46 b b0 b1 b2) (eConj (holoEncode c b' g h)), ← eMul_assoc,
        eMul_assoc (eMul (holoEncode c b g h) (eConj (holoEncode c b' g h)))]
  have hSwapHG :
      (sum6 eAdd fun h => sum6 eAdd fun g =>
        eMul (holo2StageB c b0 b1 b2 g h) (eConj (holo2StageB c b0' b1' b2' g h))) =
      sum6 eAdd fun b => sum6 eAdd fun b' =>
        eMul (rhoShardB c b b') (eMul (T_ame46 b b0 b1 b2) (eConj (T_ame46 b' b0' b1' b2'))) := by
    simp only [hExpB]
    rw [sum6_4_swap (fun h g b b' =>
      eMul (eMul (holoEncode c b g h) (eConj (holoEncode c b' g h)))
           (eMul (T_ame46 b b0 b1 b2) (eConj (T_ame46 b' b0' b1' b2'))))]
    refine congrArg (sum6 eAdd) (funext fun b => congrArg (sum6 eAdd) (funext fun b' => ?_))
    rw [sum6_swap (fun h g =>
      eMul (eMul (holoEncode c b g h) (eConj (holoEncode c b' g h)))
           (eMul (T_ame46 b b0 b1 b2) (eConj (T_ame46 b' b0' b1' b2'))))]
    have hPull1 :
        (sum6 eAdd fun g => sum6 eAdd fun h =>
          eMul (eMul (holoEncode c b g h) (eConj (holoEncode c b' g h)))
               (eMul (T_ame46 b b0 b1 b2) (eConj (T_ame46 b' b0' b1' b2')))) =
        sum6 eAdd fun g =>
          eMul (sum6 eAdd fun h => eMul (holoEncode c b g h) (eConj (holoEncode c b' g h)))
               (eMul (T_ame46 b b0 b1 b2) (eConj (T_ame46 b' b0' b1' b2'))) :=
      congrArg (sum6 eAdd) (funext fun g =>
        (sum6_mul_right (fun h => eMul (holoEncode c b g h) (eConj (holoEncode c b' g h)))
          (eMul (T_ame46 b b0 b1 b2) (eConj (T_ame46 b' b0' b1' b2')))).symm)
    rw [hPull1, ← sum6_mul_right (fun g =>
      sum6 eAdd fun h => eMul (holoEncode c b g h) (eConj (holoEncode c b' g h)))
      (eMul (T_ame46 b b0 b1 b2) (eConj (T_ame46 b' b0' b1' b2')))]
    rfl
  rw [hSwapHG]
  simp only [holo_ame46_zero_leakage_B]
  have hColl :
      (sum6 eAdd fun b => sum6 eAdd fun b' =>
        eMul (if b = b' then ⟨36 * normSum6 c, 0⟩ else eZero)
             (eMul (T_ame46 b b0 b1 b2) (eConj (T_ame46 b' b0' b1' b2')))) =
      eSmul (36 * normSum6 c) (branchBProj b0 b1 b2 b0' b1' b2') := by
    unfold branchBProj
    rw [← sum6_eSmul]
    refine congrArg (sum6 eAdd) (funext fun b => ?_)
    rw [sum6_eAdd_zero_else _ b (fun b' hb' => by simp [hb'.symm, eMul_zeroL])]
    simp only [↓reduceIte, eMul_int_left]
  rw [hColl, eSmul_eSmul, eSmul_eSmul]
  apply congrArg (fun k => eSmul k (branchBProj b0 b1 b2 b0' b1' b2'))
  omega

/-- Depth-2 Zero-Leakage Across Crossed 3-Shard Subset `(b0, g0, h0)` — one shard from each branch:
    trace-out density matrix is maximally mixed `36^3 * 216 * ||c||^2 * I_216 = 10077696 * ||c||^2 * I`,
    proving any 3-of-9 boundary cut strictly below the depth-2 `2^2 = 4` RT horizon leaks `0` bulk information. -/
theorem holo2_ame46_zero_leakage_cross_3shards (c : Fin 6 → EisenInt)
    (b0 g0 h0 b0' g0' h0' : Fin 6) :
    rho2CrossB0G0H0 c b0 g0 h0 b0' g0' h0' =
      if b0 = b0' ∧ g0 = g0' ∧ h0 = h0' then ⟨10077696 * normSum6 c, 0⟩ else eZero := by
  unfold rho2CrossB0G0H0
  have hStepH : ∀ b1 b2 g1 g2 : Fin 6,
      (sum6 eAdd fun h1 => sum6 eAdd fun h2 =>
        eMul (holo2Encode c b0 b1 b2 g0 g1 g2 h0 h1 h2)
             (eConj (holo2Encode c b0' b1 b2 g0' g1 g2 h0' h1 h2))) =
      if h0 = h0' then
        eSmul 36 (sum6 eAdd fun h =>
          eMul (holo2StageBG c b0 b1 b2 g0 g1 g2 h)
               (eConj (holo2StageBG c b0' b1 b2 g0' g1 g2 h)))
      else eZero :=
    fun b1 b2 g1 g2 => holoEncode_trace_gh (holo2StageBG c b0 b1 b2 g0 g1 g2) (holo2StageBG c b0' b1 b2 g0' g1 g2) h0 h0'
  simp only [hStepH]
  by_cases hh : h0 = h0'
  · simp only [hh, and_true, ↓reduceIte]
    have hSwapH_G : ∀ b1 b2 : Fin 6,
        (sum6 eAdd fun g1 => sum6 eAdd fun g2 => eSmul 36 (sum6 eAdd fun h =>
          eMul (holo2StageBG c b0 b1 b2 g0 g1 g2 h)
               (eConj (holo2StageBG c b0' b1 b2 g0' g1 g2 h)))) =
        eSmul 36 (sum6 eAdd fun h => sum6 eAdd fun g1 => sum6 eAdd fun g2 =>
          eMul (holo2StageBG c b0 b1 b2 g0 g1 g2 h)
               (eConj (holo2StageBG c b0' b1 b2 g0' g1 g2 h))) := by
      intro b1 b2
      rw [sum6_2_eSmul]
      exact congrArg (eSmul 36) (sum6_swap3_last (fun g1 g2 h =>
        eMul (holo2StageBG c b0 b1 b2 g0 g1 g2 h)
             (eConj (holo2StageBG c b0' b1 b2 g0' g1 g2 h))))
    simp only [hSwapH_G]
    have hStepG : ∀ b1 b2 h : Fin 6,
        (sum6 eAdd fun g1 => sum6 eAdd fun g2 =>
          eMul (holo2StageBG c b0 b1 b2 g0 g1 g2 h)
               (eConj (holo2StageBG c b0' b1 b2 g0' g1 g2 h))) =
        if g0 = g0' then
          eSmul 36 (sum6 eAdd fun g =>
            eMul (holo2StageB c b0 b1 b2 g h)
                 (eConj (holo2StageB c b0' b1 b2 g h)))
        else eZero :=
      fun b1 b2 h => holoEncode_trace_gh (fun g => holo2StageB c b0 b1 b2 g h) (fun g => holo2StageB c b0' b1 b2 g h) g0 g0'
    simp only [hStepG]
    by_cases hg : g0 = g0'
    · simp only [hg, and_true, ↓reduceIte]
      have hPack : ∀ b1 b2 : Fin 6,
          eSmul 36 (sum6 eAdd fun h => eSmul 36 (sum6 eAdd fun g =>
            eMul (holo2StageB c b0 b1 b2 g h) (eConj (holo2StageB c b0' b1 b2 g h)))) =
          eSmul 1296 (sum6 eAdd fun h => sum6 eAdd fun g =>
            eMul (holo2StageB c b0 b1 b2 g h) (eConj (holo2StageB c b0' b1 b2 g h))) := by
        intro b1 b2
        rw [sum6_eSmul, eSmul_eSmul]
        have h1296 : (36 : Int) * 36 = 1296 := by decide
        rw [h1296]
      simp only [hPack]
      rw [sum6_2_eSmul]
      rw [sum6_4_swap (fun b1 b2 h g =>
        eMul (holo2StageB c b0 b1 b2 g h) (eConj (holo2StageB c b0' b1 b2 g h)))]
      have hStepB : ∀ h g : Fin 6,
          (sum6 eAdd fun b1 => sum6 eAdd fun b2 =>
            eMul (holo2StageB c b0 b1 b2 g h) (eConj (holo2StageB c b0' b1 b2 g h))) =
          if b0 = b0' then
            eSmul 36 (sum6 eAdd fun b =>
              eMul (holoEncode c b g h) (eConj (holoEncode c b g h)))
          else eZero :=
        fun h g => holoEncode_trace_gh (fun b => holoEncode c b g h) (fun b => holoEncode c b g h) b0 b0'
      simp only [hStepB]
      by_cases hb : b0 = b0'
      · simp only [hb, ↓reduceIte]
        rw [sum6_2_eSmul]
        have hOrd :
            (sum6 eAdd fun h => sum6 eAdd fun g => sum6 eAdd fun b =>
              eMul (holoEncode c b g h) (eConj (holoEncode c b g h))) =
            sum6 eAdd fun b => sum6 eAdd fun g => sum6 eAdd fun h =>
              eMul (holoEncode c b g h) (eConj (holoEncode c b g h)) := by
          rw [sum6_swap3_last (fun h g b => eMul (holoEncode c b g h) (eConj (holoEncode c b g h)))]
          exact congrArg (sum6 eAdd) (funext fun b => sum6_swap (fun h g => eMul (holoEncode c b g h) (eConj (holoEncode c b g h))))
        rw [hOrd, holoEncode_inner_isometry c c, sum6_eNorm_eq_normSum6]
        rw [eSmul_eSmul, eSmul_eSmul]
        simp only [eSmul, EisenInt.mk.injEq]
        exact ⟨by omega, by omega⟩
      · simp only [hb, ↓reduceIte]
        rw [sum6_eAdd_all_zero _ (fun _ => sum6_eAdd_all_zero _ (fun _ => rfl)), eSmul_zero]
    · simp only [hg, and_false, ↓reduceIte]
      refine sum6_eAdd_all_zero _ (fun _ => sum6_eAdd_all_zero _ (fun _ => ?_))
      rw [sum6_eAdd_all_zero _ (fun _ => rfl), eSmul_zero]
  · simp only [hh, and_false, ↓reduceIte]
    refine sum6_eAdd_all_zero _ (fun _ => sum6_eAdd_all_zero _ (fun _ =>
      sum6_eAdd_all_zero _ (fun _ => sum6_eAdd_all_zero _ (fun _ => rfl))))

end Info.SuperpositionStorage
