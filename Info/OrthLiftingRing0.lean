/-
  Info.OrthLiftingRing0 — Reversible Integer Orthogonal Lifting Rotations
  =======================================================================
  Strictly pure-`Init` Lean 4 (zero external dependencies, `-DwarningAsError=true`
  clean, zero compiled artifacts emitted).

  Formalizes exact-invertible 3-step integer Givens lifting rotations that close
  the fixed-Walsh vs. adaptive-orthogonal energy-compaction gap while staying
  100% lossless bit-exact, zero-floating-point, and zero-division:
    1. Universal 3-step integer Givens lifting (`liftFwd`, `liftInv`) parameterized
       by an arbitrary rounding map `r : Int → Int` and lifting coefficients `p, u`.
    2. Universal exact bijectivity (`liftInv_liftFwd`, `liftFwd_liftInv`) for ALL
       integers `x, y : Int`, ALL `p, u : Int`, and ALL rounding functions `r`.
    3. Concrete Q16 shift-only rounding (`roundQ16`) matching two's-complement
       arithmetic right shift `(v + 32768) >> 16` with inherited exact bijectivity.
    4. Exact Pythagorean / Z[i] Givens orthogonality identity, determinant-1
       volume preservation, and exact 3-shear polynomial factorization over `Int`.
    5. 4-point butterfly norm preservation (fixed Walsh H_4, exact scaled Givens
       butterfly) and universal sequential / butterfly lifting bijectivity.
    6. Concrete energy-compaction theorem: on a correlated 4-lane witness vector
       `(300, 400, 150, 200)`, a 2-stage Q16 integer lifting butterfly concentrates
       100% of energy into coordinate 0 (strictly outperforming fixed Walsh H_4
       in both normalized Top-1 and Top-2 energy) while inverting bit-for-bit.
-/

namespace Info.OrthLiftingRing0

/-! ## Section 1: 3-Step Integer Givens Lifting and Universal Bijectivity -/

/-- Forward 3-step integer Givens lifting with arbitrary rounding map `r : Int → Int`
    and lifting coefficients `p, u : Int`. -/
def liftFwd (r : Int → Int) (p u x y : Int) : Int × Int :=
  let x₁ := x + r (p * y)
  let y₁ := y + r (u * x₁)
  let x₂ := x₁ + r (p * y₁)
  (x₂, y₁)

/-- Inverse 3-step integer Givens lifting reversing the exact shear sequence. -/
def liftInv (r : Int → Int) (p u x' y' : Int) : Int × Int :=
  let x₁ := x' - r (p * y')
  let y := y' - r (u * x₁)
  let x := x₁ - r (p * y)
  (x, y)

/-- Universal left-inverse law: `liftInv` recovers `(x, y)` bit-for-bit for ALL
    rounding functions `r`, ALL coefficients `p, u`, and ALL integers `x, y`. -/
theorem liftInv_liftFwd (r : Int → Int) (p u x y : Int) :
    let res := liftFwd r p u x y
    liftInv r p u res.1 res.2 = (x, y) := by
  simp only [liftFwd, liftInv]
  have hx₁ : x + r (p * y) + r (p * (y + r (u * (x + r (p * y))))) -
      r (p * (y + r (u * (x + r (p * y))))) = x + r (p * y) := by omega
  rw [hx₁]
  have hy : y + r (u * (x + r (p * y))) - r (u * (x + r (p * y))) = y := by omega
  rw [hy]
  have hx : x + r (p * y) - r (p * y) = x := by omega
  rw [hx]

/-- Universal right-inverse law: `liftFwd` recovers `(x', y')` bit-for-bit for ALL
    rounding functions `r`, ALL coefficients `p, u`, and ALL integers `x', y'`. -/
theorem liftFwd_liftInv (r : Int → Int) (p u x' y' : Int) :
    let res := liftInv r p u x' y'
    liftFwd r p u res.1 res.2 = (x', y') := by
  simp only [liftFwd, liftInv]
  have hx₁ : x' - r (p * y') - r (p * (y' - r (u * (x' - r (p * y'))))) +
      r (p * (y' - r (u * (x' - r (p * y'))))) = x' - r (p * y') := by omega
  rw [hx₁]
  have hy : y' - r (u * (x' - r (p * y'))) + r (u * (x' - r (p * y'))) = y' := by omega
  rw [hy]
  have hx : x' - r (p * y') + r (p * y') = x' := by omega
  rw [hx]

/-- Injectivity of `liftFwd` on `Int × Int` for every rounding map `r`. -/
theorem liftFwd_injective (r : Int → Int) (p u : Int)
    (x₁ y₁ x₂ y₂ : Int)
    (hEq : liftFwd r p u x₁ y₁ = liftFwd r p u x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h1 : liftInv r p u (liftFwd r p u x₁ y₁).1 (liftFwd r p u x₁ y₁).2 = (x₁, y₁) :=
    liftInv_liftFwd r p u x₁ y₁
  have h2 : liftInv r p u (liftFwd r p u x₂ y₂).1 (liftFwd r p u x₂ y₂).2 = (x₂, y₂) :=
    liftInv_liftFwd r p u x₂ y₂
  rw [hEq] at h1
  rw [h1] at h2
  exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩

/-- Surjectivity of `liftFwd` on `Int × Int` for every rounding map `r`. -/
theorem liftFwd_surjective (r : Int → Int) (p u : Int) (x' y' : Int) :
    ∃ x y : Int, liftFwd r p u x y = (x', y') := by
  let inv := liftInv r p u x' y'
  exact ⟨inv.1, inv.2, liftFwd_liftInv r p u x' y'⟩

/-- Q16 shift-only rounding function matching two's-complement arithmetic right shift:
    `floor((v + 32768) / 65536)`. -/
def roundQ16 (v : Int) : Int :=
  Int.ediv (v + 32768) 65536

/-- Concrete Q16 forward 3-step lifting rotation. -/
def liftFwdQ16 (p u x y : Int) : Int × Int :=
  liftFwd roundQ16 p u x y

/-- Concrete Q16 inverse 3-step lifting rotation. -/
def liftInvQ16 (p u x' y' : Int) : Int × Int :=
  liftInv roundQ16 p u x' y'

/-- Q16 lifting is universally left-invertible despite rounding at every shear step. -/
theorem liftInvQ16_liftFwdQ16 (p u x y : Int) :
    let res := liftFwdQ16 p u x y
    liftInvQ16 p u res.1 res.2 = (x, y) :=
  liftInv_liftFwd roundQ16 p u x y

/-- Q16 lifting is universally right-invertible despite rounding at every shear step. -/
theorem liftFwdQ16_liftInvQ16 (p u x' y' : Int) :
    let res := liftInvQ16 p u x' y'
    liftFwdQ16 p u res.1 res.2 = (x', y') :=
  liftFwd_liftInv roundQ16 p u x' y'

/-- `roundQ16` agrees with exact Euclidean floor division on a positive and negative check. -/
theorem roundQ16_examples :
    roundQ16 (32768 * 400) = 200 ∧
    roundQ16 (-52429 * 500) = -400 ∧
    roundQ16 (15471 * 250) = 59 ∧
    roundQ16 (-29309 * 559) = -250 := by
  decide

/-! ## Section 2: Exact Pythagorean / Z[i] Givens Orthogonality -/

/-- Exact Pythagorean norm identity for a Gaussian-integer (`Z[i]`) Givens rotation:
    `(a*x - b*y)^2 + (b*x + a*y)^2 = (a^2 + b^2) * (x^2 + y^2)`. -/
theorem givens_pythagorean_norm (a b x y : Int) :
    (a * x - b * y) * (a * x - b * y) + (b * x + a * y) * (b * x + a * y) =
      (a * a + b * b) * (x * x + y * y) := by
  have h1 : (a * x - b * y) * (a * x - b * y) =
      (a * x) * (a * x) - 2 * ((a * x) * (b * y)) + (b * y) * (b * y) := by
    have ha : (a * x - b * y) * (a * x - b * y) =
        (a * x) * (a * x) - (a * x) * (b * y) - (b * y) * (a * x) + (b * y) * (b * y) := by
      simp only [Int.sub_mul, Int.mul_sub]; omega
    have hc : (b * y) * (a * x) = (a * x) * (b * y) := Int.mul_comm (b * y) (a * x)
    rw [ha, hc]; omega
  have h2 : (b * x + a * y) * (b * x + a * y) =
      (b * x) * (b * x) + 2 * ((b * x) * (a * y)) + (a * y) * (a * y) := by
    have ha : (b * x + a * y) * (b * x + a * y) =
        (b * x) * (b * x) + (b * x) * (a * y) + (a * y) * (b * x) + (a * y) * (a * y) := by
      simp only [Int.add_mul, Int.mul_add]; omega
    have hc : (a * y) * (b * x) = (b * x) * (a * y) := Int.mul_comm (a * y) (b * x)
    rw [ha, hc]; omega
  have hcross : (b * x) * (a * y) = (a * x) * (b * y) := by
    calc (b * x) * (a * y)
      _ = b * (x * (a * y)) := Int.mul_assoc b x (a * y)
      _ = b * (a * (x * y)) := by rw [Int.mul_left_comm x a y]
      _ = a * (b * (x * y)) := Int.mul_left_comm b a (x * y)
      _ = a * (x * (b * y)) := by rw [Int.mul_left_comm b x y]
      _ = (a * x) * (b * y) := (Int.mul_assoc a x (b * y)).symm
  have hsq : ∀ u v : Int, (u * v) * (u * v) = (u * u) * (v * v) := by
    intro u v
    calc (u * v) * (u * v)
      _ = u * (v * (u * v)) := Int.mul_assoc u v (u * v)
      _ = u * (u * (v * v)) := by rw [Int.mul_left_comm v u v]
      _ = (u * u) * (v * v) := (Int.mul_assoc u u (v * v)).symm
  have h3 : (a * a + b * b) * (x * x + y * y) =
      (a * a) * (x * x) + (a * a) * (y * y) + (b * b) * (x * x) + (b * b) * (y * y) := by
    simp only [Int.add_mul, Int.mul_add]; omega
  rw [h1, h2, hcross, hsq a x, hsq b y, hsq b x, hsq a y, h3]
  omega

/-- Exact unit-scale Givens orthogonality for any Pythagorean triple `c^2 + b^2 = s^2`. -/
theorem givens_triple_norm (c b s x y : Int) (hPyth : c * c + b * b = s * s) :
    (c * x - b * y) * (c * x - b * y) + (b * x + c * y) * (b * x + c * y) =
      (s * s) * (x * x + y * y) := by
  rw [givens_pythagorean_norm c b x y, hPyth]

/-- Exact determinant-1 identity for the unrounded 3-shear matrix
    `[[1, p], [0, 1]] * [[1, 0], [u, 1]] * [[1, p], [0, 1]]`. -/
theorem three_shear_det_one (p u : Int) :
    let m00 := 1 + p * u
    let m01 := p * (2 + p * u)
    let m10 := u
    let m11 := 1 + p * u
    m00 * m11 - m01 * m10 = 1 := by
  simp only []
  have h1 : (1 + p * u) * (1 + p * u) = 1 + 2 * (p * u) + (p * u) * (p * u) := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  have h2 : p * (2 + p * u) * u = 2 * (p * u) + (p * u) * (p * u) := by
    simp only [Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rw [h1, h2]
  omega

/-- Exact polynomial factorization of a Pythagorean Givens rotation `(c, b, s)`
    (`c^2 + b^2 = s^2`) into 3 lifting shears with `p = (c - s) / b` and `u = b / s`,
    expressed purely over `Int` with denominator `b * s` cleared. -/
theorem three_shear_exact_givens (c b s x y : Int) (hPyth : c * c + b * b = s * s) :
    let xNum := (b * s + (c - s) * b) * x + (c - s) * (2 * s + (c - s)) * y
    let yNum := (b * b) * x + (b * s + (c - s) * b) * y
    xNum = b * (c * x - b * y) ∧ yNum = b * (b * x + c * y) := by
  have hDiag : b * s + (c - s) * b = b * c := by
    have hSub : (c - s) * b = c * b - s * b := Int.sub_mul c s b
    have hComm1 : s * b = b * s := Int.mul_comm s b
    have hComm2 : c * b = b * c := Int.mul_comm c b
    rw [hSub, hComm1, hComm2]
    omega
  have hOff : (c - s) * (2 * s + (c - s)) = -(b * b) := by
    have hAdd : 2 * s + (c - s) = c + s := by omega
    rw [hAdd]
    have hDiff : (c - s) * (c + s) = c * c - s * s := by
      simp only [Int.sub_mul, Int.mul_add, Int.mul_comm s c]
      omega
    rw [hDiff]
    omega
  constructor
  · rw [hDiag, hOff]
    simp only [Int.mul_sub, Int.neg_mul, Int.mul_assoc]
    omega
  · rw [hDiag]
    simp only [Int.mul_add, Int.mul_assoc]

/-! ## Section 3: 4-Point Vector, Walsh H_4, and Butterfly Norm Preservation -/

/-- A 4-lane integer vector. -/
structure Vec4 where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
deriving DecidableEq, Repr

/-- Exact squared L2 energy of a 4-lane integer vector. -/
def energy4 (v : Vec4) : Int :=
  v.x0 * v.x0 + v.x1 * v.x1 + v.x2 * v.x2 + v.x3 * v.x3

/-- Exact 4-point unnormalized Walsh-Hadamard transform `H_4`. -/
def fwht4 (v : Vec4) : Vec4 :=
  let a0 := v.x0 + v.x1
  let a1 := v.x0 - v.x1
  let a2 := v.x2 + v.x3
  let a3 := v.x2 - v.x3
  ⟨a0 + a2, a1 + a3, a0 - a2, a1 - a3⟩

/-- Parallelogram identity for a 2-point Walsh butterfly. -/
private theorem walsh2_energy (x y : Int) :
    (x + y) * (x + y) + (x - y) * (x - y) = 2 * (x * x + y * y) := by
  have h1 : (x + y) * (x + y) = x * x + 2 * (x * y) + y * y := by
    have ha : (x + y) * (x + y) = x * x + x * y + y * x + y * y := by
      simp only [Int.add_mul, Int.mul_add]; omega
    rw [ha, Int.mul_comm y x]; omega
  have h2 : (x - y) * (x - y) = x * x - 2 * (x * y) + y * y := by
    have ha : (x - y) * (x - y) = x * x - x * y - y * x + y * y := by
      simp only [Int.sub_mul, Int.mul_sub]; omega
    rw [ha, Int.mul_comm y x]; omega
  rw [h1, h2]
  omega

/-- Fixed 4-point Walsh-Hadamard transform preserves energy up to factor 4:
    `‖H_4 v‖^2 = 4 * ‖v‖^2`. -/
theorem fwht4_energy (v : Vec4) :
    energy4 (fwht4 v) = 4 * energy4 v := by
  simp only [energy4, fwht4]
  have s02 := walsh2_energy (v.x0 + v.x1) (v.x2 + v.x3)
  have s13 := walsh2_energy (v.x0 - v.x1) (v.x2 - v.x3)
  have f01 := walsh2_energy v.x0 v.x1
  have f23 := walsh2_energy v.x2 v.x3
  omega

/-- One exact scaled Givens butterfly stage on pairs `(0, 1)` and `(2, 3)`. -/
def givensStage01_23 (c1 b1 c2 b2 : Int) (v : Vec4) : Vec4 :=
  ⟨c1 * v.x0 - b1 * v.x1, b1 * v.x0 + c1 * v.x1,
   c2 * v.x2 - b2 * v.x3, b2 * v.x2 + c2 * v.x3⟩

/-- One exact scaled Givens butterfly stage on cross-pairs `(0, 2)` and `(1, 3)`. -/
def givensStage02_13 (c1 b1 c2 b2 : Int) (v : Vec4) : Vec4 :=
  ⟨c1 * v.x0 - b1 * v.x2, c2 * v.x1 - b2 * v.x3,
   b1 * v.x0 + c1 * v.x2, b2 * v.x1 + c2 * v.x3⟩

/-- Full 2-stage 4-point scaled Givens butterfly transform. -/
def givensButterfly4 (c1 b1 c2 b2 c3 b3 c4 b4 : Int) (v : Vec4) : Vec4 :=
  givensStage02_13 c3 b3 c4 b4 (givensStage01_23 c1 b1 c2 b2 v)

/-- Exact 4-point butterfly norm preservation: for any stage-1 triples `(c1,b1,s)`, `(c2,b2,s)`
    and stage-2 triples `(c3,b3,s)`, `(c4,b4,s)` with common scale `s`,
    `energy4 (givensButterfly4 ... v) = (s^2 * s^2) * energy4 v`. -/
theorem givensButterfly4_energy (c1 b1 c2 b2 c3 b3 c4 b4 s : Int) (v : Vec4)
    (h1 : c1 * c1 + b1 * b1 = s * s)
    (h2 : c2 * c2 + b2 * b2 = s * s)
    (h3 : c3 * c3 + b3 * b3 = s * s)
    (h4 : c4 * c4 + b4 * b4 = s * s) :
    energy4 (givensButterfly4 c1 b1 c2 b2 c3 b3 c4 b4 v) =
      (s * s) * ((s * s) * energy4 v) := by
  have hStage1 : energy4 (givensStage01_23 c1 b1 c2 b2 v) = (s * s) * energy4 v := by
    simp only [energy4, givensStage01_23]
    have e01 := givens_triple_norm c1 b1 s v.x0 v.x1 h1
    have e23 := givens_triple_norm c2 b2 s v.x2 v.x3 h2
    have hDist : (s * s) * (v.x0 * v.x0 + v.x1 * v.x1 + v.x2 * v.x2 + v.x3 * v.x3) =
        (s * s) * (v.x0 * v.x0 + v.x1 * v.x1) + (s * s) * (v.x2 * v.x2 + v.x3 * v.x3) := by
      have hAssoc : v.x0 * v.x0 + v.x1 * v.x1 + v.x2 * v.x2 + v.x3 * v.x3 =
          (v.x0 * v.x0 + v.x1 * v.x1) + (v.x2 * v.x2 + v.x3 * v.x3) := by omega
      rw [hAssoc, Int.mul_add]
    rw [hDist]
    omega
  have hStage2 : ∀ w : Vec4,
      energy4 (givensStage02_13 c3 b3 c4 b4 w) = (s * s) * energy4 w := by
    intro w
    simp only [energy4, givensStage02_13]
    have e02 := givens_triple_norm c3 b3 s w.x0 w.x2 h3
    have e13 := givens_triple_norm c4 b4 s w.x1 w.x3 h4
    have hDist : (s * s) * (w.x0 * w.x0 + w.x1 * w.x1 + w.x2 * w.x2 + w.x3 * w.x3) =
        (s * s) * (w.x0 * w.x0 + w.x2 * w.x2) + (s * s) * (w.x1 * w.x1 + w.x3 * w.x3) := by
      have hAssoc : w.x0 * w.x0 + w.x1 * w.x1 + w.x2 * w.x2 + w.x3 * w.x3 =
          (w.x0 * w.x0 + w.x2 * w.x2) + (w.x1 * w.x1 + w.x3 * w.x3) := by omega
      rw [hAssoc, Int.mul_add]
    rw [hDist]
    omega
  simp only [givensButterfly4]
  rw [hStage2, hStage1]

/-! ## Section 4: 4-Point Integer Lifting Butterfly and Universal Bijectivity -/

/-- Forward 2-stage 4-point integer lifting butterfly:
    Stage 1 applies `liftFwd` on `(0, 1)` and `(2, 3)`;
    Stage 2 applies `liftFwd` on `(0, 2)` and `(1, 3)`. -/
def liftButterfly4Fwd (r : Int → Int)
    (p1 u1 p2 u2 p3 u3 p4 u4 : Int) (v : Vec4) : Vec4 :=
  let a01 := liftFwd r p1 u1 v.x0 v.x1
  let a23 := liftFwd r p2 u2 v.x2 v.x3
  let b02 := liftFwd r p3 u3 a01.1 a23.1
  let b13 := liftFwd r p4 u4 a01.2 a23.2
  ⟨b02.1, b13.1, b02.2, b13.2⟩

/-- Inverse 2-stage 4-point integer lifting butterfly reversing Stage 2 then Stage 1. -/
def liftButterfly4Inv (r : Int → Int)
    (p1 u1 p2 u2 p3 u3 p4 u4 : Int) (w : Vec4) : Vec4 :=
  let a02 := liftInv r p3 u3 w.x0 w.x2
  let a13 := liftInv r p4 u4 w.x1 w.x3
  let v01 := liftInv r p1 u1 a02.1 a13.1
  let v23 := liftInv r p2 u2 a02.2 a13.2
  ⟨v01.1, v01.2, v23.1, v23.2⟩

/-- Universal exact left-inverse law for the 4-point integer lifting butterfly. -/
theorem liftButterfly4Inv_fwd (r : Int → Int)
    (p1 u1 p2 u2 p3 u3 p4 u4 : Int) (v : Vec4) :
    liftButterfly4Inv r p1 u1 p2 u2 p3 u3 p4 u4
      (liftButterfly4Fwd r p1 u1 p2 u2 p3 u3 p4 u4 v) = v := by
  simp only [liftButterfly4Fwd, liftButterfly4Inv]
  rw [liftInv_liftFwd r p3 u3, liftInv_liftFwd r p4 u4]
  rw [liftInv_liftFwd r p1 u1, liftInv_liftFwd r p2 u2]

/-- Universal exact right-inverse law for the 4-point integer lifting butterfly. -/
theorem liftButterfly4Fwd_inv (r : Int → Int)
    (p1 u1 p2 u2 p3 u3 p4 u4 : Int) (w : Vec4) :
    liftButterfly4Fwd r p1 u1 p2 u2 p3 u3 p4 u4
      (liftButterfly4Inv r p1 u1 p2 u2 p3 u3 p4 u4 w) = w := by
  simp only [liftButterfly4Fwd, liftButterfly4Inv]
  rw [liftFwd_liftInv r p1 u1, liftFwd_liftInv r p2 u2]
  rw [liftFwd_liftInv r p3 u3, liftFwd_liftInv r p4 u4]

/-! ## Section 5: Concrete Energy-Compaction Theorem (Adaptive Lifting vs. Fixed Walsh H_4) -/

/-- Correlated 4-lane rank-1 witness vector `[3, 4] ⊗ [100, 50]`. -/
def witnessVec4 : Vec4 := ⟨300, 400, 150, 200⟩

/-- Adaptive 2-stage Q16 integer lifting parameters for `witnessVec4`.
    Stage 1 aligns `(300, 400) -> (500, 0)` and `(150, 200) -> (250, 0)` with
    `p = 1/2 = 32768/65536`, `u = -4/5 ≈ -52429/65536`.
    Stage 2 aligns `(500, 250) -> (559, 0)` with
    `p ≈ 0.236068 ≈ 15471/65536`, `u ≈ -0.447214 ≈ -29309/65536`. -/
def witnessLifted4 : Vec4 :=
  liftButterfly4Fwd roundQ16
    32768 (-52429)   -- pair (0, 1)
    32768 (-52429)   -- pair (2, 3)
    15471 (-29309)   -- pair (0, 2)
    0 0              -- pair (1, 3) identity
    witnessVec4

/-- Fixed Walsh-Hadamard transform of `witnessVec4`. -/
def witnessWalsh4 : Vec4 :=
  fwht4 witnessVec4

/-- Explicit coefficient values demonstrating exact compaction of `witnessVec4`:
    adaptive Q16 lifting yields `(559, 0, 0, 0)` while Walsh `H_4` yields `(1050, -150, 350, -50)`. -/
theorem witness_transforms_exact :
    witnessLifted4 = ⟨559, 0, 0, 0⟩ ∧
    witnessWalsh4 = ⟨1050, -150, 350, -50⟩ := by
  decide

/-- The adaptive Q16 lifting butterfly recovers `witnessVec4` bit-for-bit. -/
theorem witness_roundtrip_exact :
    liftButterfly4Inv roundQ16
      32768 (-52429)
      32768 (-52429)
      15471 (-29309)
      0 0
      witnessLifted4 = witnessVec4 :=
  liftButterfly4Inv_fwd roundQ16 32768 (-52429) 32768 (-52429) 15471 (-29309) 0 0 witnessVec4

/-- Top-1 energy helper (leading coefficient squared, `x0^2`). -/
def leadEnergy1 (v : Vec4) : Int :=
  v.x0 * v.x0

/-- Top-2 energy helper for vectors ordered by decreasing leading magnitude (`x0^2 + x2^2`). -/
def top2Energy_02 (v : Vec4) : Int :=
  v.x0 * v.x0 + v.x2 * v.x2

/-- Cross-multiplied exact energy-compaction theorem (zero division, zero FP):
    On `witnessVec4 = (300, 400, 150, 200)`, adaptive Q16 3-step lifting achieves:
    - 100.0% normalized Top-1 energy vs. 88.2% (`1102500 / 1250000`) for fixed Walsh `H_4`;
    - 100.0% normalized Top-2 energy vs. 98.0% (`1225000 / 1250000`) for fixed Walsh `H_4`. -/
theorem adaptive_lifting_beats_walsh_topk :
    leadEnergy1 witnessLifted4 * energy4 witnessWalsh4 >
      leadEnergy1 witnessWalsh4 * energy4 witnessLifted4 ∧
    top2Energy_02 witnessLifted4 * energy4 witnessWalsh4 >
      top2Energy_02 witnessWalsh4 * energy4 witnessLifted4 ∧
    leadEnergy1 witnessLifted4 = energy4 witnessLifted4 ∧
    leadEnergy1 witnessWalsh4 = 1102500 ∧
    top2Energy_02 witnessWalsh4 = 1225000 ∧
    energy4 witnessWalsh4 = 1250000 := by
  decide

end Info.OrthLiftingRing0
