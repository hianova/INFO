/-
  Info.Coding — Pigeonhole Incompressibility, Kraft-McMillan, Bayes Mixture, KT & 32-bit E1/E2/E3
  ==================================================================================================
  Pure Lean 4 formalization (zero IO, zero sorryAx) of algorithmic information foundations:
    1. Pigeonhole Incompressibility No-Go (arbitrary n-bit strings)
    2. Kraft-McMillan Prefix-Tree Inequality
    3. Exact Solomonoff/Bayes Mixture Dominance & Krichevsky-Trofimov (KT) Recurrence
    4. Exact 32-bit E1/E2/E3 Binary Arithmetic Coder Partition & Renormalization Invariants.
-/
import Std.Tactic.BVDecide

namespace Info.Coding

/-! ## Section 1: Pigeonhole Principle & Incompressibility No-Go -/

private def swapFin {a : Nat} (i j x : Fin a) : Fin a :=
  if x = i then j else if x = j then i else x

private theorem swapFin_inj {a : Nat} (i j : Fin a) : Function.Injective (swapFin i j) := by
  intro x y h
  dsimp [swapFin] at h
  by_cases hxi : x = i <;> by_cases hyi : y = i <;>
    by_cases hxj : x = j <;> by_cases hyj : y = j <;>
    simp_all [Fin.ext_iff]

private theorem swapFin_right {a : Nat} (i j : Fin a) : swapFin i j j = i := by
  dsimp [swapFin]
  by_cases hj : j = i
  · simp [hj]
  · simp [hj]

theorem no_inj_fin_of_lt : ∀ (b a : Nat), b < a → (f : Fin a → Fin b) → ¬ Function.Injective f
  | 0, _a, hLt, f, _ => by
      have ha : 0 < _a := hLt
      exact Fin.elim0 (f ⟨0, ha⟩)
  | b + 1, a, hLt, f, hInj => by
      have haPos : 0 < a := Nat.lt_trans (Nat.zero_lt_succ b) hLt
      let a' := a - 1
      have hbLt : b < a' := by omega
      let last : Fin a := ⟨a', by omega⟩
      by_cases hHit : ∃ k : Fin a, (f k).val = b
      · obtain ⟨k, hk⟩ := hHit
        let g : Fin a → Fin (b + 1) := fun x => f (swapFin k last x)
        have hgInj : Function.Injective g := fun x y hxy =>
          swapFin_inj k last (hInj hxy)
        have hgLast : g last = ⟨b, Nat.lt_succ_self b⟩ := by
          dsimp [g]
          rw [swapFin_right k last]
          exact Fin.ext hk
        let g' : Fin a' → Fin b := fun x =>
          let fx := g ⟨x.val, by omega⟩
          ⟨fx.val, by
            have hne : (⟨x.val, by omega⟩ : Fin a) ≠ last := by
              intro hEq
              have hv : x.val = a' := congrArg Fin.val hEq
              omega
            have hNeVal : fx ≠ g last := fun hEq => hne (hgInj hEq)
            have hNotB : fx.val ≠ b := by
              intro hvb
              apply hNeVal
              apply Fin.ext
              rw [hvb, hgLast]
            have hBound := fx.isLt
            omega⟩
        have hg'Inj : Function.Injective g' := by
          intro x y hxy
          have hv : (g' x).val = (g' y).val := congrArg Fin.val hxy
          change (g ⟨x.val, by omega⟩).val = (g ⟨y.val, by omega⟩).val at hv
          have hFin : (⟨x.val, by omega⟩ : Fin a) = ⟨y.val, by omega⟩ := hgInj (Fin.ext hv)
          exact Fin.ext (congrArg (Fin.val : Fin a → Nat) hFin)
        exact no_inj_fin_of_lt b a' hbLt g' hg'Inj
      · let f' : Fin a' → Fin b := fun x =>
          let fx := f ⟨x.val, by omega⟩
          ⟨fx.val, by
            have hNotB : fx.val ≠ b := fun hvb => hHit ⟨⟨x.val, by omega⟩, hvb⟩
            have hBound := fx.isLt
            omega⟩
        have hf'Inj : Function.Injective f' := by
          intro x y hxy
          have hv : (f' x).val = (f' y).val := congrArg Fin.val hxy
          change (f ⟨x.val, by omega⟩).val = (f ⟨y.val, by omega⟩).val at hv
          have hFin : (⟨x.val, by omega⟩ : Fin a) = ⟨y.val, by omega⟩ := hInj (Fin.ext hv)
          exact Fin.ext (congrArg (Fin.val : Fin a → Nat) hFin)
        exact no_inj_fin_of_lt b a' hbLt f' hf'Inj

theorem pigeonhole_fin_nogo (a b : Nat) (hLt : b < a) (f : Fin a → Fin b) :
    ¬ Function.Injective f :=
  no_inj_fin_of_lt b a hLt f

theorem pigeonhole_bitvec_compression_nogo (n k : Nat) (hLt : k < 2 ^ n) (enc : BitVec n → Fin k) :
    ¬ Function.Injective enc := by
  intro hInj
  let g : Fin (2 ^ n) → Fin k := fun x => enc (BitVec.ofFin x)
  have hgInj : Function.Injective g := by
    intro x y hxy
    have hBv : BitVec.ofFin x = BitVec.ofFin y := hInj hxy
    exact BitVec.ofFin.inj hBv
  exact pigeonhole_fin_nogo (2 ^ n) k hLt g hgInj

def bitsToNat : List Bool → Nat
  | []      => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

theorem bitsToNat_lt (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
      cases b <;> simp [bitsToNat, List.length_cons, Nat.pow_succ] <;> omega

theorem bitsToNat_inj_same_len : ∀ (xs ys : List Bool),
    xs.length = ys.length → bitsToNat xs = bitsToNat ys → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hLen, hVal => by
      simp only [List.length_cons] at hLen
      simp only [bitsToNat] at hVal
      have hxy : x = y := by cases x <;> cases y <;> simp at hVal ⊢ <;> omega
      subst hxy
      have hSub : bitsToNat xs = bitsToNat ys := by cases x <;> omega
      rw [bitsToNat_inj_same_len xs ys (by omega) hSub]

def shortBitsRank (bs : List Bool) : Nat :=
  (2 ^ bs.length - 1) + bitsToNat bs

theorem shortBitsRank_bound (bs : List Bool) (n : Nat) (hLen : bs.length < n) :
    shortBitsRank bs < 2 ^ n := by
  dsimp [shortBitsRank]
  have h1 : bitsToNat bs < 2 ^ bs.length := bitsToNat_lt bs
  have h2 : 2 ^ bs.length ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hPowPos : 1 ≤ 2 ^ bs.length := Nat.one_le_pow _ _ (by decide)
  have hnPos : 1 ≤ n := by omega
  have hPowN : 2 ^ n = 2 ^ (n - 1) * 2 := by
    calc
      2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (2 ^ ·) (Nat.sub_add_cancel hnPos).symm
      _ = 2 ^ (n - 1) * 2 := Nat.pow_succ _ _
  omega

private theorem shortBitsRank_len_lt_right (xs ys : List Bool) (hLt : xs.length < ys.length) :
    shortBitsRank xs < shortBitsRank ys := by
  have hx : bitsToNat xs < 2 ^ xs.length := bitsToNat_lt xs
  have hPowPosX : 1 ≤ 2 ^ xs.length := Nat.one_le_pow _ _ (by decide)
  have hLe : 2 ^ xs.length * 2 ≤ 2 ^ ys.length := by
    rw [← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) hLt
  calc
    shortBitsRank xs = (2 ^ xs.length - 1) + bitsToNat xs := rfl
    _ < (2 ^ xs.length - 1) + 2 ^ xs.length := Nat.add_lt_add_left hx _
    _ = 2 ^ xs.length * 2 - 1 := by omega
    _ ≤ 2 ^ ys.length - 1 := Nat.sub_le_sub_right hLe 1
    _ ≤ shortBitsRank ys := Nat.le_add_right _ _

theorem shortBitsRank_inj (xs ys : List Bool) (h : shortBitsRank xs = shortBitsRank ys) :
    xs = ys := by
  by_cases hLen : xs.length = ys.length
  · dsimp [shortBitsRank] at h
    rw [hLen] at h
    have hNat : bitsToNat xs = bitsToNat ys := by omega
    exact bitsToNat_inj_same_len xs ys hLen hNat
  · by_cases hLt : xs.length < ys.length
    · exact absurd h (Nat.ne_of_lt (shortBitsRank_len_lt_right xs ys hLt))
    · have hGt : ys.length < xs.length := by omega
      exact absurd h.symm (Nat.ne_of_lt (shortBitsRank_len_lt_right ys xs hGt))

theorem no_strict_all_compressor (n : Nat) (enc : BitVec n → List Bool)
    (hInj : Function.Injective enc) (hAllShort : ∀ x : BitVec n, (enc x).length < n) :
    False := by
  have hAllStrict : ∀ x : BitVec n, shortBitsRank (enc x) < 2 ^ n - 1 := by
    intro x
    have hL := hAllShort x
    have h1 := bitsToNat_lt (enc x)
    have h2 : 2 ^ (enc x).length ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hPowPos : 1 ≤ 2 ^ (enc x).length := Nat.one_le_pow _ _ (by decide)
    have hnPos : 1 ≤ n := by omega
    have hPowN : 2 ^ n = 2 ^ (n - 1) * 2 := by
      calc
        2 ^ n = 2 ^ ((n - 1) + 1) := congrArg (2 ^ ·) (Nat.sub_add_cancel hnPos).symm
        _ = 2 ^ (n - 1) * 2 := Nat.pow_succ _ _
    dsimp [shortBitsRank]
    omega
  let g' : BitVec n → Fin (2 ^ n - 1) := fun x => ⟨shortBitsRank (enc x), hAllStrict x⟩
  have hg'Inj : Function.Injective g' := fun x y hxy =>
    hInj (shortBitsRank_inj (enc x) (enc y) (congrArg Fin.val hxy))
  have hLt : 2 ^ n - 1 < 2 ^ n := by
    have hPos : 0 < 2 ^ n := Nat.pow_pos (by decide)
    omega
  exact pigeonhole_bitvec_compression_nogo n (2 ^ n - 1) hLt g' hg'Inj

/-! ## Section 2: Kraft-McMillan Prefix-Tree Inequality -/

inductive CodeTree where
  | leaf : CodeTree
  | node : CodeTree → CodeTree → CodeTree
  deriving Repr, DecidableEq, Inhabited

def CodeTree.maxDepth : CodeTree → Nat
  | .leaf     => 0
  | .node l r => 1 + max l.maxDepth r.maxDepth

def CodeTree.isFull : CodeTree → Bool
  | .leaf     => true
  | .node l r => l.isFull && r.isFull

def kraftNum : Nat → CodeTree → Nat
  | d, .leaf         => 2 ^ d
  | d + 1, .node l r => kraftNum d l + kraftNum d r
  | 0, .node _ _     => 0

theorem kraft_prefix_tree_bound (t : CodeTree) :
    ∀ d : Nat, t.maxDepth ≤ d → kraftNum d t ≤ 2 ^ d := by
  induction t with
  | leaf =>
      intro d _
      simp [kraftNum]
  | node l r ihl ihr =>
      intro d hd
      cases d with
      | zero =>
          simp [CodeTree.maxDepth] at hd
      | succ d' =>
          simp only [CodeTree.maxDepth] at hd
          have hl : l.maxDepth ≤ d' := by omega
          have hr : r.maxDepth ≤ d' := by omega
          have h1 := ihl d' hl
          have h2 := ihr d' hr
          simp only [kraftNum, Nat.pow_succ]
          omega

theorem kraft_full_tree_eq (t : CodeTree) :
    ∀ d : Nat, t.isFull = true → t.maxDepth ≤ d → kraftNum d t = 2 ^ d := by
  induction t with
  | leaf =>
      intro d _ _
      simp [kraftNum]
  | node l r ihl ihr =>
      intro d hFull hd
      cases d with
      | zero =>
          simp [CodeTree.maxDepth] at hd
      | succ d' =>
          simp only [CodeTree.isFull, Bool.and_eq_true] at hFull
          simp only [CodeTree.maxDepth] at hd
          have h1 := ihl d' hFull.1 (by omega)
          have h2 := ihr d' hFull.2 (by omega)
          simp only [kraftNum, Nat.pow_succ]
          omega

theorem kraft_root_branch_split (l r : CodeTree) (d : Nat)
    (hl : l.maxDepth ≤ d) (hr : r.maxDepth ≤ d) :
    kraftNum d l + kraftNum d r ≤ 2 ^ (d + 1) := by
  have h1 := kraft_prefix_tree_bound l d hl
  have h2 := kraft_prefix_tree_bound r d hr
  rw [Nat.pow_succ]
  omega

/-! ## Section 3: Exact Solomonoff/Bayes Mixture Dominance & KT Conservation -/

private theorem foldl_add_init (ms : List (Nat × Nat)) (acc : Nat) :
    ms.foldl (fun a mp => a + mp.1 * mp.2) acc =
      acc + ms.foldl (fun a mp => a + mp.1 * mp.2) 0 := by
  induction ms generalizing acc with
  | nil => simp
  | cons hd tl ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (acc + hd.1 * hd.2), ih (hd.1 * hd.2)]
      omega

theorem bayes_mixture_dominance_list : ∀ (ms : List (Nat × Nat)) (i : Nat) (hi : i < ms.length),
    (ms[i]).1 * (ms[i]).2 ≤ ms.foldl (fun acc mp => acc + mp.1 * mp.2) 0
  | [], _, hi => by simp at hi
  | hd :: tl, 0, _ => by
      simp only [List.getElem_cons_zero, List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init]
      omega
  | hd :: tl, i + 1, hi => by
      simp only [List.getElem_cons_succ, List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init]
      have hSub := bayes_mixture_dominance_list tl i (by simp at hi; omega)
      omega

theorem bayes_mixture_dominance_two (w1 w2 p1 p2 : Nat) :
    w1 * p1 ≤ w1 * p1 + w2 * p2 ∧ w2 * p2 ≤ w1 * p1 + w2 * p2 := by
  omega

theorem kt_step_conservation (a b : Nat) :
    (2 * a + 1) + (2 * b + 1) = 2 * (a + b + 1) := by
  omega

theorem kt_exchangeable_two_step (a b : Nat) :
    (2 * a + 1) * (2 * b + 1) = (2 * b + 1) * (2 * a + 1) :=
  Nat.mul_comm _ _

theorem kt_balanced_half_prob (n : Nat) :
    2 * (2 * n + 1) = 2 * (n + n + 1) := by
  omega

/-! ## Section 4: Exact 32-bit E1/E2/E3 Binary Arithmetic Coder Invariants (`bv_decide`) -/

def span48 (low high : BitVec 32) : BitVec 48 :=
  (high - low).zeroExtend 48 + 1#48

def arithMid (low high p : BitVec 32) : BitVec 32 :=
  low + (((span48 low high * p.zeroExtend 48) >>> 12).truncate 32 - 1#32)

theorem arith_split_valid_bv32 (low high p : BitVec 32)
    (hOrd : low ≤ high)
    (hSpan : 0x40000000#32 ≤ high - low)
    (hpLo : 1#32 ≤ p)
    (hpHi : p ≤ 4095#32) :
    low ≤ arithMid low high p ∧ arithMid low high p < high := by
  unfold arithMid span48
  bv_decide

theorem arith_split_partition_bv32 (low high p code : BitVec 32)
    (hOrd : low ≤ code)
    (hHi : code ≤ high)
    (hSpan : 0x40000000#32 ≤ high - low)
    (hpLo : 1#32 ≤ p)
    (hpHi : p ≤ 4095#32) :
    (code ≤ arithMid low high p ∧ low ≤ code ∧ code ≤ arithMid low high p) ∨
      (arithMid low high p + 1#32 ≤ code ∧ code ≤ high) := by
  unfold arithMid span48
  bv_decide

theorem arith_decode_recovers_bit_bv32 (low high p code : BitVec 32)
    (hLo : low ≤ code)
    (hHi : code ≤ high)
    (hSpan : 0x40000000#32 ≤ high - low)
    (hpLo : 1#32 ≤ p)
    (hpHi : p ≤ 4095#32) :
    (code ≤ arithMid low high p ↔ ¬ (arithMid low high p + 1#32 ≤ code)) := by
  unfold arithMid span48
  bv_decide

theorem arith_e1_preserve_order_bv32 (low high code : BitVec 32)
    (hLo : low ≤ code) (hHi : code ≤ high) (hLt : low < high)
    (hHalf : high < 0x80000000#32) :
    (low <<< 1) ≤ (code <<< 1) ∧
      (code <<< 1) ≤ ((high <<< 1) ||| 1#32) ∧
      (low <<< 1) < ((high <<< 1) ||| 1#32) := by
  bv_decide

theorem arith_e2_preserve_order_bv32 (low high code : BitVec 32)
    (hLo : low ≤ code) (hHi : code ≤ high) (hLt : low < high)
    (hHalf : 0x80000000#32 ≤ low) :
    ((low - 0x80000000#32) <<< 1) ≤ ((code - 0x80000000#32) <<< 1) ∧
      ((code - 0x80000000#32) <<< 1) ≤ (((high - 0x80000000#32) <<< 1) ||| 1#32) ∧
      ((low - 0x80000000#32) <<< 1) < (((high - 0x80000000#32) <<< 1) ||| 1#32) := by
  bv_decide

theorem arith_e3_preserve_order_bv32 (low high code : BitVec 32)
    (hLo : low ≤ code) (hHi : code ≤ high) (hLt : low < high)
    (hQ1 : 0x40000000#32 ≤ low)
    (hQ3 : high < 0xC0000000#32) :
    ((low - 0x40000000#32) <<< 1) ≤ ((code - 0x40000000#32) <<< 1) ∧
      ((code - 0x40000000#32) <<< 1) ≤ (((high - 0x40000000#32) <<< 1) ||| 1#32) ∧
      ((low - 0x40000000#32) <<< 1) < (((high - 0x40000000#32) <<< 1) ||| 1#32) := by
  bv_decide

/-! ## Section 5: Structural α-Canonicalization & Joint MDL Abstraction Algebra -/

/-- First-appearance De Bruijn index of an identifier token inside `xs`. -/
def firstIdx : List Nat → Nat → Nat
  | [], _ => 0
  | hd :: tl, x => if hd = x then 0 else 1 + firstIdx tl x

/-- Alpha-equivalence canonicalizer mapping each identifier to its first-appearance index. -/
def deBruijnCanon (xs : List Nat) : List Nat :=
  xs.map (firstIdx xs)

private theorem firstIdx_map_inj_on (ys : List Nat) (g : Nat → Nat) (x : Nat)
    (hInj : ∀ z ∈ ys, g z = g x → z = x) :
    firstIdx (ys.map g) (g x) = firstIdx ys x := by
  induction ys with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.map_cons, firstIdx]
    by_cases h : hd = x
    · subst h
      simp
    · have hNe : g hd ≠ g x := fun he => h (hInj hd List.mem_cons_self he)
      simp only [h, hNe, ite_false]
      have hTail : ∀ z ∈ tl, g z = g x → z = x := fun z hz =>
        hInj z (List.mem_cons_of_mem hd hz)
      rw [ih hTail]

/-- First-appearance De Bruijn indices distinguish all tokens occurring in a stream. -/
theorem firstIdx_inj_on_mem (xs : List Nat) (x y : Nat)
    (hx : x ∈ xs) (hy : y ∈ xs) (h : firstIdx xs x = firstIdx xs y) : x = y := by
  induction xs with
  | nil => simp at hx
  | cons hd tl ih =>
    simp only [firstIdx] at h
    by_cases h1 : hd = x <;> by_cases h2 : hd = y
    · subst h1; exact h2
    · subst h1; simp only [ite_true, h2, ite_false] at h; omega
    · subst h2; simp only [h1, ite_false, ite_true] at h; omega
    · simp only [h1, h2, ite_false] at h
      have hx' : x ∈ tl := List.mem_of_ne_of_mem (Ne.symm h1) hx
      have hy' : y ∈ tl := List.mem_of_ne_of_mem (Ne.symm h2) hy
      exact ih hx' hy' (by omega)

/-- Renaming tokens by any injective renaming preserves the canonical De Bruijn stream exactly. -/
theorem deBruijnCanon_map_inj (f : Nat → Nat) (hf : ∀ a b, f a = f b → a = b) (xs : List Nat) :
    deBruijnCanon (xs.map f) = deBruijnCanon xs := by
  unfold deBruijnCanon
  rw [List.map_map]
  apply List.map_congr_left
  intro x _
  exact firstIdx_map_inj_on xs f x (fun z _ hfz => hf z x hfz)

/-- Repeated α-canonicalization is idempotent: canonical form is a fixed point. -/
theorem deBruijnCanon_idempotent (xs : List Nat) :
    deBruijnCanon (deBruijnCanon xs) = deBruijnCanon xs := by
  unfold deBruijnCanon
  rw [List.map_map]
  apply List.map_congr_left
  intro x hx
  exact firstIdx_map_inj_on xs (firstIdx xs) x
    (fun z hz hEq => firstIdx_inj_on_mem xs z x hz hx hEq)

private theorem sum_fst_le_sum_snd (pairs : List (Nat × Nat)) (hDom : ∀ p ∈ pairs, p.1 ≤ p.2) :
    (pairs.map Prod.fst).sum ≤ (pairs.map Prod.snd).sum := by
  induction pairs with
  | nil => simp
  | cons p tl ih =>
    simp only [List.map_cons, List.sum_cons]
    have hp : p.1 ≤ p.2 := hDom p List.mem_cons_self
    have htl : (tl.map Prod.fst).sum ≤ (tl.map Prod.snd).sum :=
      ih (fun q hq => hDom q (List.mem_cons_of_mem p hq))
    omega

/-- No Free Abstraction (Occam MDL Penalty): extracting a non-trivial shared module `M`
    when instances fail to compress modulo `M` strictly worsens total description length. -/
theorem mdl_no_free_abstraction (pairs : List (Nat × Nat)) (lM : Nat)
    (hDom : ∀ p ∈ pairs, p.1 ≤ p.2) (hPos : 0 < lM) :
    (pairs.map Prod.fst).sum < lM + (pairs.map Prod.snd).sum := by
  have h := sum_fst_le_sum_snd pairs hDom
  omega

private theorem sum_save_delta (pairs : List (Nat × Nat)) (delta : Nat)
    (hSave : ∀ p ∈ pairs, p.2 + delta ≤ p.1) :
    (pairs.map Prod.snd).sum + pairs.length * delta ≤ (pairs.map Prod.fst).sum := by
  induction pairs with
  | nil => simp
  | cons p tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hp : p.2 + delta ≤ p.1 := hSave p List.mem_cons_self
    have htl : (tl.map Prod.snd).sum + tl.length * delta ≤ (tl.map Prod.fst).sum :=
      ih (fun q hq => hSave q (List.mem_cons_of_mem p hq))
    omega

/-- Joint MDL Breakeven: extracting `M` strictly decreases total description length once the
    per-clone conditional savings `pairs.length * delta` exceed `L(M)`. -/
theorem mdl_refactor_breakeven (pairs : List (Nat × Nat)) (lM delta : Nat)
    (hSave : ∀ p ∈ pairs, p.2 + delta ≤ p.1) (hBreak : lM < pairs.length * delta) :
    lM + (pairs.map Prod.snd).sum < (pairs.map Prod.fst).sum := by
  have h := sum_save_delta pairs delta hSave
  omega

/-- Asymmetric Conditional Hierarchy Law: given the algorithmic chain rule
    `L(A) + L(B|A) = L(B) + L(A|B)`, `A` subsumes `B` (`L(B|A) < L(A|B)`) iff `L(B) < L(A)`. -/
theorem mdl_asymmetric_hierarchy (lA lB lBA lAB : Nat) (hChain : lA + lBA = lB + lAB) :
    lBA < lAB ↔ lB < lA := by
  omega

/-- Physical-Machine Accounting (No Free Gerrymandering): moving `k` bits from payload `P` into
    a specialized machine `M'` (`lM' = lM + k`, saving at most `k` bits in `P'`) cannot lower the
    two-part Hutter total `|M| + |P|`. -/
theorem gerrymandering_no_free_lunch (lM lP k lM' lP' : Nat)
    (hM : lM' = lM + k) (hP : lP ≤ lP' + k) :
    lM + lP ≤ lM' + lP' := by
  omega

/-- Finite Pigeonhole No-Gerrymandering: for injective two-part descriptions `(machine, program)`,
    no cheating decomposition `(M, p)` can beat `n` bits on all `2^n` strings simultaneously. -/
theorem two_part_no_free_gerrymandering (n : Nat) (enc : BitVec n → List Bool × List Bool)
    (hInj : Function.Injective (fun x => (enc x).1 ++ (enc x).2))
    (hShort : ∀ x, (enc x).1.length + (enc x).2.length < n) : False :=
  no_strict_all_compressor n (fun x => (enc x).1 ++ (enc x).2) hInj
    (fun x => by
      rw [List.length_append]
      exact hShort x)

/-- Levin Kt Physical-Resource Monotonicity: machine construction cost, payload length, and
    log-time decode work are monotonically non-negative in `Kt = |M| + |p| + log2(t)`. -/
theorem levin_kt_monotonicity (m1 p1 t1 m2 p2 t2 : Nat)
    (hM : m1 ≤ m2) (hP : p1 ≤ p2) (hT : t1 ≤ t2) :
    m1 + p1 + t1 ≤ m2 + p2 + t2 := by
  omega

/-- Physical Time-vs-Bit Tradeoff Dominance: a codec saving `save` bits in payload while inflating
    `log2(decode_time)` by strictly more than `save` worsens total Levin `Kt` cost. -/
theorem levin_kt_time_tradeoff_dominance (lM lP1 lP2 logT1 logT2 save : Nat)
    (hSave : lP2 + save = lP1) (hSlow : logT1 + save < logT2) :
    lM + lP1 + logT1 < lM + lP2 + logT2 := by
  omega

/-- Physical-Law Discovery MDL Breakeven: a candidate physical law `L` strictly beats the raw
    reference complexity `cRaw` iff both residuals drop (`cRes < cRaw`) and `|L| < cRaw - cRes`. -/
theorem physics_law_mdl_breakeven (cRaw lLaw cRes : Nat) :
    lLaw + cRes < cRaw ↔ cRes < cRaw ∧ lLaw < cRaw - cRes := by
  omega

/-! ## Section 6: Constructive Finite Kraft Inequality & Prefix-Free MDL Additivity/Subadditivity -/

/-- `u` is a prefix of `v` iff `u ++ suf = v` for some suffix `suf`. -/
def isPrefix (u v : List Bool) : Prop :=
  ∃ suf : List Bool, u ++ suf = v

/-- Pairwise prefix-freeness of a finite codeword list (no distinct index is a prefix of another). -/
def PairwisePrefixFree (cs : List (List Bool)) : Prop :=
  ∀ i j (hi : i < cs.length) (hj : j < cs.length), i ≠ j → ¬ isPrefix cs[i] cs[j]

/-- Integer-scaled Kraft sum `∑_{w ∈ cs} 2^(D - |w|)` for cutoff depth `D`. -/
def kraftWeightedSum (D : Nat) (cs : List (List Bool)) : Nat :=
  (cs.map (fun w => 2 ^ (D - w.length))).sum

private theorem isPrefix_nil (v : List Bool) : isPrefix [] v :=
  ⟨v, rfl⟩

private theorem isPrefix_cons_iff (b1 b2 : Bool) (u v : List Bool) :
    isPrefix (b1 :: u) (b2 :: v) ↔ b1 = b2 ∧ isPrefix u v := by
  constructor
  · rintro ⟨suf, h⟩
    simp only [List.cons_append, List.cons.injEq] at h
    exact ⟨h.1, ⟨suf, h.2⟩⟩
  · rintro ⟨rfl, ⟨suf, rfl⟩⟩
    exact ⟨suf, rfl⟩

private theorem isPrefix_length_le {u v : List Bool} (h : isPrefix u v) : u.length ≤ v.length := by
  obtain ⟨suf, rfl⟩ := h
  simp

private theorem pairwisePrefixFree_singleton_of_nil (cs : List (List Bool))
    (hPF : PairwisePrefixFree cs) (hNil : [] ∈ cs) : cs.length ≤ 1 := by
  by_cases hGt : 1 < cs.length
  · obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp hNil
    have hj : (if i = 0 then 1 else 0) < cs.length := by split <;> omega
    have hNe : i ≠ (if i = 0 then 1 else 0) := by split <;> omega
    have hPfx : isPrefix cs[i] cs[if i = 0 then 1 else 0] := by
      rw [hEq]
      exact isPrefix_nil _
    exact absurd hPfx (hPF i (if i = 0 then 1 else 0) hi hj hNe)
  · omega

private def stripBit (b : Bool) : List (List Bool) → List (List Bool)
  | [] => []
  | [] :: tl => stripBit b tl
  | (c :: w) :: tl => if c = b then w :: stripBit b tl else stripBit b tl

private theorem stripBit_mem_iff (b : Bool) (cs : List (List Bool)) (w : List Bool) :
    w ∈ stripBit b cs ↔ (b :: w) ∈ cs := by
  induction cs with
  | nil => simp [stripBit]
  | cons x tl ih =>
    cases x with
    | nil =>
      simp only [stripBit, List.mem_cons]
      constructor
      · intro h; exact Or.inr (ih.mp h)
      · rintro (h | h)
        · cases h
        · exact ih.mpr h
    | cons c xs =>
      simp only [stripBit]
      by_cases hcb : c = b
      · subst hcb
        simp only [ite_true, List.mem_cons, List.cons.injEq, true_and, ih]
      · simp only [hcb, ite_false, List.mem_cons, List.cons.injEq, ih]
        constructor
        · intro h; exact Or.inr h
        · rintro (h | h)
          · exact absurd h.1.symm hcb
          · exact h

private theorem stripBit_getElem_orig (b : Bool) :
    ∀ (cs : List (List Bool)) (i : Nat) (hi : i < (stripBit b cs).length),
      ∃ j : Nat, ∃ hj : j < cs.length, cs[j] = b :: (stripBit b cs)[i]
  | [], i, hi => by simp [stripBit] at hi
  | [] :: tl, i, hi => by
    simp only [stripBit] at hi
    obtain ⟨j, hj, hEq⟩ := stripBit_getElem_orig b tl i hi
    exact ⟨j + 1, by simp; omega, hEq⟩
  | (c :: xs) :: tl, i, hi => by
    cases c <;> cases b
    · simp only [stripBit, ite_true] at hi ⊢
      cases i with
      | zero => exact ⟨0, by simp, rfl⟩
      | succ i' =>
        obtain ⟨j, hj, hEq⟩ := stripBit_getElem_orig false tl i' (by simp at hi; omega)
        exact ⟨j + 1, by simp; omega, hEq⟩
    · simp only [stripBit, Bool.false_eq_true, ite_false] at hi ⊢
      obtain ⟨j, hj, hEq⟩ := stripBit_getElem_orig true tl i hi
      exact ⟨j + 1, by simp; omega, hEq⟩
    · simp only [stripBit, Bool.true_eq_false, ite_false] at hi ⊢
      obtain ⟨j, hj, hEq⟩ := stripBit_getElem_orig false tl i hi
      exact ⟨j + 1, by simp; omega, hEq⟩
    · simp only [stripBit, ite_true] at hi ⊢
      cases i with
      | zero => exact ⟨0, by simp, rfl⟩
      | succ i' =>
        obtain ⟨j, hj, hEq⟩ := stripBit_getElem_orig true tl i' (by simp at hi; omega)
        exact ⟨j + 1, by simp; omega, hEq⟩

private theorem stripBit_getElem_inj (b : Bool) :
    ∀ (cs : List (List Bool)) (i1 i2 : Nat)
      (h1 : i1 < (stripBit b cs).length) (h2 : i2 < (stripBit b cs).length),
      i1 ≠ i2 →
      ∃ j1 j2 : Nat, ∃ hj1 : j1 < cs.length, ∃ hj2 : j2 < cs.length,
        j1 ≠ j2 ∧ cs[j1] = b :: (stripBit b cs)[i1] ∧ cs[j2] = b :: (stripBit b cs)[i2]
  | [], i1, _, h1, _, _ => by simp [stripBit] at h1
  | [] :: tl, i1, i2, h1, h2, hNe => by
    simp only [stripBit] at h1 h2
    obtain ⟨j1, j2, hj1, hj2, hJNe, hE1, hE2⟩ := stripBit_getElem_inj b tl i1 i2 h1 h2 hNe
    exact ⟨j1 + 1, j2 + 1, by simp; omega, by simp; omega, by omega, hE1, hE2⟩
  | (c :: xs) :: tl, i1, i2, h1, h2, hNe => by
    cases c <;> cases b
    · simp only [stripBit, ite_true] at h1 h2 ⊢
      cases i1 with
      | zero =>
        cases i2 with
        | zero => exact absurd rfl hNe
        | succ i2' =>
          obtain ⟨j2, hj2, hE2⟩ := stripBit_getElem_orig false tl i2' (by simp at h2; omega)
          exact ⟨0, j2 + 1, by simp, by simp; omega, by omega, rfl, hE2⟩
      | succ i1' =>
        cases i2 with
        | zero =>
          obtain ⟨j1, hj1, hE1⟩ := stripBit_getElem_orig false tl i1' (by simp at h1; omega)
          exact ⟨j1 + 1, 0, by simp; omega, by simp, by omega, hE1, rfl⟩
        | succ i2' =>
          obtain ⟨j1, j2, hj1, hj2, hJNe, hE1, hE2⟩ :=
            stripBit_getElem_inj false tl i1' i2' (by simp at h1; omega) (by simp at h2; omega) (by omega)
          exact ⟨j1 + 1, j2 + 1, by simp; omega, by simp; omega, by omega, hE1, hE2⟩
    · simp only [stripBit, Bool.false_eq_true, ite_false] at h1 h2 ⊢
      obtain ⟨j1, j2, hj1, hj2, hJNe, hE1, hE2⟩ := stripBit_getElem_inj true tl i1 i2 h1 h2 hNe
      exact ⟨j1 + 1, j2 + 1, by simp; omega, by simp; omega, by omega, hE1, hE2⟩
    · simp only [stripBit, Bool.true_eq_false, ite_false] at h1 h2 ⊢
      obtain ⟨j1, j2, hj1, hj2, hJNe, hE1, hE2⟩ := stripBit_getElem_inj false tl i1 i2 h1 h2 hNe
      exact ⟨j1 + 1, j2 + 1, by simp; omega, by simp; omega, by omega, hE1, hE2⟩
    · simp only [stripBit, ite_true] at h1 h2 ⊢
      cases i1 with
      | zero =>
        cases i2 with
        | zero => exact absurd rfl hNe
        | succ i2' =>
          obtain ⟨j2, hj2, hE2⟩ := stripBit_getElem_orig true tl i2' (by simp at h2; omega)
          exact ⟨0, j2 + 1, by simp, by simp; omega, by omega, rfl, hE2⟩
      | succ i1' =>
        cases i2 with
        | zero =>
          obtain ⟨j1, hj1, hE1⟩ := stripBit_getElem_orig true tl i1' (by simp at h1; omega)
          exact ⟨j1 + 1, 0, by simp; omega, by simp, by omega, hE1, rfl⟩
        | succ i2' =>
          obtain ⟨j1, j2, hj1, hj2, hJNe, hE1, hE2⟩ :=
            stripBit_getElem_inj true tl i1' i2' (by simp at h1; omega) (by simp at h2; omega) (by omega)
          exact ⟨j1 + 1, j2 + 1, by simp; omega, by simp; omega, by omega, hE1, hE2⟩

private theorem pairwisePrefixFree_stripBit (b : Bool) (cs : List (List Bool))
    (hPF : PairwisePrefixFree cs) : PairwisePrefixFree (stripBit b cs) := by
  intro i1 i2 hi1 hi2 hNe hPfx
  obtain ⟨j1, j2, hj1, hj2, hJNe, hE1, hE2⟩ := stripBit_getElem_inj b cs i1 i2 hi1 hi2 hNe
  have hBig : isPrefix cs[j1] cs[j2] := by
    rw [hE1, hE2]
    exact (isPrefix_cons_iff b b _ _).mpr ⟨rfl, hPfx⟩
  exact hPF j1 j2 hj1 hj2 hJNe hBig

private theorem kraftWeightedSum_split (D : Nat) (cs : List (List Bool))
    (hNoNil : [] ∉ cs) (hLen : ∀ w ∈ cs, w.length ≤ D + 1) :
    kraftWeightedSum (D + 1) cs =
      kraftWeightedSum D (stripBit false cs) + kraftWeightedSum D (stripBit true cs) := by
  induction cs with
  | nil => simp [kraftWeightedSum, stripBit]
  | cons w tl ih =>
    have hWNotNil : w ≠ [] := fun h => hNoNil (h ▸ List.mem_cons_self)
    have hTlNoNil : [] ∉ tl := fun h => hNoNil (List.mem_cons_of_mem w h)
    have hTlLen : ∀ x ∈ tl, x.length ≤ D + 1 := fun x hx => hLen x (List.mem_cons_of_mem w hx)
    have hIh := ih hTlNoNil hTlLen
    cases w with
    | nil => exact absurd rfl hWNotNil
    | cons b ws =>
      have hWL : ws.length + 1 ≤ D + 1 := by
        simpa [List.length_cons] using hLen (b :: ws) List.mem_cons_self
      have hExp : (D + 1) - (b :: ws).length = D - ws.length := by
        simp only [List.length_cons]
        omega
      cases b <;> simp [kraftWeightedSum, stripBit] at hIh ⊢ <;> omega

/-- 34. Constructive Finite Kraft Inequality: for any pairwise prefix-free finite list of
        binary codewords `cs` with lengths `≤ D`, the Kraft sum `∑ 2^(D - |w|) ≤ 2^D`. -/
theorem kraft_prefix_free_sum_le :
    ∀ (D : Nat) (cs : List (List Bool)),
      PairwisePrefixFree cs → (∀ w ∈ cs, w.length ≤ D) → kraftWeightedSum D cs ≤ 2 ^ D
  | 0, cs, hPF, hLen => by
    cases cs with
    | nil => simp [kraftWeightedSum]
    | cons w tl =>
      have hw0 : w.length = 0 := by
        have := hLen w List.mem_cons_self
        omega
      have hwNil : w = [] := List.eq_nil_of_length_eq_zero hw0
      cases tl with
      | nil =>
        simp [kraftWeightedSum]
      | cons w2 tl2 =>
        have hw20 : w2.length = 0 := by
          have := hLen w2 (List.mem_cons_of_mem w List.mem_cons_self)
          omega
        have hw2Nil : w2 = [] := List.eq_nil_of_length_eq_zero hw20
        have hPfx : isPrefix (w :: w2 :: tl2)[0] (w :: w2 :: tl2)[1] := by
          change isPrefix w w2
          rw [hwNil, hw2Nil]
          exact isPrefix_nil []
        exact absurd hPfx (hPF 0 1 (by simp) (by simp) (by decide))
  | D + 1, cs, hPF, hLen => by
    by_cases hEmpty : [] ∈ cs
    · have hCard : cs.length ≤ 1 := pairwisePrefixFree_singleton_of_nil cs hPF hEmpty
      cases cs with
      | nil => simp [kraftWeightedSum]
      | cons w tl =>
        cases tl with
        | nil =>
          have hSub : (D + 1) - w.length ≤ D + 1 := Nat.sub_le _ _
          have hPow : 2 ^ ((D + 1) - w.length) ≤ 2 ^ (D + 1) :=
            Nat.pow_le_pow_right (by decide) hSub
          simpa [kraftWeightedSum] using hPow
        | cons _ _ =>
          simp at hCard
    · rw [kraftWeightedSum_split D cs hEmpty hLen]
      have h0 : kraftWeightedSum D (stripBit false cs) ≤ 2 ^ D :=
        kraft_prefix_free_sum_le D (stripBit false cs) (pairwisePrefixFree_stripBit false cs hPF)
          (fun w hw => by
            have hm := (stripBit_mem_iff false cs w).mp hw
            have hl := hLen (false :: w) hm
            simp only [List.length_cons] at hl
            omega)
      have h1 : kraftWeightedSum D (stripBit true cs) ≤ 2 ^ D :=
        kraft_prefix_free_sum_le D (stripBit true cs) (pairwisePrefixFree_stripBit true cs hPF)
          (fun w hw => by
            have hm := (stripBit_mem_iff true cs w).mp hw
            have hl := hLen (true :: w) hm
            simp only [List.length_cons] at hl
            omega)
      rw [Nat.pow_succ]
      omega

private theorem length_le_kraftWeightedSum (D : Nat) (cs : List (List Bool)) :
    cs.length ≤ kraftWeightedSum D cs := by
  induction cs with
  | nil => simp [kraftWeightedSum]
  | cons w tl ih =>
    have hPos : 1 ≤ 2 ^ (D - w.length) := Nat.one_le_pow _ _ (by decide)
    simp only [kraftWeightedSum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

/-- 35. Kraft Prefix-Free Cardinality Bound: any pairwise prefix-free code of length `≤ D`
        contains at most `2^D` codewords. -/
theorem kraft_prefix_free_max_card (D : Nat) (cs : List (List Bool))
    (hPF : PairwisePrefixFree cs) (hLen : ∀ w ∈ cs, w.length ≤ D) :
    cs.length ≤ 2 ^ D :=
  Nat.le_trans (length_le_kraftWeightedSum D cs) (kraft_prefix_free_sum_le D cs hPF hLen)

/-- 36. Kraft Minimum-Length Pigeonhole Witness: any pairwise prefix-free code with strictly more
        than `2^k` codewords must assign length `> k` to at least one codeword. -/
theorem kraft_prefix_free_min_excess_len (k : Nat) (cs : List (List Bool))
    (hPF : PairwisePrefixFree cs) (hCard : 2 ^ k < cs.length) :
    ∃ w ∈ cs, k < w.length := by
  by_cases hAll : ∀ w ∈ cs, w.length ≤ k
  · have hLe := kraft_prefix_free_max_card k cs hPF hAll
    omega
  · by_cases hEx : ∃ w ∈ cs, k < w.length
    · exact hEx
    · exfalso
      apply hAll
      intro w hw
      by_cases hgt : k < w.length
      · exact absurd ⟨w, hw, hgt⟩ hEx
      · omega

/-- Big-endian `k`-bit binary representation of `n`. -/
def natToBitsBE : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n => natToBitsBE k (n / 2) ++ [n % 2 == 1]

private theorem natToBitsBE_length : ∀ (k n : Nat), (natToBitsBE k n).length = k
  | 0, _ => rfl
  | k + 1, n => by
    simp only [natToBitsBE, List.length_append, List.length_cons, List.length_nil]
    rw [natToBitsBE_length k (n / 2)]

private theorem natToBitsBE_inj :
    ∀ (k x y : Nat), x < 2 ^ k → y < 2 ^ k → natToBitsBE k x = natToBitsBE k y → x = y
  | 0, x, y, hx, hy, _ => by
    simp only [Nat.pow_zero] at hx hy
    omega
  | k + 1, x, y, hx, hy, hEq => by
    simp only [natToBitsBE] at hEq
    have hSplit : natToBitsBE k (x / 2) = natToBitsBE k (y / 2) ∧ [x % 2 == 1] = [y % 2 == 1] := by
      have hLenEq : (natToBitsBE k (x / 2)).length = (natToBitsBE k (y / 2)).length := by
        rw [natToBitsBE_length, natToBitsBE_length]
      exact List.append_inj hEq hLenEq
    have hxDiv : x / 2 < 2 ^ k := by
      rw [Nat.pow_succ] at hx
      omega
    have hyDiv : y / 2 < 2 ^ k := by
      rw [Nat.pow_succ] at hy
      omega
    have hDiv : x / 2 = y / 2 := natToBitsBE_inj k (x / 2) (y / 2) hxDiv hyDiv hSplit.1
    have hBit : (x % 2 == 1) = (y % 2 == 1) := by
      simpa using hSplit.2
    have hMod : x % 2 = y % 2 := by
      have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
      have hy2 : y % 2 = 0 ∨ y % 2 = 1 := by omega
      rcases hx2 with hx0 | hx1 <;> rcases hy2 with hy0 | hy1 <;> simp_all
    omega

private theorem natToBitsBE_split (a b n : Nat) :
    natToBitsBE (a + b) n = natToBitsBE a (n / 2 ^ b) ++ natToBitsBE b n := by
  induction b generalizing n with
  | zero =>
    simp [natToBitsBE]
  | succ b ih =>
    have hDiv : (n / 2) / 2 ^ b = n / 2 ^ (b + 1) := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]
    calc
      natToBitsBE (a + (b + 1)) n
          = natToBitsBE ((a + b) + 1) n := by rw [Nat.add_assoc]
      _ = natToBitsBE (a + b) (n / 2) ++ [n % 2 == 1] := rfl
      _ = (natToBitsBE a ((n / 2) / 2 ^ b) ++ natToBitsBE b (n / 2)) ++ [n % 2 == 1] := by rw [ih (n / 2)]
      _ = natToBitsBE a (n / 2 ^ (b + 1)) ++ (natToBitsBE b (n / 2) ++ [n % 2 == 1]) := by
          rw [hDiv, List.append_assoc]
      _ = natToBitsBE a (n / 2 ^ (b + 1)) ++ natToBitsBE (b + 1) n := rfl

/-- Constructive dyadic Kraft code allocator for non-decreasing codeword lengths `ls`. -/
def kraftAlloc (D pos : Nat) : List Nat → List (List Bool)
  | [] => []
  | l :: ls => natToBitsBE l (pos / 2 ^ (D - l)) :: kraftAlloc D (pos + 2 ^ (D - l)) ls

/-- Sum of Kraft weights `∑ 2^(D - l)` for a length list `ls`. -/
def kraftLengthsSum (D : Nat) (ls : List Nat) : Nat :=
  (ls.map (fun l => 2 ^ (D - l))).sum

private theorem kraftAlloc_map_length (D pos : Nat) (ls : List Nat) :
    (kraftAlloc D pos ls).map List.length = ls := by
  induction ls generalizing pos with
  | nil => rfl
  | cons l tl ih =>
    simp only [kraftAlloc, List.map_cons, natToBitsBE_length, ih]

private theorem kraftAlloc_length (D pos : Nat) (ls : List Nat) :
    (kraftAlloc D pos ls).length = ls.length := by
  have h := congrArg List.length (kraftAlloc_map_length D pos ls)
  simpa using h

/-- Sorted non-decreasing predicate on `List Nat`. -/
def isSortedLe : List Nat → Prop
  | [] => True
  | [_] => True
  | a :: b :: tl => a ≤ b ∧ isSortedLe (b :: tl)

private theorem isSortedLe_head_le_mem :
    ∀ (a : Nat) (tl : List Nat), isSortedLe (a :: tl) → ∀ x ∈ tl, a ≤ x
  | _, [], _, _, hx => by simp at hx
  | a, b :: tl, hS, x, hx => by
    simp only [isSortedLe] at hS
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · exact hS.1
    · exact Nat.le_trans hS.1 (isSortedLe_head_le_mem b tl hS.2 x hx')

private theorem isSortedLe_tail :
    ∀ (a : Nat) (tl : List Nat), isSortedLe (a :: tl) → isSortedLe tl
  | _, [], _ => trivial
  | _, [_], _ => trivial
  | _, _ :: _ :: _, hS => hS.2

private theorem kraftAlloc_getElem_sorted (D : Nat) :
    ∀ (ls : List Nat), isSortedLe ls → ∀ (pos : Nat) (i : Nat) (hi : i < ls.length),
      ∃ off : Nat,
        (kraftAlloc D pos ls)[i]'(by rw [kraftAlloc_length]; exact hi) =
          natToBitsBE ls[i] ((pos + off) / 2 ^ (D - ls[i])) ∧
        off + 2 ^ (D - ls[i]) ≤ kraftLengthsSum D ls
  | [], _, _, i, hi => by simp at hi
  | l :: tl, _hS, pos, 0, _ => by
    refine ⟨0, by simp [kraftAlloc], by simp [kraftLengthsSum]⟩
  | l :: tl, hS, pos, i + 1, hi => by
    have hi' : i < tl.length := by simp at hi; omega
    have hTlS : isSortedLe tl := isSortedLe_tail l tl hS
    obtain ⟨off, hGet, hBound⟩ := kraftAlloc_getElem_sorted D tl hTlS (pos + 2 ^ (D - l)) i hi'
    refine ⟨2 ^ (D - l) + off, ?_, ?_⟩
    · simpa [kraftAlloc, Nat.add_assoc] using hGet
    · simp only [kraftLengthsSum, List.map_cons, List.sum_cons, List.getElem_cons_succ] at hBound ⊢
      omega

private theorem isPrefix_append_eq_left {u v suf1 suf2 : List Bool}
    (hLen : u.length = v.length) (hEq : u ++ suf1 = v ++ suf2) : u = v :=
  (List.append_inj hEq hLen).1

private theorem kraftAlloc_lt_step (D : Nat) :
    ∀ (ls : List Nat), isSortedLe ls → (∀ l ∈ ls, l ≤ D) →
      ∀ (pos : Nat), pos + kraftLengthsSum D ls ≤ 2 ^ D →
      ∀ (i j : Nat) (hi : i < ls.length) (hj : j < ls.length), i < j →
      ¬ isPrefix
          ((kraftAlloc D pos ls)[i]'(by rw [kraftAlloc_length]; exact hi))
          ((kraftAlloc D pos ls)[j]'(by rw [kraftAlloc_length]; exact hj))
  | [], _, _, _, _, i, _, hi, _, _ => by simp at hi
  | l :: tl, hS, hLen, pos, hCap, 0, j + 1, hi, hj, _ => by
    intro hPfx
    have hj' : j < tl.length := by simp at hj; omega
    have hTlS : isSortedLe tl := isSortedLe_tail l tl hS
    obtain ⟨off, hGetJ, hBoundJ⟩ :=
      kraftAlloc_getElem_sorted D tl hTlS (pos + 2 ^ (D - l)) j hj'
    have hLleD : l ≤ D := hLen l List.mem_cons_self
    have hJleD : tl[j] ≤ D := hLen tl[j] (List.mem_cons_of_mem l (List.getElem_mem hj'))
    have hLleJ : l ≤ tl[j] := isSortedLe_head_le_mem l tl hS tl[j] (List.getElem_mem hj')
    have hSubSum : (D - tl[j]) + (tl[j] - l) = D - l := by omega
    have hSplitLen : tl[j] = l + (tl[j] - l) := by omega
    have hW0 : (kraftAlloc D pos (l :: tl))[0]'(by rw [kraftAlloc_length]; exact hi) =
        natToBitsBE l (pos / 2 ^ (D - l)) := by
      simp [kraftAlloc]
    have hWJ : (kraftAlloc D pos (l :: tl))[j + 1]'(by rw [kraftAlloc_length]; exact hj) =
        natToBitsBE tl[j] ((pos + 2 ^ (D - l) + off) / 2 ^ (D - tl[j])) := by
      simpa [kraftAlloc, Nat.add_assoc] using hGetJ
    rw [hW0, hWJ] at hPfx
    have hDivEq :
        ((pos + 2 ^ (D - l) + off) / 2 ^ (D - tl[j])) / 2 ^ (tl[j] - l) =
          (pos + 2 ^ (D - l) + off) / 2 ^ (D - l) := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, hSubSum]
    have hWJsplit :
        natToBitsBE tl[j] ((pos + 2 ^ (D - l) + off) / 2 ^ (D - tl[j])) =
          natToBitsBE l ((pos + 2 ^ (D - l) + off) / 2 ^ (D - l)) ++
            natToBitsBE (tl[j] - l) ((pos + 2 ^ (D - l) + off) / 2 ^ (D - tl[j])) := by
      rw [← hDivEq]
      have h := natToBitsBE_split l (tl[j] - l) ((pos + 2 ^ (D - l) + off) / 2 ^ (D - tl[j]))
      rwa [← hSplitLen] at h
    rw [hWJsplit] at hPfx
    obtain ⟨suf, hSuf⟩ := hPfx
    have hBitsEq :
        natToBitsBE l (pos / 2 ^ (D - l)) =
          natToBitsBE l ((pos + 2 ^ (D - l) + off) / 2 ^ (D - l)) :=
      isPrefix_append_eq_left (by rw [natToBitsBE_length, natToBitsBE_length]) hSuf
    have hPowD : 2 ^ D = 2 ^ l * 2 ^ (D - l) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' hLleD]
    have hPowPos : 0 < 2 ^ (D - l) := Nat.pow_pos (by decide)
    have hCap0 : pos + 2 ^ (D - l) ≤ 2 ^ D := by
      simp only [kraftLengthsSum, List.map_cons, List.sum_cons] at hCap
      omega
    have hCapJ : pos + 2 ^ (D - l) + off < 2 ^ D := by
      have hPowPosJ : 0 < 2 ^ (D - tl[j]) := Nat.pow_pos (by decide)
      dsimp [kraftLengthsSum] at hBoundJ hCap
      simp only [List.map_cons, List.sum_cons] at hCap
      omega
    have hQ0Lt : pos / 2 ^ (D - l) < 2 ^ l := by
      rw [Nat.div_lt_iff_lt_mul hPowPos, ← hPowD]
      omega
    have hQJLt : (pos + 2 ^ (D - l) + off) / 2 ^ (D - l) < 2 ^ l := by
      rw [Nat.div_lt_iff_lt_mul hPowPos, ← hPowD]
      exact hCapJ
    have hQEq := natToBitsBE_inj l _ _ hQ0Lt hQJLt hBitsEq
    have hQLt : pos / 2 ^ (D - l) < (pos + 2 ^ (D - l) + off) / 2 ^ (D - l) := by
      have h1 : pos / 2 ^ (D - l) + 1 = (pos + 2 ^ (D - l)) / 2 ^ (D - l) :=
        (Nat.add_div_right pos hPowPos).symm
      have h2 : (pos + 2 ^ (D - l)) / 2 ^ (D - l) ≤ (pos + 2 ^ (D - l) + off) / 2 ^ (D - l) :=
        Nat.div_le_div_right (by omega)
      omega
    omega
  | l :: tl, hS, hLen, pos, hCap, i + 1, j + 1, hi, hj, hij => by
    have hi' : i < tl.length := by simp at hi; omega
    have hj' : j < tl.length := by simp at hj; omega
    have hTlS : isSortedLe tl := isSortedLe_tail l tl hS
    have hTlLen : ∀ x ∈ tl, x ≤ D := fun x hx => hLen x (List.mem_cons_of_mem l hx)
    have hTlCap : (pos + 2 ^ (D - l)) + kraftLengthsSum D tl ≤ 2 ^ D := by
      change pos + (2 ^ (D - l) + kraftLengthsSum D tl) ≤ 2 ^ D at hCap
      omega
    exact kraftAlloc_lt_step D tl hTlS hTlLen (pos + 2 ^ (D - l)) hTlCap i j hi' hj' (by omega)

private theorem isSortedLe_getElem_le (ls : List Nat) (hS : isSortedLe ls) :
    ∀ i j (hi : i < ls.length) (hj : j < ls.length), i ≤ j → ls[i] ≤ ls[j] := by
  induction ls with
  | nil => intro i _ hi; simp at hi
  | cons a tl ih =>
    intro i j hi hj hij
    cases i with
    | zero =>
      cases j with
      | zero => exact Nat.le_refl _
      | succ j' =>
        have hj'' : j' < tl.length := by simp at hj; omega
        exact isSortedLe_head_le_mem a tl hS tl[j'] (List.getElem_mem hj'')
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        exact ih (isSortedLe_tail a tl hS) i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)

private theorem kraftAlloc_getElem_length (D : Nat) :
    ∀ (ls : List Nat) (pos i : Nat) (hi : i < ls.length),
      ((kraftAlloc D pos ls)[i]'(by rw [kraftAlloc_length]; exact hi)).length = ls[i]
  | [], _, i, hi => by simp at hi
  | l :: _, pos, 0, _ => by simp [kraftAlloc, natToBitsBE_length]
  | l :: tl, pos, i + 1, hi => by
    have hi' : i < tl.length := by simp at hi; omega
    simpa [kraftAlloc] using kraftAlloc_getElem_length D tl (pos + 2 ^ (D - l)) i hi'

private theorem kraftAlloc_prefix_free_sorted (D : Nat) (ls : List Nat)
    (hS : isSortedLe ls) (hLen : ∀ l ∈ ls, l ≤ D) (hCap : kraftLengthsSum D ls ≤ 2 ^ D) :
    PairwisePrefixFree (kraftAlloc D 0 ls) := by
  intro i j hi hj hNe hPfx
  rw [kraftAlloc_length] at hi hj
  by_cases hij : i < j
  · exact kraftAlloc_lt_step D ls hS hLen 0 (by simpa using hCap) i j hi hj hij hPfx
  · have hji : j < i := by omega
    have hPfxLen :
        ((kraftAlloc D 0 ls)[i]'(by rw [kraftAlloc_length]; exact hi)).length ≤
          ((kraftAlloc D 0 ls)[j]'(by rw [kraftAlloc_length]; exact hj)).length :=
      isPrefix_length_le hPfx
    have hLenI :
        ((kraftAlloc D 0 ls)[i]'(by rw [kraftAlloc_length]; exact hi)).length = ls[i] :=
      kraftAlloc_getElem_length D ls 0 i hi
    have hLenJ :
        ((kraftAlloc D 0 ls)[j]'(by rw [kraftAlloc_length]; exact hj)).length = ls[j] :=
      kraftAlloc_getElem_length D ls 0 j hj
    have hSortedLe : ls[j] ≤ ls[i] := isSortedLe_getElem_le ls hS j i hj hi (Nat.le_of_lt hji)
    have hEqLen :
        ((kraftAlloc D 0 ls)[j]'(by rw [kraftAlloc_length]; exact hj)).length =
          ((kraftAlloc D 0 ls)[i]'(by rw [kraftAlloc_length]; exact hi)).length := by
      omega
    obtain ⟨suf, hSuf⟩ := hPfx
    have hSufNil : suf = [] := by
      have hL := congrArg List.length hSuf
      simp only [List.length_append] at hL
      exact List.eq_nil_of_length_eq_zero (by omega)
    rw [hSufNil, List.append_nil] at hSuf
    have hRev :
        isPrefix
          ((kraftAlloc D 0 ls)[j]'(by rw [kraftAlloc_length]; exact hj))
          ((kraftAlloc D 0 ls)[i]'(by rw [kraftAlloc_length]; exact hi)) :=
      ⟨[], by simpa using hSuf.symm⟩
    exact kraftAlloc_lt_step D ls hS hLen 0 (by simpa using hCap) j i hj hi hji hRev

/-- 37. Constructive Kraft Converse: any non-decreasing length sequence `ls` satisfying the
        Kraft inequality `∑ 2^(D - l) ≤ 2^D` realizes a concrete `PairwisePrefixFree` code
        `cs = kraftAlloc D 0 ls` with exact codeword lengths `ls`. -/
theorem kraft_construct_prefix_code (D : Nat) (ls : List Nat)
    (hS : isSortedLe ls) (hLen : ∀ l ∈ ls, l ≤ D) (hCap : kraftLengthsSum D ls ≤ 2 ^ D) :
    (kraftAlloc D 0 ls).map List.length = ls ∧ PairwisePrefixFree (kraftAlloc D 0 ls) :=
  ⟨kraftAlloc_map_length D 0 ls, kraftAlloc_prefix_free_sorted D ls hS hLen hCap⟩

/-- Self-delimiting unary-length prefix encoding `0^|bs| ++ [1] ++ bs`. -/
def selfDelimEncode (bs : List Bool) : List Bool :=
  List.replicate bs.length false ++ [true] ++ bs

/-- 38. Exact length of a self-delimiting binary description `2 * |bs| + 1`. -/
theorem selfDelim_length (bs : List Bool) :
    (selfDelimEncode bs).length = 2 * bs.length + 1 := by
  simp [selfDelimEncode, List.length_replicate]
  omega

private theorem replicate_false_prefix_eq :
    ∀ (m n : Nat) (xs ys : List Bool),
      isPrefix (List.replicate m false ++ true :: xs) (List.replicate n false ++ true :: ys) →
      m = n
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, xs, ys, ⟨suf, h⟩ => by
    simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append,
      List.cons.injEq] at h
    exact absurd h.1 (by decide)
  | _ + 1, 0, xs, ys, ⟨suf, h⟩ => by
    simp only [List.replicate_succ, List.cons_append, List.replicate_zero, List.nil_append,
      List.cons.injEq] at h
    exact absurd h.1 (by decide)
  | m + 1, n + 1, xs, ys, ⟨suf, h⟩ => by
    simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
    exact congrArg Nat.succ (replicate_false_prefix_eq m n xs ys ⟨suf, h.2⟩)

/-- 39. Self-delimiting unary-length code is prefix-free (`isPrefix` implies equality). -/
theorem selfDelim_prefix_free (x y : List Bool)
    (hPfx : isPrefix (selfDelimEncode x) (selfDelimEncode y)) : x = y := by
  have hPfx' :
      isPrefix (List.replicate x.length false ++ true :: x)
        (List.replicate y.length false ++ true :: y) := by
    simpa [selfDelimEncode, List.append_assoc] using hPfx
  have hLen : x.length = y.length := replicate_false_prefix_eq x.length y.length x y hPfx'
  obtain ⟨suf, hSuf⟩ := hPfx'
  simp only [hLen, List.append_assoc] at hSuf
  have hTail : true :: x ++ suf = true :: y := List.append_cancel_left hSuf
  simp only [List.cons_append, List.cons.injEq, true_and] at hTail
  have hSufLen : suf.length = 0 := by
    have hL := congrArg List.length hTail
    simp only [List.length_append] at hL
    omega
  have hSufNil : suf = [] := List.eq_nil_of_length_eq_zero hSufLen
  rw [hSufNil, List.append_nil] at hTail
  exact hTail

private theorem isPrefix_append_total {u1 u2 v1 v2 : List Bool}
    (h : isPrefix (u1 ++ v1) (u2 ++ v2)) : isPrefix u1 u2 ∨ isPrefix u2 u1 := by
  obtain ⟨suf, hSuf⟩ := h
  induction u1 generalizing u2 with
  | nil => exact Or.inl (isPrefix_nil u2)
  | cons a tl1 ih =>
    cases u2 with
    | nil => exact Or.inr (isPrefix_nil (a :: tl1))
    | cons b tl2 =>
      simp only [List.cons_append, List.cons.injEq] at hSuf
      rcases hSuf with ⟨rfl, hRest⟩
      rcases ih hRest with hL | hR
      · exact Or.inl ((isPrefix_cons_iff a a tl1 tl2).mpr ⟨rfl, hL⟩)
      · exact Or.inr ((isPrefix_cons_iff a a tl2 tl1).mpr ⟨rfl, hR⟩)

/-- 40. Prefix-Free Pair Concatenation Soundness: concatenating two prefix-free encoders
        `encA` and `encB` yields a prefix-free encoder with zero delimiter overhead. -/
theorem prefixFree_pair_concat_prefix_free {α β : Type}
    (encA : α → List Bool) (encB : β → List Bool)
    (hPFA : ∀ x y, isPrefix (encA x) (encA y) → x = y)
    (hPFB : ∀ x y, isPrefix (encB x) (encB y) → x = y)
    (a1 a2 : α) (b1 b2 : β)
    (hPfx : isPrefix (encA a1 ++ encB b1) (encA a2 ++ encB b2)) :
    a1 = a2 ∧ b1 = b2 := by
  have ha : a1 = a2 := by
    rcases isPrefix_append_total hPfx with h12 | h21
    · exact hPFA a1 a2 h12
    · exact (hPFA a2 a1 h21).symm
  subst ha
  refine ⟨rfl, ?_⟩
  obtain ⟨suf, hSuf⟩ := hPfx
  rw [List.append_assoc] at hSuf
  have hB : encB b1 ++ suf = encB b2 := List.append_cancel_left hSuf
  exact hPFB b1 b2 ⟨suf, hB⟩

/-- 41. Exact Prefix-Free MDL Additivity: concatenated prefix-free descriptions satisfy exact
        length additivity `L(encA a ++ encB b) = L(encA a) + L(encB b)` (and over finite lists). -/
theorem prefixFree_pair_mdl_additive {α β : Type}
    (encA : α → List Bool) (encB : β → List Bool) (a : α) (b : β) :
    (encA a ++ encB b).length = (encA a).length + (encB b).length :=
  List.length_append

/-- 42. Exact List Prefix-Free MDL Additivity: concatenating any finite list of prefix-free
        codewords has total bit-length equal to the sum of individual codeword lengths. -/
theorem prefixFree_list_mdl_additive {α : Type} (enc : α → List Bool) (xs : List α) :
    (xs.flatMap enc).length = (xs.map (fun x => (enc x).length)).sum := by
  induction xs with
  | nil => simp
  | cons x tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons, ih]

/-- 43. Universal Prefix-Free MDL Subadditivity: for any prefix-free combiner header `tag`
        composing sub-programs `pA` (for `a`) and `pB` (for `b`), minimal pair MDL satisfies
        `K_pair ≤ |pA| + |pB| + |tag|`. -/
theorem prefixFree_universal_pair_subadditivity
    (kPair : Nat) (pA pB tag : List Bool)
    (hMin : kPair ≤ (tag ++ pA ++ pB).length) :
    kPair ≤ pA.length + pB.length + tag.length := by
  simp only [List.length_append] at hMin
  omega

/-- 44. Prefix-Free Conditional Chain & Subadditivity Law: if joint prefix-free complexity
        satisfies `kXY ≤ kX + kYgivenX + cChain` and conditional complexity improves on marginal
        (`kYgivenX ≤ kY`), then `kXY ≤ kX + kY + cChain` and strictly saves when `cChain < kY - kYgivenX`. -/
theorem prefixFree_mdl_conditional_subadditivity
    (kX kY kYgivenX kXY cChain : Nat)
    (hChain : kXY ≤ kX + kYgivenX + cChain)
    (hCond : kYgivenX ≤ kY) :
    kXY ≤ kX + kY + cChain ∧
      (cChain < kY - kYgivenX → kXY < kX + kY) := by
  omega

/-- 45. Finite Prefix-Free Subadditive Triangle Inequality: compressing `(A, B)` jointly via
        shared structure saving `gain` (`kBgivenA + gain = kB`) beats independent encoding
        whenever header overhead `hdr < gain`, while never exceeding `kA + kB + hdr`. -/
theorem prefixFree_subadditive_mdl_triangle
    (kA kB kBgivenA kAB hdr gain : Nat)
    (hUpper : kAB ≤ kA + kBgivenA + hdr)
    (hGain : kBgivenA + gain = kB) :
    kAB ≤ kA + kB + hdr ∧ (hdr < gain → kAB < kA + kB) := by
  omega

end Info.Coding

