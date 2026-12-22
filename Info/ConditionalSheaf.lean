/-!
  Info.ConditionalSheaf
  =====================
  Pure-`Init` formalization of INFO's lossless conditional sheaf fiber peel/unpeel
  roundtrip (byte-level escaping, causal shortlist + global MTF codec matching
  `info_cond_build_shortlist` / `info_cond_update_state` in `src/info_cond_ring0.c` and
  `encode_ids_cond` / `unpeel_cond` in `src/info_sheaf.c`), and alpha-renaming
  skeleton / ID / conditional-code invariance.
-/

namespace Info.ConditionalSheaf

/-! ## Byte-Level Skeleton Escaping Roundtrip -/

def tagIdent : UInt8 := 0x01
def tagEsc   : UInt8 := 0x02

/-- Encode a single literal byte into the skeleton stream (matching `peel_pass1` escaping). -/
def escLitByte (c : UInt8) : List UInt8 :=
  if c == tagIdent || c == tagEsc then [tagEsc, c] else [c]

/-- Encode a raw byte sequence as literal skeleton bytes. -/
def escLitBytes (bs : List UInt8) : List UInt8 :=
  bs.flatMap escLitByte

/-- Decode literal skeleton bytes produced by `escLitBytes` (matching `unpeel_cond` branches). -/
def unescLitBytes : List UInt8 → Option (List UInt8)
  | [] => some []
  | b :: rest =>
    if b == tagEsc then
      match rest with
      | c :: tail => (unescLitBytes tail).map (c :: ·)
      | [] => none
    else if b == tagIdent then
      none
    else
      (unescLitBytes rest).map (b :: ·)

/-- Exact roundtrip of literal byte escaping (including embedded `0x01` and `0x02` bytes). -/
theorem escLitBytes_roundtrip (bs : List UInt8) :
    unescLitBytes (escLitBytes bs) = some bs := by
  induction bs with
  | nil => rfl
  | cons c rest ih =>
    have hstep : escLitBytes (c :: rest) = escLitByte c ++ escLitBytes rest :=
      List.flatMap_cons
    rw [hstep]
    unfold escLitByte
    by_cases h1 : c == tagIdent
    · have hc : c = tagIdent := eq_of_beq h1
      subst hc
      simp only [beq_self_eq_true, Bool.true_or, ↓reduceIte, List.cons_append, List.nil_append]
      unfold unescLitBytes
      simp only [beq_self_eq_true, ↓reduceIte, ih, Option.map_some]
    · by_cases h2 : c == tagEsc
      · have hc : c = tagEsc := eq_of_beq h2
        subst hc
        simp only [h1, beq_self_eq_true, Bool.or_true, ↓reduceIte,
          List.cons_append, List.nil_append]
        unfold unescLitBytes
        simp only [beq_self_eq_true, ↓reduceIte, ih, Option.map_some]
      · simp only [h1, h2, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          List.cons_append, List.nil_append]
        unfold unescLitBytes
        simp only [h2, h1, Bool.false_eq_true, ↓reduceIte, ih, Option.map_some]

/-! ## Conditional Sheaf Fiber Peel, MTF + Shortlist Codec & Alpha-Renaming -/

/-- A tokenized source stream separating interned identifiers from structural skeleton tokens. -/
inductive Tok (α : Type) where
  | ident : α → Tok α
  | lit   : UInt8 → Tok α
  deriving DecidableEq, Repr

/-- Skeleton symbols contain structural literals and anonymous identifier slots. -/
inductive SkelSym where
  | slot : SkelSym
  | lit  : UInt8 → SkelSym
  deriving DecidableEq, Repr

/-- Apply a symbol renaming `f` to a token stream while leaving structural literals fixed. -/
def renameStream {α β : Type} (f : α → β) (ts : List (Tok α)) : List (Tok β) :=
  ts.map fun
    | .ident x => .ident (f x)
    | .lit b   => .lit b

/-- First-seen lookup helper returning the canonical integer ID of `x` in `syms`. -/
def lookupOrAdd {α : Type} [DecidableEq α] (syms : List α) (x : α) : Nat × List α :=
  match syms.idxOf? x with
  | some id => (id, syms)
  | none    => (syms.length, syms ++ [x])

private def peelGo {α : Type} [DecidableEq α] :
    List (Tok α) → List α → List SkelSym × List Nat × List α
  | [], syms => ([], [], syms)
  | .lit b :: rest, syms =>
    let (skel, ids, syms') := peelGo rest syms
    (.lit b :: skel, ids, syms')
  | .ident x :: rest, syms =>
    let (id, syms1) := lookupOrAdd syms x
    let (skel, ids, syms2) := peelGo rest syms1
    (.slot :: skel, id :: ids, syms2)

/-- Three-fiber peel decomposition `(skeleton, slotIds, symTable)` matching `peel_pass1`. -/
def peel {α : Type} [DecidableEq α] (ts : List (Tok α)) :
    List SkelSym × List Nat × List α :=
  peelGo ts []

/-- Reconstruct a token stream from `(skeleton, slotIds, symTable)`. -/
def unpeel {α : Type} : List SkelSym → List Nat → List α → Option (List (Tok α))
  | [], [], _ => some []
  | .lit b :: skel, ids, syms =>
    (unpeel skel ids syms).map (.lit b :: ·)
  | .slot :: skel, id :: ids, syms =>
    match syms[id]? with
    | some x => (unpeel skel ids syms).map (.ident x :: ·)
    | none   => none
  | _, _, _ => none

private theorem lookupOrAdd_get {α : Type} [DecidableEq α] (syms : List α) (x : α) :
    (lookupOrAdd syms x).2[(lookupOrAdd syms x).1]? = some x ∧
    (lookupOrAdd syms x).1 < (lookupOrAdd syms x).2.length ∧
    syms.length ≤ (lookupOrAdd syms x).2.length ∧
    ∀ i, i < syms.length → (lookupOrAdd syms x).2[i]? = syms[i]? := by
  unfold lookupOrAdd
  cases h : syms.idxOf? x with
  | some id =>
    have hiff := List.idxOf?_eq_some_iff.mp h
    refine ⟨?_, hiff.1, Nat.le_refl _, fun _ _ => rfl⟩
    rw [List.getElem?_eq_getElem hiff.1, hiff.2.1]
  | none =>
    refine ⟨?_, by simp, by simp, ?_⟩
    · rw [List.getElem?_append_right (Nat.le_refl _)]
      simp
    · intro i hi
      exact List.getElem?_append_left hi

private theorem peelGo_syms_len_le {α : Type} [DecidableEq α]
    (ts : List (Tok α)) (syms : List α) :
    syms.length ≤ (peelGo ts syms).2.2.length := by
  induction ts generalizing syms with
  | nil => exact Nat.le_refl _
  | cons t rest ih =>
    cases t with
    | lit _ => exact ih syms
    | ident x =>
      exact Nat.le_trans (lookupOrAdd_get syms x).2.2.1 (ih (lookupOrAdd syms x).2)

private theorem peelGo_syms_prefix {α : Type} [DecidableEq α]
    (ts : List (Tok α)) (syms : List α) :
    ∀ i, i < syms.length → (peelGo ts syms).2.2[i]? = syms[i]? := by
  induction ts generalizing syms with
  | nil =>
    intro _ _
    rfl
  | cons t rest ih =>
    cases t with
    | lit _ =>
      simp only [peelGo]
      exact ih syms
    | ident x =>
      simp only [peelGo]
      have h1 := lookupOrAdd_get syms x
      intro i hi
      rw [ih (lookupOrAdd syms x).2 i (Nat.lt_of_lt_of_le hi h1.2.2.1)]
      exact h1.2.2.2 i hi

private theorem peelGo_roundtrip {α : Type} [DecidableEq α]
    (ts : List (Tok α)) (syms symsFinal : List α)
    (hext : ∀ i, i < (peelGo ts syms).2.2.length → symsFinal[i]? = (peelGo ts syms).2.2[i]?) :
    unpeel (peelGo ts syms).1 (peelGo ts syms).2.1 symsFinal = some ts := by
  induction ts generalizing syms with
  | nil => rfl
  | cons t rest ih =>
    cases t with
    | lit b =>
      simp only [peelGo, unpeel]
      rw [ih syms hext]
      rfl
    | ident x =>
      simp only [peelGo, unpeel]
      have h1 := lookupOrAdd_get syms x
      have hid_lt2 : (lookupOrAdd syms x).1 < (peelGo rest (lookupOrAdd syms x).2).2.2.length :=
        Nat.lt_of_lt_of_le h1.2.1 (peelGo_syms_len_le rest (lookupOrAdd syms x).2)
      have hget : symsFinal[(lookupOrAdd syms x).1]? = some x := by
        rw [hext (lookupOrAdd syms x).1 hid_lt2]
        dsimp only [peelGo]
        rw [peelGo_syms_prefix rest (lookupOrAdd syms x).2 (lookupOrAdd syms x).1 h1.2.1, h1.1]
      rw [hget, ih (lookupOrAdd syms x).2 hext]
      rfl

/-- Lossless roundtrip of the 3-fiber peel/unpeel decomposition. -/
theorem peel_unpeel_roundtrip {α : Type} [DecidableEq α] (ts : List (Tok α)) :
    let (skel, ids, syms) := peel ts
    unpeel skel ids syms = some ts :=
  peelGo_roundtrip ts [] (peelGo ts []).2.2 (fun _ _ => rfl)

private theorem idxOf?_map_injective {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (xs : List α) (x : α) :
    (xs.map f).idxOf? (f x) = xs.idxOf? x := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.map_cons, List.idxOf?_cons]
    by_cases hxy : y = x
    · subst hxy
      simp
    · have hfxy : f y ≠ f x := fun heq => hxy (hf heq)
      simp only [beq_false_of_ne hxy, beq_false_of_ne hfxy, ih]

private theorem lookupOrAdd_map_injective {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (syms : List α) (x : α) :
    lookupOrAdd (syms.map f) (f x) =
      ((lookupOrAdd syms x).1, (lookupOrAdd syms x).2.map f) := by
  unfold lookupOrAdd
  rw [idxOf?_map_injective hf syms x]
  cases syms.idxOf? x with
  | some _ => rfl
  | none => simp [List.map_append]

private theorem peelGo_alpha_rename {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (ts : List (Tok α)) (syms : List α) :
    peelGo (renameStream f ts) (syms.map f) =
      ((peelGo ts syms).1, (peelGo ts syms).2.1, (peelGo ts syms).2.2.map f) := by
  induction ts generalizing syms with
  | nil => rfl
  | cons t rest ih =>
    cases t with
    | lit b =>
      simp only [renameStream, List.map_cons, peelGo]
      exact congrArg (fun p => (.lit b :: p.1, p.2.1, p.2.2)) (ih syms)
    | ident x =>
      simp only [renameStream, List.map_cons, peelGo, lookupOrAdd_map_injective hf syms x]
      exact congrArg (fun p => (.slot :: p.1, (lookupOrAdd syms x).1 :: p.2.1, p.2.2))
        (ih (lookupOrAdd syms x).2)

/-- Alpha-renaming skeleton invariance: any injective renaming of symbols leaves the
    sheaf skeleton strictly identical. -/
theorem peel_skel_alpha_invariant {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (ts : List (Tok α)) :
    (peel (renameStream f ts)).1 = (peel ts).1 := by
  unfold peel
  have h := peelGo_alpha_rename hf ts []
  simpa using congrArg Prod.fst h

/-- Alpha-renaming ID-fiber invariance: any injective renaming leaves canonical first-seen
    slot IDs strictly identical. -/
theorem peel_ids_alpha_invariant {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (ts : List (Tok α)) :
    (peel (renameStream f ts)).2.1 = (peel ts).2.1 := by
  unfold peel
  have h := peelGo_alpha_rename hf ts []
  simpa using congrArg (fun p => p.2.1) h

/-- Alpha-renaming symbol-fiber covariance: the interned symbol table transforms pointwise
    by `f`. -/
theorem peel_syms_alpha_equiv {α β : Type} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (ts : List (Tok α)) :
    (peel (renameStream f ts)).2.2 = (peel ts).2.2.map f := by
  unfold peel
  have h := peelGo_alpha_rename hf ts []
  simpa using congrArg (fun p => p.2.2) h

/-- Move-to-front update on the global symbol list (matching `g_mtf` in `info_cond_update_state`). -/
def mtfUpdate (mtf : List Nat) (id : Nat) (isNew : Bool) : List Nat :=
  if isNew then
    id :: mtf
  else
    if id ∈ mtf then id :: mtf.erase id else mtf

theorem mem_mtfUpdate_old (mtf : List Nat) (id x : Nat) (hmem : id ∈ mtf) :
    x ∈ mtfUpdate mtf id false ↔ x ∈ mtf := by
  unfold mtfUpdate
  simp only [Bool.false_eq_true, ↓reduceIte, hmem, List.mem_cons]
  constructor
  · rintro (rfl | hx)
    · exact hmem
    · exact List.mem_of_mem_erase hx
  · intro hx
    by_cases hxi : x = id
    · exact Or.inl hxi
    · exact Or.inr ((List.mem_erase_of_ne hxi).mpr hx)

/-- Conditional ranking list matching `encode_ids_cond` / `unpeel_cond`:
    causal shortlist candidates followed by remaining symbols in global MTF order. -/
def condRankList (short mtf : List Nat) : List Nat :=
  short ++ mtf.filter (fun c => !short.contains c)

theorem mem_condRankList_of_mem_mtf (short mtf : List Nat) (id : Nat) (h : id ∈ mtf) :
    id ∈ condRankList short mtf := by
  unfold condRankList
  rw [List.mem_append]
  by_cases hs : short.contains id = true
  · exact Or.inl (List.contains_iff_mem.mp hs)
  · right
    rw [List.mem_filter]
    refine ⟨h, ?_⟩
    simp only [Bool.not_eq_true', List.contains_eq_mem]
    exact decide_eq_false (fun hmem => hs (List.contains_iff_mem.mpr hmem))

/-- Conditional coder state parametrized by any causal shortlist oracle matching
    `info_cond_build_shortlist` and `info_cond_update_state`. -/
structure CondState where
  mtf     : List Nat
  numSeen : Nat
  prev2   : Option Nat
  prev1   : Option Nat

/-- Abstract deterministic causal shortlist oracle (skeleton-context indexed). -/
structure CondModel where
  shortlist : List SkelSym → Nat → CondState → List Nat

/-- Encode a stream of canonical slot IDs using `model` and skeleton context positions. -/
def encodeIdsCondGo (model : CondModel) (skel : List SkelSym) :
    Nat → List Nat → CondState → Option (List Nat)
  | _, [], _ => some []
  | pos, id :: rest, st =>
    if id == st.numSeen then
      let st' : CondState :=
        { mtf := mtfUpdate st.mtf id true
          numSeen := st.numSeen + 1
          prev2 := st.prev1
          prev1 := some id }
      (encodeIdsCondGo model skel (pos + 1) rest st').map (0 :: ·)
    else
      let short := model.shortlist skel pos st
      let rank := condRankList short st.mtf
      match rank.idxOf? id with
      | none => none
      | some idx =>
        let st' : CondState :=
          { mtf := mtfUpdate st.mtf id false
            numSeen := st.numSeen
            prev2 := st.prev1
            prev1 := some id }
        (encodeIdsCondGo model skel (pos + 1) rest st').map ((idx + 1) :: ·)

/-- Decode a conditional-sheaf code stream back into canonical slot IDs. -/
def decodeIdsCondGo (model : CondModel) (skel : List SkelSym) :
    Nat → List Nat → CondState → Option (List Nat)
  | _, [], _ => some []
  | pos, code :: rest, st =>
    if code == 0 then
      let id := st.numSeen
      let st' : CondState :=
        { mtf := mtfUpdate st.mtf id true
          numSeen := st.numSeen + 1
          prev2 := st.prev1
          prev1 := some id }
      (decodeIdsCondGo model skel (pos + 1) rest st').map (id :: ·)
    else
      let short := model.shortlist skel pos st
      let rank := condRankList short st.mtf
      match rank[code - 1]? with
      | none => none
      | some id =>
        let st' : CondState :=
          { mtf := mtfUpdate st.mtf id false
            numSeen := st.numSeen
            prev2 := st.prev1
            prev1 := some id }
        (decodeIdsCondGo model skel (pos + 1) rest st').map (id :: ·)

/-- Initial empty coder state. -/
def initCondState : CondState :=
  { mtf := [], numSeen := 0, prev2 := none, prev1 := none }

/-- Encode slot IDs from initial state. -/
def encodeIdsCond (model : CondModel) (skel : List SkelSym) (ids : List Nat) :
    Option (List Nat) :=
  encodeIdsCondGo model skel 0 ids initCondState

/-- Decode slot IDs from initial state. -/
def decodeIdsCond (model : CondModel) (skel : List SkelSym) (codes : List Nat) :
    Option (List Nat) :=
  decodeIdsCondGo model skel 0 codes initCondState

/-- Invariant: every `id < numSeen` is already present in `mtf`. -/
def WellFormedCondState (st : CondState) : Prop :=
  ∀ id, id < st.numSeen → id ∈ st.mtf

/-- Exact roundtrip of `encodeIdsCondGo` / `decodeIdsCondGo` for any deterministic causal
    shortlist model. -/
theorem encodeIdsCondGo_decode_roundtrip (model : CondModel) (skel : List SkelSym)
    (pos : Nat) (ids codes : List Nat) (st : CondState)
    (henc : encodeIdsCondGo model skel pos ids st = some codes) :
    decodeIdsCondGo model skel pos codes st = some ids := by
  induction ids generalizing pos codes st with
  | nil =>
    simp only [encodeIdsCondGo, Option.some.injEq] at henc
    subst henc
    rfl
  | cons id rest ih =>
    unfold encodeIdsCondGo at henc
    by_cases hnew : id == st.numSeen
    · simp only [hnew, ↓reduceIte] at henc
      cases hrest : encodeIdsCondGo model skel (pos + 1) rest
          { mtf := mtfUpdate st.mtf id true, numSeen := st.numSeen + 1,
            prev2 := st.prev1, prev1 := some id } with
      | none => simp [hrest] at henc
      | some codes' =>
        simp only [hrest, Option.map_some, Option.some.injEq] at henc
        subst henc
        have hid : id = st.numSeen := eq_of_beq hnew
        subst hid
        unfold decodeIdsCondGo
        simp only [beq_self_eq_true, ↓reduceIte, ih (pos + 1) codes' _ hrest, Option.map_some]
    · simp only [hnew, Bool.false_eq_true, ↓reduceIte] at henc
      cases hidx : (condRankList (model.shortlist skel pos st) st.mtf).idxOf? id with
      | none => simp [hidx] at henc
      | some idx =>
        simp only [hidx] at henc
        cases hrest : encodeIdsCondGo model skel (pos + 1) rest
            { mtf := mtfUpdate st.mtf id false, numSeen := st.numSeen,
              prev2 := st.prev1, prev1 := some id } with
        | none => simp [hrest] at henc
        | some codes' =>
          simp only [hrest, Option.map_some, Option.some.injEq] at henc
          subst henc
          have hpair := List.idxOf?_eq_some_iff.mp hidx
          have hget : (condRankList (model.shortlist skel pos st) st.mtf)[idx]? = some id := by
            rw [List.getElem?_eq_getElem hpair.1, hpair.2.1]
          unfold decodeIdsCondGo
          have hne0 : (idx + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero idx)
          simp only [hne0, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel, hget,
            ih (pos + 1) codes' _ hrest, Option.map_some]

/-- Canonical first-seen ID sequences: each entry is either the fresh index `n` or an
    already-seen index `< n`. -/
inductive IsCanonicalIds : Nat → List Nat → Prop where
  | nil  (n : Nat) : IsCanonicalIds n []
  | fresh {n : Nat} {rest : List Nat} :
      IsCanonicalIds (n + 1) rest → IsCanonicalIds n (n :: rest)
  | seen  {n id : Nat} {rest : List Nat} :
      id < n → IsCanonicalIds n rest → IsCanonicalIds n (id :: rest)

private theorem encodeIdsCondGo_exists_aux (model : CondModel) (skel : List SkelSym)
    (n : Nat) (ids : List Nat) (hcan : IsCanonicalIds n ids) :
    ∀ (pos : Nat) (st : CondState),
      st.numSeen = n →
      WellFormedCondState st →
      ∃ codes, encodeIdsCondGo model skel pos ids st = some codes := by
  induction hcan with
  | nil _ =>
    intro _ _ _ _
    exact ⟨[], rfl⟩
  | @fresh n rest _ ih =>
    intro pos st hns hwf
    unfold encodeIdsCondGo
    simp only [hns, beq_self_eq_true, ↓reduceIte]
    have hwf' : WellFormedCondState
        { mtf := mtfUpdate st.mtf n true, numSeen := n + 1,
          prev2 := st.prev1, prev1 := some n } := by
      intro x hx
      dsimp only at hx
      unfold mtfUpdate
      simp only [↓reduceIte, List.mem_cons]
      by_cases heq : x = n
      · exact Or.inl heq
      · exact Or.inr (hwf x (by omega))
    rcases ih (pos + 1)
        { mtf := mtfUpdate st.mtf n true, numSeen := n + 1,
          prev2 := st.prev1, prev1 := some n } rfl hwf' with ⟨codes', hcodes'⟩
    exact ⟨0 :: codes', by simp [hcodes']⟩
  | @seen n id rest hlt _ ih =>
    intro pos st hns hwf
    unfold encodeIdsCondGo
    have hne : (id == st.numSeen) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hmem : id ∈ st.mtf := hwf id (by omega)
    have hrank_mem : id ∈ condRankList (model.shortlist skel pos st) st.mtf :=
      mem_condRankList_of_mem_mtf _ _ _ hmem
    cases hidx : (condRankList (model.shortlist skel pos st) st.mtf).idxOf? id with
    | none =>
      exact absurd hrank_mem (List.idxOf?_eq_none_iff.mp hidx)
    | some idx =>
      have hwf' : WellFormedCondState
          { mtf := mtfUpdate st.mtf id false, numSeen := st.numSeen,
            prev2 := st.prev1, prev1 := some id } := by
        intro x hx
        exact (mem_mtfUpdate_old st.mtf id x hmem).mpr (hwf x hx)
      rcases ih (pos + 1)
          { mtf := mtfUpdate st.mtf id false, numSeen := st.numSeen,
            prev2 := st.prev1, prev1 := some id } hns hwf' with ⟨codes', hcodes'⟩
      exact ⟨(idx + 1) :: codes', by simp [hcodes']⟩

/-- Totality of `encodeIdsCondGo` on every well-formed state and canonical ID stream. -/
theorem encodeIdsCondGo_exists (model : CondModel) (skel : List SkelSym)
    (pos : Nat) (ids : List Nat) (st : CondState)
    (hwf : WellFormedCondState st)
    (hcan : IsCanonicalIds st.numSeen ids) :
    ∃ codes, encodeIdsCondGo model skel pos ids st = some codes :=
  encodeIdsCondGo_exists_aux model skel st.numSeen ids hcan pos st rfl hwf

private theorem peelGo_ids_canonical {α : Type} [DecidableEq α]
    (ts : List (Tok α)) (syms : List α) :
    IsCanonicalIds syms.length (peelGo ts syms).2.1 := by
  induction ts generalizing syms with
  | nil => exact IsCanonicalIds.nil _
  | cons t rest ih =>
    cases t with
    | lit _ =>
      simp only [peelGo]
      exact ih syms
    | ident x =>
      simp only [peelGo]
      unfold lookupOrAdd
      cases h : syms.idxOf? x with
      | some id =>
        simp only
        exact IsCanonicalIds.seen (List.idxOf?_eq_some_iff.mp h).1 (ih syms)
      | none =>
        simp only
        have hih := ih (syms ++ [x])
        simp only [List.length_append, List.length_singleton] at hih
        exact IsCanonicalIds.fresh hih

/-- Full conditional sheaf fiber roundtrip: peeling `ts`, encoding its slot IDs with ANY
    deterministic causal shortlist + MTF model, decoding the IDs, and unpeeling with the
    symbol table always succeeds and recovers `ts` bit-for-bit. -/
theorem conditional_sheaf_full_roundtrip {α : Type} [DecidableEq α]
    (model : CondModel) (ts : List (Tok α)) :
    let (skel, ids, syms) := peel ts
    ∃ codes,
      encodeIdsCond model skel ids = some codes ∧
      decodeIdsCond model skel codes = some ids ∧
      unpeel skel ids syms = some ts := by
  unfold peel encodeIdsCond decodeIdsCond
  have hcan : IsCanonicalIds initCondState.numSeen (peelGo ts []).2.1 :=
    peelGo_ids_canonical ts []
  have hwf : WellFormedCondState initCondState := by
    intro _ h
    cases h
  rcases encodeIdsCondGo_exists model (peelGo ts []).1 0 (peelGo ts []).2.1 initCondState hwf hcan
    with ⟨codes, henc⟩
  exact ⟨codes, henc,
    encodeIdsCondGo_decode_roundtrip model (peelGo ts []).1 0 _ _ _ henc,
    peel_unpeel_roundtrip ts⟩

/-- Alpha-renaming invariance of the conditional-sheaf encoded ID fiber: renaming symbols
    injectively produces the exact same skeleton AND the exact same encoded ID stream. -/
theorem encodeIdsCond_alpha_invariant {α β : Type} [DecidableEq α] [DecidableEq β]
    (model : CondModel) {f : α → β} (hf : Function.Injective f) (ts : List (Tok α)) :
    encodeIdsCond model (peel (renameStream f ts)).1 (peel (renameStream f ts)).2.1 =
      encodeIdsCond model (peel ts).1 (peel ts).2.1 := by
  rw [peel_skel_alpha_invariant hf ts, peel_ids_alpha_invariant hf ts]

end Info.ConditionalSheaf
