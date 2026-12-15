import DeciNSSE.Satisfiability.VarianceShape
import DeciNSSE.Constraints.RankedExtension

/-! # Syntax and ranked structure of the four-spine extension

The two-spine variance extension adds two chains of fresh variables along a word `w`
together with two filler variables (`⊥` and `⊤`): one spine from the base of `X` ending
in a polarized top, and one from the base of `Y` ending in a polarized constructor bound.
Its signed translation is the four-spine extension, whose fresh variables partition cleanly
into sources (fresh lower spine positions and bottom fillers) and their sign-dual sinks.

An inductive variable layout `BaseVar` equipped with `baseVarEquiv` gives structural
disjointness of old variables, spine positions, and fillers without index arithmetic.

## Main declarations

- `Spine.BaseVar`, `Spine.baseVarEquiv`: structured base-variable layout of the extension.
- `Spine.twoSpineExtension`, `Spine.fourSpineExtension`: the variance extension and its
  signed translation.
- `Spine.mem_extension`: classify new literals by their lower half and its dual.
- `Spine.extension_ranked`: the four-spine extension is a ranked source/sink extension.
-/

namespace DeciNSSE.Spine

open SignDuality Safety

variable {n k : ℕ}

section Layout

/-- Base variables of the two-spine extension along a word of length `m`:
the `k` original variables, the `2 * m` fresh spine positions, and the `2` fillers. -/
inductive BaseVar (k m : ℕ) where
  | old (v : Var k)
  | pos (s : Bool) (j : Fin m)
  | fill (q : Bool)
  deriving DecidableEq

/-- Embed a structured base variable into `Var (k + (2 * m + 2))`. -/
def BaseVar.toVar {m : ℕ} : BaseVar k m → Var (k + (2 * m + 2))
  | .old v => Fin.castAdd (2 * m + 2) v
  | .pos false j => ⟨k + j.val, by omega⟩
  | .pos true j => ⟨k + m + j.val, by omega⟩
  | .fill q => ⟨k + 2 * m + q.toNat, by have := Bool.toNat_le q; omega⟩

/-- Decode a variable in `Var (k + (2 * m + 2))` into its structured role. -/
def BaseVar.ofVar {m : ℕ} (b : Var (k + (2 * m + 2))) : BaseVar k m :=
  if h1 : b.val < k then .old ⟨b.val, h1⟩
  else if h2 : b.val < k + m then .pos false ⟨b.val - k, by omega⟩
  else if h3 : b.val < k + 2 * m then .pos true ⟨b.val - k - m, by omega⟩
  else .fill (decide (b.val ≠ k + 2 * m))

/-- Equivalence between structured base variables and `Var (k + (2 * m + 2))`. -/
def baseVarEquiv (k m : ℕ) : BaseVar k m ≃ Var (k + (2 * m + 2)) where
  toFun := BaseVar.toVar
  invFun := BaseVar.ofVar
  left_inv x := by
    cases x with
    | old v =>
      dsimp only [BaseVar.ofVar, BaseVar.toVar, Fin.val_castAdd]
      rw [dite_eq_left v.isLt]
    | pos s j =>
      cases s <;> (
        dsimp only [BaseVar.ofVar, BaseVar.toVar]
        split_ifs <;> first | omega | (congr 1; ext; dsimp; omega))
    | fill q =>
      cases q <;> (
        dsimp only [BaseVar.ofVar, BaseVar.toVar, Bool.toNat_false, Bool.toNat_true]
        split_ifs <;> first | omega | simp)
  right_inv b := by
    unfold BaseVar.ofVar
    split_ifs with h1 h2 h3
    · rfl
    · ext; simp [BaseVar.toVar]; omega
    · ext; simp [BaseVar.toVar]; omega
    · have := b.isLt
      by_cases h4 : b.val = k + 2 * m
      · ext; simp [BaseVar.toVar, h4]
      · ext; simp [BaseVar.toVar, h4]; omega

@[simp] theorem ofVar_toVar {m : ℕ} (x : BaseVar k m) :
    BaseVar.ofVar (x.toVar) = x :=
  (baseVarEquiv k m).left_inv x

@[simp] theorem toVar_old {m : ℕ} (v : Var k) :
    (BaseVar.old v : BaseVar k m).toVar = Fin.castAdd (2 * m + 2) v := rfl

@[simp] theorem ofVar_castAdd {m : ℕ} (v : Var k) :
    BaseVar.ofVar (Fin.castAdd (2 * m + 2) v) = .old v := by
  rw [← toVar_old, ofVar_toVar]

/-- Embed a signed variable, keeping the index of its base and its sign. -/
def lift {M : ℕ} (z : Var (2 * k)) : Var (2 * (k + M)) :=
  sv (Fin.castAdd M (base z)) (sign z)

variable {M : ℕ}

@[simp] theorem base_lift (z : Var (2 * k)) : base (lift (M := M) z) = Fin.castAdd M (base z) := by
  simp [lift]

@[simp] theorem sign_lift (z : Var (2 * k)) : sign (lift (M := M) z) = sign z := by
  simp [lift]

@[simp] theorem flipV_lift (z : Var (2 * k)) : flipV (lift (M := M) z) = lift (flipV z) := by
  simp [lift, flipV]

theorem lift_injective : Function.Injective (lift (k := k) (M := M)) := fun _ _ h =>
  signed_ext (Fin.castAdd_injective k M (by simpa using congrArg base h))
    (by simpa using congrArg sign h)

/-- The roots of the two lower spines: `X` (`false`) and `σY` (`true`). -/
def lowerRoot (X Y : Var (2 * k)) : Bool → Var (2 * k)
  | false => X
  | true => flipV Y

@[simp] theorem lowerRoot_false (X Y : Var (2 * k)) : lowerRoot X Y false = X := rfl
@[simp] theorem lowerRoot_true (X Y : Var (2 * k)) : lowerRoot X Y true = flipV Y := rfl

variable (c : Fin n → Bool) (X Y : Var (2 * k)) (w : List (Fin n))

/-- The base variable of position `j` of spine `s`: the base of the root at `j = 0`,
and the fresh variable `pos s (j - 1)` for `0 < j ≤ |w|`. -/
def spineBase (s : Bool) (j : ℕ) : Var (k + (2 * w.length + 2)) :=
  if h : 0 < j ∧ j ≤ w.length then
    (BaseVar.pos s ⟨j - 1, by omega⟩).toVar
  else (BaseVar.old (base (lowerRoot X Y s))).toVar

/-- The sign of position `j` of spine `s`: the sign of the root shifted by the
polarity of `w[:j]`. -/
def spineSign (s : Bool) (j : ℕ) : Bool :=
  Bool.xor (sign (lowerRoot X Y s)) (polarity c (w.take j))

/-- The filler base variables: `fillerBase false` is `⊥` and `fillerBase true` is `⊤`. -/
def fillerBase (q : Bool) : Var (k + (2 * w.length + 2)) :=
  (BaseVar.fill q).toVar

/-- Position `j` of the lower spine `s` (`P_j` for `s = false`, `W_j` for `s = true`).
Position `0` is the lifted root; its sign dual is position `j` of the paired upper spine. -/
def lowerVar (s : Bool) (j : ℕ) : Var (2 * (k + (2 * w.length + 2))) :=
  sv (spineBase X Y w s j) (spineSign c X Y w s j)

/-- The bottom filler of sign `q`; its sign dual is the top filler of sign `!q`. -/
def botFiller (q : Bool) : Var (2 * (k + (2 * w.length + 2))) :=
  sv (fillerBase w q) q

/-- Children of the link at position `j` of the lower spine `s` reading `i`: the
next position at `i`, and the bottom filler of the coherent sign elsewhere. -/
def linkChildren (s : Bool) (j : ℕ) (i i' : Fin n) : Var (2 * (k + (2 * w.length + 2))) :=
  if i' = i then lowerVar c X Y w s (j + 1)
  else botFiller w (Bool.xor (sign (lowerVar c X Y w s j)) (c i'))

/-- Children of the terminal lower bound of `W_m`: bottom fillers of the coherent signs. -/
def endChildren (i' : Fin n) : Var (2 * (k + (2 * w.length + 2))) :=
  botFiller w (Bool.xor (sign (lowerVar c X Y w true w.length)) (c i'))

/-- The variance literal whose signed forms are `f(a^{p ⊕ c}) ≤ u^p` and its sign dual. -/
private def lowerLit {K : ℕ} (p : Bool) (a : Fin n → Var K) (u : Var K) : Lit n K :=
  if p then .leF u a else .fLe a u

/-- The variance literal whose signed forms are `u^p = ⊤` and its sign dual. -/
private def topLit {K : ℕ} (p : Bool) (u : Var K) : Lit n K :=
  if p then .eqBot u else .eqTop u

/-- Base-variable children of the variance link at position `j` of spine `s` reading `i`. -/
private def linkBaseChildren (s : Bool) (j : ℕ) (i i' : Fin n) : Var (k + (2 * w.length + 2)) :=
  if i' = i then spineBase X Y w s (j + 1)
  else fillerBase w (Bool.xor (spineSign c X Y w s j) (c i'))

/-- The variance links of spine `s`, one for each letter of `w`. -/
private def links (s : Bool) : ConstraintSystem n (k + (2 * w.length + 2)) :=
  w.mapIdx fun j i =>
    lowerLit (spineSign c X Y w s j) (linkBaseChildren c X Y w s j i) (spineBase X Y w s j)

/-- The variance literals of the two spines and two fillers. -/
private def spines : ConstraintSystem n (k + (2 * w.length + 2)) :=
  links c X Y w false ++ links c X Y w true ++
    [topLit (spineSign c X Y w false w.length) (spineBase X Y w false w.length),
      lowerLit (spineSign c X Y w true w.length)
        (fun i' => fillerBase w (Bool.xor (spineSign c X Y w true w.length) (c i')))
        (spineBase X Y w true w.length),
      .eqBot (fillerBase w false), .eqTop (fillerBase w true)]

/-- A literal of the lower half of the four spines: a link of a lower spine, `P_m = ⊤`,
`f(B, …, B) ≤ W_m`, or a bottom filler. -/
def LowerHalf (l : Lit n (2 * (k + (2 * w.length + 2)))) : Prop :=
  (∃ s j, ∃ hj : j < w.length, l = .fLe (linkChildren c X Y w s j w[j]) (lowerVar c X Y w s j)) ∨
    l = .eqTop (lowerVar c X Y w false w.length) ∨
    l = .fLe (endChildren c X Y w) (lowerVar c X Y w true w.length) ∨
    ∃ q, l = .eqBot (botFiller w q)

end Layout

/-- The two-spine variance extension of `ϕ` along `w` for the signed roots `X` and `Y`. -/
def twoSpineExtension (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (X Y : Var (2 * k))
    (w : List (Fin n)) : ConstraintSystem n (k + (2 * w.length + 2)) :=
  ϕ.map (Lit.rename (Fin.castAdd _)) ++ spines c X Y w

/-- The four-spine extension of `ϕ` along `w`: the signed translation of the two-spine
variance extension. -/
def fourSpineExtension (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (X Y : Var (2 * k))
    (w : List (Fin n)) : ConstraintSystem n (2 * (k + (2 * w.length + 2))) :=
  signed c (twoSpineExtension c ϕ X Y w)

section Positions

variable {c : Fin n → Bool} {X Y : Var (2 * k)} {w : List (Fin n)}

@[simp] theorem linkChildren_self (s : Bool) (j : ℕ) (i : Fin n) :
    linkChildren c X Y w s j i i = lowerVar c X Y w s (j + 1) := by
  simp [linkChildren]

theorem linkChildren_of_ne {s : Bool} {j : ℕ} {i i' : Fin n} (h : i' ≠ i) :
    linkChildren c X Y w s j i i' = botFiller w (Bool.xor (sign (lowerVar c X Y w s j)) (c i')) := by
  simp [linkChildren, h]

@[simp] theorem lowerVar_zero (s : Bool) : lowerVar c X Y w s 0 = lift (lowerRoot X Y s) := by
  simp [lowerVar, spineBase, spineSign, lift]

@[simp] theorem sign_lowerVar (s : Bool) (j : ℕ) :
    sign (lowerVar c X Y w s j) = spineSign c X Y w s j := by
  simp [lowerVar]

theorem spineSign_succ (s : Bool) {j : ℕ} (hj : j < w.length) :
    spineSign c X Y w s (j + 1) = Bool.xor (spineSign c X Y w s j) (c w[j]) := by
  simp only [spineSign]
  rw [List.take_succ_eq_append_getElem hj, polarity_append_singleton, Bool.xor_assoc]

@[simp] theorem sign_botFiller (q : Bool) : sign (botFiller (k := k) w q) = q := by
  simp [botFiller]

@[simp] theorem ofVar_base_lift (u : Var (2 * k)) :
    BaseVar.ofVar (base (lift (M := 2 * w.length + 2) u)) = .old (base u) := by
  rw [base_lift, ← toVar_old, ofVar_toVar]

theorem ofVar_base_lowerVar {s : Bool} {j : ℕ} (h : 0 < j ∧ j ≤ w.length) :
    BaseVar.ofVar (base (lowerVar c X Y w s j)) = .pos s ⟨j - 1, by omega⟩ := by
  simp [lowerVar, spineBase, h]

@[simp] theorem ofVar_base_botFiller (q : Bool) :
    BaseVar.ofVar (base (botFiller (k := k) w q)) = .fill q := by
  simp [botFiller, fillerBase]

private theorem base_lowerVar_lt {s : Bool} {j : ℕ} (hj : j ≤ w.length) :
    (base (lowerVar c X Y w s j)).val < k + 2 * w.length := by
  by_cases h0 : 0 < j
  · cases s <;> simp [lowerVar, spineBase, h0, hj, BaseVar.toVar] <;> omega
  · obtain rfl : j = 0 := by omega
    rw [lowerVar_zero, base_lift]; have := (base (lowerRoot X Y s)).isLt; simp; omega

private theorem base_botFiller_ge (q : Bool) :
    k + 2 * w.length ≤ (base (botFiller (k := k) w q)).val := by
  simp [botFiller, fillerBase, BaseVar.toVar]

end Positions

section Literals

variable {c : Fin n → Bool} {ϕ : ConstraintSystem n k} {X Y : Var (2 * k)} {w : List (Fin n)}

private theorem mem_signedLit_lowerLit {K : ℕ} (p : Bool) (a : Fin n → Var K) (u : Var K)
    (l : Lit n (2 * K)) : l ∈ signedLit c (lowerLit p a u) ↔
      l = .fLe (fun i => sv (a i) (Bool.xor p (c i))) (sv u p) ∨
      dualFlip l = .fLe (fun i => sv (a i) (Bool.xor p (c i))) (sv u p) := by
  rw [dualFlip_eq_iff]
  cases p <;> simp [lowerLit, signedLit, dualFlip, Function.comp_def, or_comm]

private theorem mem_signedLit_topLit {K : ℕ} (p : Bool) (u : Var K) (l : Lit n (2 * K)) :
    l ∈ signedLit c (topLit p u) ↔ l = .eqTop (sv u p) ∨ dualFlip l = .eqTop (sv u p) := by
  rw [dualFlip_eq_iff]
  cases p <;> simp [topLit, signedLit, dualFlip, or_comm]

private theorem sv_linkBaseChildren (s : Bool) {j : ℕ} (hj : j < w.length) :
    (fun i' => sv (linkBaseChildren c X Y w s j w[j] i') (Bool.xor (spineSign c X Y w s j) (c i'))) =
      linkChildren c X Y w s j w[j] := by
  funext i'
  by_cases h : i' = w[j]
  · subst h
    simp only [linkBaseChildren, linkChildren, ite_true, lowerVar, spineSign_succ s hj]
  · simp [linkBaseChildren, linkChildren, h, botFiller]

/-- The literals of the four-spine extension: the lifted signed translation, the lower
half of the spines, and its sign dual. -/
theorem mem_extension {l : Lit n (2 * (k + (2 * w.length + 2)))} :
    l ∈ fourSpineExtension c ϕ X Y w ↔ l ∈ (signed c ϕ).map (Lit.rename lift) ∨
      LowerHalf c X Y w l ∨ LowerHalf c X Y w (dualFlip l) := by
  have hlink (s : Bool) (m : Lit n (2 * (k + (2 * w.length + 2)))) :
      (∃ v ∈ links c X Y w s, m ∈ signedLit c v) ↔
        (∃ j, ∃ hj : j < w.length,
          m = .fLe (linkChildren c X Y w s j w[j]) (lowerVar c X Y w s j)) ∨
        ∃ j, ∃ hj : j < w.length,
          dualFlip m = .fLe (linkChildren c X Y w s j w[j]) (lowerVar c X Y w s j) := by
    simp only [links, List.mem_mapIdx, ← exists_or]
    constructor
    · rintro ⟨v, ⟨j, hj, rfl⟩, hm⟩
      rw [mem_signedLit_lowerLit, sv_linkBaseChildren s hj] at hm
      exact ⟨j, hj, hm⟩
    · rintro ⟨j, hj, hm⟩
      refine ⟨_, ⟨j, hj, rfl⟩, ?_⟩
      rwa [mem_signedLit_lowerLit, sv_linkBaseChildren s hj]
  have hend : (fun i' => sv (fillerBase w (Bool.xor (spineSign c X Y w true w.length) (c i')))
      (Bool.xor (spineSign c X Y w true w.length) (c i'))) = endChildren c X Y w := by
    funext i'; simp [endChildren, botFiller]
  have hmap : (ϕ.map (Lit.rename (Fin.castAdd (2 * w.length + 2)))).flatMap (signedLit c) =
      (signed c ϕ).map (Lit.rename lift) := by
    simp only [signed, List.flatMap_map, List.map_flatMap, signedLit_rename]; rfl
  have hfill (q : Bool) :
      (l = .eqTop (sv (fillerBase w q) (!q)) ↔ dualFlip l = .eqBot (botFiller w q)) ∧
        (dualFlip l = .eqTop (sv (fillerBase w q) (!q)) ↔ l = .eqBot (botFiller w q)) := by
    constructor <;> rw [dualFlip_eq_iff] <;> simp [dualFlip, botFiller]
  have hbot := mem_signedLit_topLit (c := c) true (fillerBase w false) l
  have htop := mem_signedLit_topLit (c := c) false (fillerBase w true) l
  have hf := hfill false
  have ht := hfill true
  simp only [Bool.not_false, Bool.not_true] at hf ht
  simp only [topLit, ite_true, Bool.false_eq_true, ite_false, hf.1, hf.2, ht.1, ht.2]
    at hbot htop
  simp only [fourSpineExtension, twoSpineExtension, spines, signed, List.flatMap_append,
    List.mem_append, List.mem_flatMap (l := links _ _ _ _ _), hlink, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, mem_signedLit_lowerLit, mem_signedLit_topLit, hend,
    LowerHalf, Bool.exists_bool, hbot, htop, hmap]
  refine or_congr_right (Iff.of_eq ?_)
  simp only [lowerVar]
  ac_rfl

private theorem half_mem {l : Lit n (2 * (k + (2 * w.length + 2)))} (hl : LowerHalf c X Y w l) :
    l ∈ fourSpineExtension c ϕ X Y w :=
  mem_extension.mpr (Or.inr (Or.inl hl))

theorem link_mem (s : Bool) {j : ℕ} (hj : j < w.length) :
    Lit.fLe (linkChildren c X Y w s j w[j]) (lowerVar c X Y w s j) ∈
      fourSpineExtension c ϕ X Y w :=
  half_mem (Or.inl ⟨s, j, hj, rfl⟩)

theorem top_mem : Lit.eqTop (lowerVar c X Y w false w.length) ∈ fourSpineExtension c ϕ X Y w :=
  half_mem (Or.inr (Or.inl rfl))

theorem end_mem :
    Lit.fLe (endChildren c X Y w) (lowerVar c X Y w true w.length) ∈
      fourSpineExtension c ϕ X Y w :=
  half_mem (Or.inr (Or.inr (Or.inl rfl)))

end Literals

section Ranked

variable (c : Fin n → Bool) (X Y : Var (2 * k)) (w : List (Fin n))

/-- The fresh coordinate's lower sign is determined by its position.
Old coordinates belong to neither class. -/
private def sourceSign : BaseVar k w.length → Option Bool
  | .old _ => none
  | .pos s j => some (spineSign c X Y w s (j.val + 1))
  | .fill q => some q

def Source (z : Var (2 * (k + (2 * w.length + 2)))) : Prop :=
  sourceSign c X Y w (BaseVar.ofVar (base z)) = some (sign z)

def Sink (z : Var (2 * (k + (2 * w.length + 2)))) : Prop := Source c X Y w (flipV z)

variable {c X Y w}

private theorem not_source_lift (u : Var (2 * k)) : ¬ Source c X Y w (lift u) := by
  simp [Source, sourceSign]

private theorem source_not_sink {z} (h : Source c X Y w z) : ¬ Sink c X Y w z := by
  simp [Source, Sink] at h ⊢
  simp [h]

private theorem source_lowerVar {s : Bool} {j : ℕ} (h : 0 < j ∧ j ≤ w.length) :
    Source c X Y w (lowerVar c X Y w s j) := by
  simp [Source, ofVar_base_lowerVar h, sourceSign, Nat.sub_add_cancel h.1]

private theorem source_botFiller (q : Bool) : Source c X Y w (botFiller w q) := by
  simp [Source, sourceSign]

private theorem not_source_flipV_lowerVar {s : Bool} {j : ℕ} (hj : j ≤ w.length) :
    ¬ Source c X Y w (flipV (lowerVar c X Y w s j)) := by
  cases j with
  | zero => rw [lowerVar_zero, flipV_lift]; exact not_source_lift _
  | succ j => exact source_not_sink (source_lowerVar ⟨by omega, hj⟩)

private theorem lowerHalf_fresh {a : Fin n → Var (2 * (k + (2 * w.length + 2)))}
    {u : Var (2 * (k + (2 * w.length + 2)))} (h : LowerHalf c X Y w (.fLe a u)) :
    (∀ i, Source c X Y w (a i) ∧ (base u).val < (base (a i)).val) ∧
      ¬ Source c X Y w (flipV u) := by
  rcases h with ⟨s, j, hj, he⟩ | he | he | ⟨q, he⟩
  · simp only [Lit.fLe.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨fun i => ?_, not_source_flipV_lowerVar hj.le⟩
    by_cases hi : i = w[j]
    · rw [hi, linkChildren_self]
      refine ⟨source_lowerVar (j := j + 1) ⟨by omega, by omega⟩, ?_⟩
      by_cases h0 : 0 < j
      · cases s <;> simp [lowerVar, spineBase, h0, hj.le, show j + 1 ≤ w.length by omega,
          BaseVar.toVar] <;> omega
      · obtain rfl : j = 0 := by omega
        rw [lowerVar_zero, base_lift]
        have := (base (lowerRoot X Y s)).isLt
        cases s <;> simp [lowerVar, spineBase, show 1 ≤ w.length by omega, BaseVar.toVar]
        exact Nat.lt_add_right _ (base Y).isLt
    · rw [linkChildren_of_ne hi]
      refine ⟨source_botFiller _, ?_⟩
      have := base_lowerVar_lt (c := c) (X := X) (Y := Y) (s := s) hj.le
      have := base_botFiller_ge (k := k) (w := w) (Bool.xor (sign (lowerVar c X Y w s j)) (c i))
      omega
  · simp at he
  · simp only [Lit.fLe.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    refine ⟨fun i => ⟨source_botFiller _, ?_⟩, not_source_flipV_lowerVar le_rfl⟩
    have h1 := base_lowerVar_lt (c := c) (X := X) (Y := Y) (s := true) (le_refl w.length)
    have h2 := base_botFiller_ge (k := k) (w := w)
      (Bool.xor (sign (lowerVar c X Y w true w.length)) (c i))
    simp only [endChildren]
    omega
  · simp at he

theorem variable_cases (z : Var (2 * (k + (2 * w.length + 2)))) :
    (∃ u, z = lift u) ∨ Source c X Y w z ∨ Sink c X Y w z := by
  obtain ⟨b, p, rfl⟩ := sv_cases z
  obtain ⟨bv, rfl⟩ := (baseVarEquiv k w.length).surjective b
  have hpair (z' : Var (2 * (k + (2 * w.length + 2)))) (hz : Source c X Y w z')
      (hb : base z' = bv.toVar) : Source c X Y w (sv bv.toVar p) ∨ Sink c X Y w (sv bv.toVar p) := by
    by_cases hp : p = sign z'
    · left; rwa [show sv bv.toVar p = z' from signed_ext (by simp [hb]) (by simp [hp])]
    · right
      rwa [Sink, show flipV (sv bv.toVar p) = z' from
        signed_ext (by simp [hb]) (by cases p <;> simp_all)]
  cases bv with
  | old u => exact Or.inl ⟨sv u p, signed_ext (by simp [baseVarEquiv]) (by simp)⟩
  | pos s j =>
    right
    exact hpair (lowerVar c X Y w s (j.val + 1)) (source_lowerVar ⟨by omega, j.isLt⟩)
      (by simp [lowerVar, spineBase, show j.val + 1 ≤ w.length from j.isLt])
  | fill q =>
    right
    exact hpair (botFiller w q) (source_botFiller q) (by simp [botFiller, fillerBase])

variable (c X Y w) in
/-- The four-spine extension is a ranked source and sink extension of the signed
translation, ranked by base index. -/
theorem extension_ranked (ϕ : ConstraintSystem n k) :
    Ranked.Extension lift (signed c ϕ) (fourSpineExtension c ϕ X Y w)
      (Source c X Y w) (Sink c X Y w) (fun z => (base z).val) where
  injective := lift_injective
  not_source_old := not_source_lift
  not_sink_old u := by simpa [Sink] using not_source_lift (flipV u)
  source_not_sink := source_not_sink
  variable_cases := variable_cases
  lower := by
    intro a u h
    rcases mem_extension.mp h with h | h | h
    · exact Or.inl (fLe_mem_rename h)
    · exact Or.inr (lowerHalf_fresh h)
    · rcases h with ⟨s, j, hj, he⟩ | he | he | ⟨q, he⟩ <;> simp [dualFlip] at he
  upper := by
    intro v b h
    rcases mem_extension.mp h with h | h | h
    · exact Or.inl (leF_mem_rename h)
    · rcases h with ⟨s, j, hj, he⟩ | he | he | ⟨q, he⟩ <;> simp at he
    · obtain ⟨hk, hn⟩ := lowerHalf_fresh h
      refine Or.inr ⟨fun i => ?_, by simpa using hn⟩
      obtain ⟨hs, hr⟩ := hk i
      exact ⟨by simpa [Sink] using hs, by simpa using hr⟩

end Ranked

end DeciNSSE.Spine
