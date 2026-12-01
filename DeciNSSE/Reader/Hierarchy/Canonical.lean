import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Push
import DeciNSSE.Reader.Hierarchy.Derived

/-! # The canonical block hierarchy and its depth

Cutting a word after every occurrence of a marker inverts block expansion. Iterating
`cutAt` at the last letter of each level produces the canonical block hierarchy
`blockHierarchy w i` (with no `Inhabited` assumption on the alphabet). Every non-unary
step strictly decreases word length, so a first unary level exists; its index is the
canonical depth `depth w`.

## Main declarations

- `Hierarchy.cutAt`, `Hierarchy.expand_cutAt`, `Hierarchy.avoid_cutAt`: cutting at a marker.
- `Hierarchy.BlockAlph`, `Hierarchy.LevelState`, `Hierarchy.card_levelState`: level types.
- `Hierarchy.derivedReader`, `Hierarchy.expandTo`, `Hierarchy.Admissible`,
  `Hierarchy.isHole_derivedReader_iff`: the tower of derived transition readers.
- `Hierarchy.blockHierarchy`, `Hierarchy.marker`, `Hierarchy.isHole_blockHierarchy_iff`:
  the canonical hierarchy of a word.
- `Hierarchy.depth`, `Hierarchy.isUnary_depth`, `Hierarchy.depth_le_level_add_length`:
  canonical depth.
-/

namespace DeciNSSE.Hierarchy

open scoped List

section Cut

variable {Γ : Type*} [DecidableEq Γ]

/-- Cut `u` after every occurrence of `ℓ`, dropping any suffix after the last `ℓ`. -/
def cutAt (ℓ : Γ) : List Γ → List (List Γ)
  | [] => []
  | a :: u => if a = ℓ then [] :: cutAt ℓ u else
      match cutAt ℓ u with
      | [] => []
      | X :: rest => (a :: X) :: rest

private theorem cutAt_of_not_mem {ℓ : Γ} : ∀ {t : List Γ}, ℓ ∉ t → cutAt ℓ t = []
  | [], _ => rfl
  | a :: t, h => by
      have ha : a ≠ ℓ := fun h' => h (h' ▸ List.mem_cons_self)
      have ht : ℓ ∉ t := fun h' => h (List.mem_cons_of_mem _ h')
      simp [cutAt, ha, cutAt_of_not_mem ht]

private theorem cutAt_block {ℓ : Γ} (w : List Γ) : ∀ {X : List Γ}, ℓ ∉ X →
    cutAt ℓ (X ++ ℓ :: w) = X :: cutAt ℓ w
  | [], _ => by simp [cutAt]
  | a :: X, h => by
      have ha : a ≠ ℓ := fun h' => h (h' ▸ List.mem_cons_self)
      have hX : ℓ ∉ X := fun h' => h (List.mem_cons_of_mem _ h')
      simp [cutAt, ha, cutAt_block w hX]

private theorem cutAt_expand_append {ℓ : Γ} {t : List Γ} (ht : ℓ ∉ t) :
    ∀ {v : List (List Γ)}, (∀ X ∈ v, ℓ ∉ X) → cutAt ℓ (expand ℓ v ++ t) = v
  | [], _ => by simpa using cutAt_of_not_mem ht
  | X :: v, h => by
      rw [expand_cons, List.append_assoc, List.cons_append,
        cutAt_block _ (h X List.mem_cons_self),
        cutAt_expand_append ht (fun Y hY => h Y (List.mem_cons_of_mem _ hY))]

theorem cutAt_expand {ℓ : Γ} {v : List (List Γ)} (h : ∀ X ∈ v, ℓ ∉ X) :
    cutAt ℓ (expand ℓ v) = v := by
  simpa using cutAt_expand_append (t := []) (by simp) h

private theorem exists_expand_append (ℓ : Γ) : ∀ u : List Γ,
    ∃ v t, u = expand ℓ v ++ t ∧ ℓ ∉ t ∧ ∀ X ∈ v, ℓ ∉ X
  | [] => ⟨[], [], rfl, by simp, by simp⟩
  | a :: u => by
      obtain ⟨v, t, rfl, ht, hv⟩ := exists_expand_append ℓ u
      by_cases ha : a = ℓ
      · subst ha
        refine ⟨[] :: v, t, by simp, ht, ?_⟩
        intro X hX
        rcases List.mem_cons.mp hX with rfl | hX
        · simp
        · exact hv X hX
      · rcases v with _ | ⟨X, v⟩
        · refine ⟨[], a :: t, by simp, ?_, by simp⟩
          simp only [List.mem_cons, not_or]
          exact ⟨Ne.symm ha, ht⟩
        · refine ⟨(a :: X) :: v, t, by simp, ht, ?_⟩
          intro Y hY
          rcases List.mem_cons.mp hY with rfl | hY
          · simp only [List.mem_cons, not_or]
            exact ⟨Ne.symm ha, hv X List.mem_cons_self⟩
          · exact hv Y (List.mem_cons_of_mem _ hY)

theorem avoid_cutAt (ℓ : Γ) (u : List Γ) : ∀ X ∈ cutAt ℓ u, ℓ ∉ X := by
  obtain ⟨v, t, rfl, ht, hv⟩ := exists_expand_append ℓ u
  rw [cutAt_expand_append ht hv]
  exact hv

/-- If `u` ends with `ℓ`, then `expand ℓ (cutAt ℓ u) = u`. -/
theorem expand_cutAt {ℓ : Γ} {u : List Γ} (hu : u.getLast? = some ℓ) :
    expand ℓ (cutAt ℓ u) = u := by
  obtain ⟨v, t, rfl, ht, hv⟩ := exists_expand_append ℓ u
  rw [cutAt_expand_append ht hv]
  rcases List.eq_nil_or_concat t with rfl | ⟨t', b, rfl⟩
  · simp
  · rw [List.concat_eq_append, ← List.append_assoc, List.getLast?_append_of_ne_nil _
      (by simp), List.getLast?_singleton, Option.some.injEq] at hu
    exact absurd (by simp [hu]) ht

theorem cutAt_ne_nil {ℓ : Γ} {u : List Γ} (hu : u.getLast? = some ℓ) : cutAt ℓ u ≠ [] := by
  intro h
  have := expand_cutAt hu
  rw [h, expand_nil] at this
  subst this
  simp at hu

end Cut

section Tower

universe u v

/-- Level-`i` block alphabet: `BlockAlph α 0 = α`, `BlockAlph α (i + 1) = List (BlockAlph α i)`. -/
@[reducible] def BlockAlph (α : Type u) : ℕ → Type u
  | 0 => α
  | i + 1 => List (BlockAlph α i)

/-- Level-`i` core states: `LevelState Q 0 = Q`, `LevelState Q (i + 1) = Option (LevelState Q i)`. -/
@[reducible] def LevelState (Q : Type v) : ℕ → Type v
  | 0 => Q
  | i + 1 => Option (LevelState Q i)

instance instDecEqBlockAlph {α : Type u} [DecidableEq α] : ∀ i, DecidableEq (BlockAlph α i)
  | 0 => (inferInstance : DecidableEq α)
  | i + 1 => @instDecidableEqList (BlockAlph α i) (instDecEqBlockAlph i)

instance instDecEqLevelState {Q : Type v} [DecidableEq Q] : ∀ i, DecidableEq (LevelState Q i)
  | 0 => (inferInstance : DecidableEq Q)
  | i + 1 =>
      letI : DecidableEq (LevelState Q i) := instDecEqLevelState i
      (inferInstance : DecidableEq (Option (LevelState Q i)))

instance instFintypeLevelState {Q : Type v} [Fintype Q] : ∀ i, Fintype (LevelState Q i)
  | 0 => (inferInstance : Fintype Q)
  | i + 1 =>
      letI : Fintype (LevelState Q i) := instFintypeLevelState i
      (inferInstance : Fintype (Option (LevelState Q i)))

/-- Level `i` has `|Q| + i` cores. -/
theorem card_levelState {Q : Type v} [Fintype Q] :
    ∀ i, Fintype.card (LevelState Q i) = Fintype.card Q + i
  | 0 => rfl
  | i + 1 => by
      have e : @Fintype.card (LevelState Q (i + 1)) (instFintypeLevelState (i + 1)) =
          @Fintype.card (LevelState Q i) (instFintypeLevelState i) + 1 :=
        @Fintype.card_option (LevelState Q i) (instFintypeLevelState i)
      rw [e, card_levelState i]
      omega

variable {α : Type u} {Q : Type v}

/-- The tower of derived transition readers along a marker sequence `ℓ`. -/
def derivedReader (D0 : TransitionReader α Q) (ℓ : (i : ℕ) → BlockAlph α i) :
    (i : ℕ) → TransitionReader (BlockAlph α i) (LevelState Q i)
  | 0 => D0
  | i + 1 => derived (derivedReader D0 ℓ i) (ℓ i)

/-- Expand a level-`j` word all the way down to level `0`. -/
def expandTo (ℓ : (i : ℕ) → BlockAlph α i) : (j : ℕ) → List (BlockAlph α j) → List α
  | 0, v => v
  | j + 1, v => expandTo ℓ j (expand (ℓ j) v)

@[simp] theorem expandTo_nil (ℓ : (i : ℕ) → BlockAlph α i) : ∀ j, expandTo ℓ j [] = []
  | 0 => rfl
  | j + 1 => expandTo_nil ℓ j

theorem expandTo_append (ℓ : (i : ℕ) → BlockAlph α i) : ∀ (j : ℕ) (u u' : List (BlockAlph α j)),
    expandTo ℓ j (u ++ u') = expandTo ℓ j u ++ expandTo ℓ j u'
  | 0, _, _ => rfl
  | j + 1, u, u' => by
      show expandTo ℓ j (expand (ℓ j) (u ++ u')) =
        expandTo ℓ j (expand (ℓ j) u) ++ expandTo ℓ j (expand (ℓ j) u')
      rw [expand_append, expandTo_append ℓ j]

theorem expandTo_ne_nil (ℓ : (i : ℕ) → BlockAlph α i) :
    ∀ (j : ℕ) (v : List (BlockAlph α j)), v ≠ [] → expandTo ℓ j v ≠ []
  | 0, _, h => h
  | j + 1, v, h => expandTo_ne_nil ℓ j _ (by simpa [expand_eq_nil] using h)

/-- A level-`j` word is admissible for `ℓ` when every block at every level avoids the
marker below. -/
def Admissible (ℓ : (i : ℕ) → BlockAlph α i) : (j : ℕ) → List (BlockAlph α j) → Prop
  | 0, _ => True
  | j + 1, v => (∀ X ∈ v, ℓ j ∉ X) ∧ Admissible ℓ j (expand (ℓ j) v)

/-- Prefix decoding through the entire admissible tower. -/
theorem expandTo_prefix_iff (ℓ : (i : ℕ) → BlockAlph α i) :
    ∀ (j : ℕ) (a b : List (BlockAlph α j)), Admissible ℓ j a → Admissible ℓ j b →
      (expandTo ℓ j a <+: expandTo ℓ j b ↔ a <+: b)
  | 0, _, _, _, _ => Iff.rfl
  | j + 1, a, b, ha, hb => by
      change expandTo ℓ j (expand (ℓ j) a) <+:
        expandTo ℓ j (expand (ℓ j) b) ↔ a <+: b
      rw [expandTo_prefix_iff ℓ j _ _ ha.2 hb.2, expand_prefix_iff ha.1 hb.1]

/-- Admissibility is inherited by a word using a subset of the letters. -/
theorem admissible_of_subset (ℓ : (i : ℕ) → BlockAlph α i) :
    ∀ (j : ℕ) (a b : List (BlockAlph α j)), a ⊆ b → Admissible ℓ j b → Admissible ℓ j a
  | 0, _, _, _, _ => trivial
  | j + 1, a, b, hab, hb => by
      refine ⟨fun X hX => hb.1 X (hab hX), admissible_of_subset ℓ j _ _ ?_ hb.2⟩
      intro x hx
      obtain ⟨X, hX, hx⟩ := List.mem_flatMap.mp hx
      exact List.mem_flatMap.mpr ⟨X, hab hX, hx⟩

/-- A nonempty admissible level-`j` word is a hole of `derivedReader D0 ℓ j` iff its
expansion is a hole of `D0`. -/
theorem isHole_derivedReader_iff (D0 : TransitionReader α Q) (ℓ : (i : ℕ) → BlockAlph α i) :
    ∀ (j : ℕ) (v : List (BlockAlph α j)), Admissible ℓ j v → v ≠ [] →
      ((derivedReader D0 ℓ j).IsHole v ↔ D0.IsHole (expandTo ℓ j v))
  | 0, _, _, _ => Iff.rfl
  | j + 1, v, ⟨hav, had⟩, hv => by
      rw [show derivedReader D0 ℓ (j + 1) = derived (derivedReader D0 ℓ j) (ℓ j) from rfl,
        isHole_derived_iff _ _ v hv hav,
        isHole_derivedReader_iff D0 ℓ j _ had (by simpa [expand_eq_nil] using hv)]
      rfl

end Tower

section Canonical

universe u v
variable {α : Type u} {Q : Type v} [DecidableEq α]

/-- The canonical block hierarchy of `w`: cut each nonempty level at its last letter. -/
def blockHierarchy (w : List α) : (i : ℕ) → List (BlockAlph α i)
  | 0 => w
  | i + 1 => match (blockHierarchy w i).getLast? with
    | none => []
    | some ℓ => cutAt ℓ (blockHierarchy w i)

/-- Every level of the hierarchy of a nonempty word is nonempty. -/
theorem blockHierarchy_ne_nil {w : List α} (hw : w ≠ []) : ∀ i, blockHierarchy w i ≠ []
  | 0 => hw
  | i + 1 => by
      have ih := blockHierarchy_ne_nil hw i
      obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.mp
        (by simpa using ih : (blockHierarchy w i).getLast? ≠ none)
      simp only [blockHierarchy, hℓ]
      exact cutAt_ne_nil hℓ

/-- The canonical marker `ℓ_i` of level `i`: the last letter of `blockHierarchy w i`. -/
def marker {w : List α} (hw : w ≠ []) (i : ℕ) : BlockAlph α i :=
  (blockHierarchy w i).getLast (blockHierarchy_ne_nil hw i)

theorem getLast?_blockHierarchy {w : List α} (hw : w ≠ []) (i : ℕ) :
    (blockHierarchy w i).getLast? = some (marker hw i) :=
  List.getLast?_eq_some_getLast (blockHierarchy_ne_nil hw i)

theorem blockHierarchy_succ {w : List α} (hw : w ≠ []) (i : ℕ) :
    blockHierarchy w (i + 1) = cutAt (marker hw i) (blockHierarchy w i) := by
  simp only [blockHierarchy, getLast?_blockHierarchy hw i]

theorem expand_blockHierarchy {w : List α} (hw : w ≠ []) (i : ℕ) :
    expand (marker hw i) (blockHierarchy w (i + 1)) = blockHierarchy w i := by
  rw [blockHierarchy_succ hw i, expand_cutAt (getLast?_blockHierarchy hw i)]

theorem avoid_blockHierarchy {w : List α} (hw : w ≠ []) (i : ℕ) :
    ∀ X ∈ blockHierarchy w (i + 1), marker hw i ∉ X := by
  rw [blockHierarchy_succ hw i]; exact avoid_cutAt _ _

theorem marker_mem {w : List α} (hw : w ≠ []) (i : ℕ) : marker hw i ∈ blockHierarchy w i :=
  List.mem_of_getLast? (getLast?_blockHierarchy hw i)

theorem mem_lower_dictionary {w : List α} (hw : w ≠ []) {j : ℕ} {X : BlockAlph α (j + 1)}
    (hX : X ∈ blockHierarchy w (j + 1)) {a : BlockAlph α j} (ha : a ∈ X) :
    a ∈ blockHierarchy w j := by
  rw [← expand_blockHierarchy hw j]
  exact mem_expand.mpr ⟨X, hX, List.mem_append_left _ ha⟩

theorem admissible_blockHierarchy {w : List α} (hw : w ≠ []) :
    ∀ i, Admissible (marker hw) i (blockHierarchy w i)
  | 0 => trivial
  | i + 1 => ⟨avoid_blockHierarchy hw i, by
      rw [expand_blockHierarchy hw i]; exact admissible_blockHierarchy hw i⟩

theorem expandTo_blockHierarchy {w : List α} (hw : w ≠ []) :
    ∀ i, expandTo (marker hw) i (blockHierarchy w i) = w
  | 0 => rfl
  | i + 1 => by
      rw [expandTo, expand_blockHierarchy hw i]; exact expandTo_blockHierarchy hw i

/-- Along the canonical hierarchy, `w` is a hole of `D0` iff level `i` is a hole of the
`i`-th derived reader. -/
theorem isHole_blockHierarchy_iff {w : List α} (hw : w ≠ []) (D0 : TransitionReader α Q) (i : ℕ) :
    (derivedReader D0 (marker hw) i).IsHole (blockHierarchy w i) ↔ D0.IsHole w := by
  rw [isHole_derivedReader_iff D0 (marker hw) i _ (admissible_blockHierarchy hw i)
      (blockHierarchy_ne_nil hw i), expandTo_blockHierarchy hw i]

/-- A non-unary level is strictly longer than the next level. -/
theorem length_blockHierarchy_succ_lt {w : List α} {k : ℕ} (h : ¬ IsUnary (blockHierarchy w k)) :
    (blockHierarchy w (k + 1)).length < (blockHierarchy w k).length := by
  have hn : blockHierarchy w k ≠ [] := by
    rintro hn; exact h (by rw [hn]; intro a ha; simp at ha)
  obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.mp
    (by simpa using hn : (blockHierarchy w k).getLast? ≠ none)
  have hsucc : blockHierarchy w (k + 1) = cutAt ℓ (blockHierarchy w k) := by
    simp only [blockHierarchy, hℓ]
  have hexp : expand ℓ (blockHierarchy w (k + 1)) = blockHierarchy w k := by
    rw [hsucc, expand_cutAt hℓ]
  have hcnt : (blockHierarchy w k).count ℓ = (blockHierarchy w (k + 1)).length := by
    rw [← hexp, count_expand _ (by rw [hsucc]; exact avoid_cutAt _ _)]
  rw [← hcnt]
  have hle := List.count_le_length (a := ℓ) (l := blockHierarchy w k)
  rcases Nat.lt_or_ge ((blockHierarchy w k).count ℓ) (blockHierarchy w k).length with hlt | hge
  · exact hlt
  · exfalso
    have heq := List.count_eq_length.mp (le_antisymm hle hge)
    exact h fun a ha b hb => by rw [← heq a ha, ← heq b hb]

/-- Some level of the canonical hierarchy is unary. -/
theorem exists_isUnary_blockHierarchy (w : List α) : ∃ k, IsUnary (blockHierarchy w k) := by
  by_contra hne
  push Not at hne
  have key : ∀ k, (blockHierarchy w k).length + k ≤ w.length := by
    intro k
    induction k with
    | zero => simp [blockHierarchy]
    | succ k ih => have := length_blockHierarchy_succ_lt (hne k); omega
  have := key (w.length + 1)
  omega

private local instance instDecidableIsUnary {Γ : Type*} [DecidableEq Γ] (w : List Γ) :
    Decidable (IsUnary w) :=
  inferInstanceAs (Decidable (∀ a ∈ w, ∀ b ∈ w, a = b))

/-- The canonical depth of `w`: the first unary level of its canonical hierarchy. -/
def depth (w : List α) : ℕ :=
  Nat.find (exists_isUnary_blockHierarchy w)

theorem isUnary_depth (w : List α) : IsUnary (blockHierarchy w (depth w)) :=
  Nat.find_spec (exists_isUnary_blockHierarchy w)

theorem not_isUnary_of_lt_depth {w : List α} {k : ℕ} (hk : k < depth w) :
    ¬ IsUnary (blockHierarchy w k) :=
  Nat.find_min (exists_isUnary_blockHierarchy w) hk

theorem depth_le_of_isUnary {w : List α} {k : ℕ} (hk : IsUnary (blockHierarchy w k)) :
    depth w ≤ k :=
  Nat.find_min' (exists_isUnary_blockHierarchy w) hk

/-- The remaining depth from level `q` is bounded by its positive length minus one. -/
theorem depth_le_level_add_length {w : List α} (hw : w ≠ []) (q : ℕ) :
    depth w ≤ q + (blockHierarchy w q).length - 1 := by
  by_cases hq : depth w ≤ q
  · have := List.length_pos_iff.mpr (blockHierarchy_ne_nil hw q); omega
  · have decrease : ∀ t, q + t ≤ depth w →
        (blockHierarchy w (q + t)).length + t ≤ (blockHierarchy w q).length := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        intro ht
        have hp := ih (by omega)
        have hd := length_blockHierarchy_succ_lt (not_isUnary_of_lt_depth (by omega : q + t < depth w))
        have he : q + (t + 1) = q + t + 1 := by omega
        rw [he]
        omega
    have hd := decrease (depth w - q) (by omega)
    have he : q + (depth w - q) = depth w := by omega
    rw [he] at hd
    have := List.length_pos_iff.mpr (blockHierarchy_ne_nil hw (depth w))
    omega

end Canonical

end DeciNSSE.Hierarchy
