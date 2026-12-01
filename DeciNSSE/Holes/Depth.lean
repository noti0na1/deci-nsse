import DeciNSSE.Holes.Hierarchy.Starts
import DeciNSSE.Holes.Hierarchy.Unary
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Push

/-! # Canonical hierarchy depth

The first unary level of the canonical hierarchy exists because every
non-unary step strictly decreases word length. This level defines depth.

## Main declarations

- `length_hierOf_succ_lt`: a non-unary level is longer than the next one.
- `depth`, `isUnary_depth`, `depth_le_of_isUnary`: the canonical depth, the
  first unary level.

The declarations are in the namespace `DeciNSSE.HierarchyDepth`.
-/

namespace DeciNSSE.HierarchyDepth
open DeciNSSE.LetteredHierarchy
open scoped List

universe u v

section Depth
variable {α : Type u} [DecidableEq α] [Inhabited α]

/-- A nonempty level ends with its marker. -/
theorem getLast?_hierOf_of_ne_nil {w : List α} {k : ℕ} (h : hierOf w k ≠ []) :
    (hierOf w k).getLast? = some (markOf w k) := by
  rw [markOf, List.getLastD_eq_getLast?]
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp
    (by simpa using h : (hierOf w k).getLast? ≠ none)
  simp [ha]

/-- A level that is not unary is strictly longer than the next one. -/
theorem length_hierOf_succ_lt {w : List α} {k : ℕ} (h : ¬ IsUnary (hierOf w k)) :
    (hierOf w (k + 1)).length < (hierOf w k).length := by
  have hn : hierOf w k ≠ [] := by
    rintro hn; exact h (by rw [hn]; intro a ha; simp at ha)
  have hlast := getLast?_hierOf_of_ne_nil hn
  have hexp : expand (markOf w k) (hierOf w (k + 1)) = hierOf w k := by
    rw [hierOf_succ, expand_cutAt hlast]
  have hcnt : (hierOf w k).count (markOf w k) = (hierOf w (k + 1)).length := by
    rw [← hexp, count_expand _ (avoid_hierOf k)]
  rw [← hcnt]
  have hle := List.count_le_length (a := markOf w k) (l := hierOf w k)
  rcases Nat.lt_or_ge ((hierOf w k).count (markOf w k)) (hierOf w k).length with hlt | hge
  · exact hlt
  · exfalso
    have heq := List.count_eq_length.mp (le_antisymm hle hge)
    exact h fun a ha b hb => by rw [← heq a ha, ← heq b hb]

/-- Some level of the canonical hierarchy is unary. -/
theorem exists_isUnary_hierOf (w : List α) : ∃ k, IsUnary (hierOf w k) := by
  by_contra hne
  push Not at hne
  have key : ∀ k, (hierOf w k).length + k ≤ w.length := by
    intro k
    induction k with
    | zero => simp [hierOf]
    | succ k ih => have := length_hierOf_succ_lt (hne k); omega
  have := key (w.length + 1)
  omega

private local instance instDecidableIsUnary {Γ : Type*} [DecidableEq Γ] (w : List Γ) :
    Decidable (IsUnary w) :=
  inferInstanceAs (Decidable (∀ a ∈ w, ∀ b ∈ w, a = b))

/-- The canonical depth `D(w)`: the first unary level of the canonical hierarchy. -/
def depth (w : List α) : ℕ :=
  Nat.find (exists_isUnary_hierOf w)

/-- The level at the canonical depth is unary. -/
theorem isUnary_depth (w : List α) : IsUnary (hierOf w (depth w)) :=
  Nat.find_spec (exists_isUnary_hierOf w)

/-- Levels below the canonical depth are not unary. -/
theorem not_isUnary_of_lt_depth {w : List α} {k : ℕ} (hk : k < depth w) :
    ¬ IsUnary (hierOf w k) :=
  Nat.find_min (exists_isUnary_hierOf w) hk

/-- Every unary level lies at or above the canonical depth. -/
theorem depth_le_of_isUnary {w : List α} {k : ℕ} (hk : IsUnary (hierOf w k)) : depth w ≤ k :=
  Nat.find_min' (exists_isUnary_hierOf w) hk

end Depth

end DeciNSSE.HierarchyDepth
