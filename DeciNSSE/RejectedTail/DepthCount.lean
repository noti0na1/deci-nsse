import DeciNSSE.Holes.Depth
import DeciNSSE.Holes.Supports
import DeciNSSE.Holes.StartCores

/-! # Depth after empty support

Once support is empty, only the introduced start cores remain, bounding the
canonical hierarchy depth.

## Main declarations

- `depth_le_level_add_length`: remaining depth bounded by current level length.
- `depth_le_of_empty_support`: depth after the support is empty.

The declarations are in the namespace `DeciNSSE.RejectedTail`.
-/

namespace DeciNSSE.RejectedTail
open CoAlignment LetteredHierarchy Supports HierarchyDepth StartCores

section
variable {α Q : Type*} [DecidableEq α] [Inhabited α] [DecidableEq Q]
variable (E : Lettered α Q) {w : List α}

/-- The remaining depth is bounded by the current level's positive length. -/
theorem depth_le_level_add_length (hw : w ≠ []) (q : ℕ) :
    depth w ≤ q + (hierOf w q).length - 1 := by
  by_cases hq : depth w ≤ q
  · have := List.length_pos_iff.mpr (hierOf_ne_nil hw q); omega
  · have decrease : ∀ t, q + t ≤ depth w →
        (hierOf w (q + t)).length + t ≤ (hierOf w q).length := by
      intro t
      induction t with
      | zero => simp
      | succ t ih =>
        intro ht
        have hp := ih (by omega)
        have hd := length_hierOf_succ_lt (not_isUnary_of_lt_depth (by omega : q + t < depth w))
        have he : q + (t + 1) = q + t + 1 := by omega
        rw [he]
        omega
    have hd := decrease (depth w - q) (by omega)
    have he : q + (depth w - q) = depth w := by omega
    rw [he] at hd
    have := List.length_pos_iff.mpr (hierOf_ne_nil hw (depth w))
    omega

/-- If level `q` has empty support, then it consists of at most `q` start cores, so
`depth w ≤ 2 * q - 1`. -/
theorem depth_le_of_empty_support (hw : w ≠ []) {q : ℕ} (he : supp E w q = ∅) :
    depth w ≤ 2 * q - 1 := by
  have hall : ∀ x < (hierOf w q).length,
      isStart q ((tower E (markOf w) q).core (hierOf w q) x) = true := by
    intro x hx
    rw [isStart_eq_true_iff]
    cases ho : orig q ((tower E (markOf w) q).core (hierOf w q) x) with
    | none => rfl
    | some z =>
      have hz : z ∈ supp E w q := mem_supp.mpr ⟨x, hx, ho⟩
      rw [he] at hz
      exact (Finset.notMem_empty z hz).elim
  have hlen : (hierOf w q).length ≤ sCount E w q := by
    have := (startCore_invariants E hw q).1 ((hierOf w q).length - 1)
      (by have := List.length_pos_iff.mpr (hierOf_ne_nil hw q); omega)
    have hh := this.mp (hall _ (by have := List.length_pos_iff.mpr (hierOf_ne_nil hw q); omega))
    omega
  have := sCount_le_level E hw q
  have := depth_le_level_add_length hw q
  omega

end
end DeciNSSE.RejectedTail
