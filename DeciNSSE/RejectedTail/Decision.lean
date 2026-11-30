import DeciNSSE.RejectedTail.BoundedTail
import DeciNSSE.RejectedTail.Depth
import DeciNSSE.Holes.ElementaryBound

/-! # Decidable holes for finite readers

A hole can be chosen with a linear rejected tail. The return gap turns this
tail bound into a depth bound in the number of reader states. Elementary
bounded-depth compression gives an executable finite search over words,
including the empty alphabet.

## Main declarations

- `holeDepthBound`, `holeDepthBound_le`: the depth bound `d = 2N(4N - 1) - 1`,
  at most `8 N^2`.
- `holeLengthBound`, `dictionaryExponent_hole_lt`, `holeLengthBound_le`: the
  length bound `L(N, d) ≤ 2 ^ 2 ^ (1280 (N + 1)^5)`.
- `hole_iff_bounded_depth`, `hole_iff_bounded_length`: some hole is short.
- `hole_iff_search`, `decideHole`: the finite search and the decision
  procedure.

The declarations are in the namespace `DeciNSSE.RejectedTail`.
-/

namespace DeciNSSE.RejectedTail

open Holes LetteredHierarchy HierarchyDepth
variable {α Q : Type*}

/-- The depth bound combines the linear tail bound with the state count. -/
def holeDepthBound (N : ℕ) : ℕ :=
  2 * N * (4 * N - 1) - 1

/-- Elementary witness-length bound obtained by instantiating `ElementaryBound.lengthBound`
at `holeDepthBound N`. -/
def holeLengthBound (N : ℕ) : ℕ :=
  ElementaryBound.lengthBound N (holeDepthBound N)

/-- The depth bound is at most `8 N^2`. -/
theorem holeDepthBound_le (N : ℕ) : holeDepthBound N ≤ 8 * N ^ 2 :=
  calc
    holeDepthBound N ≤ 2 * N * (4 * N - 1) := Nat.sub_le _ _
    _ ≤ 2 * N * (4 * N) := by gcongr; omega
    _ = 8 * N ^ 2 := by ring

/-- The normal dictionary exponent at the hole depth bound is below `256 (N + 1)^5`. -/
theorem dictionaryExponent_hole_lt (N : ℕ) :
    ElementaryBound.dictionaryExponent N (holeDepthBound N) < 256 * (N + 1) ^ 5 := by
  have hd := holeDepthBound_le N
  set d := holeDepthBound N
  have hprod : 4 * N * (N + d) * (d + 1) ≤ 4 * N * (8 * N ^ 2 + N) * (8 * N ^ 2 + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
  unfold ElementaryBound.dictionaryExponent
  nlinarith [hprod, hd, Nat.zero_le (N ^ 4), Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]

/-- The total witness allowance is doubly exponential in a degree-five polynomial:
`ElementaryBound.lengthBound_le` gives the top exponent `5 E + 3` for the dictionary
exponent `E < 256 (N + 1)^5`, and `5 * 256 = 1280`. -/
theorem holeLengthBound_le (N : ℕ) :
    holeLengthBound N ≤ 2 ^ 2 ^ (1280 * (N + 1) ^ 5) := by
  have hE := dictionaryExponent_hole_lt N
  apply (ElementaryBound.lengthBound_le N (holeDepthBound N)).trans
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable [DecidableEq α] [Fintype Q] [DecidableEq Q]
variable (M : DFA α Q) (R : Q → Q → Prop) (T : Set Q) [RejectedPath M R T]

/-- The rejected-tail and depth bounds reduce hole existence to bounded depth. -/
theorem hole_iff_bounded_depth [Inhabited α] :
    (∃ w, IsReaderHole M R T w) ↔
      IsReaderHole M R T [] ∨
      ∃ w, w ≠ [] ∧ IsReaderHole M R T w ∧ InL (holeDepthBound (Fintype.card Q)) w := by
  constructor
  · intro hh
    obtain ⟨w, J, hw, hJ, hb⟩ := boundedRejectedTail_of_rejectedPath M R T hh
    by_cases hn : w = []
    · exact Or.inl (hn ▸ hw)
    · refine Or.inr ⟨w, hn, hw, depth w, ?_, isUnary_depth w⟩
      have hd := rejected_depth M T hn ((Holes.isReaderHole_iff _ _ _ _).mp hw).1 hJ
      have hQ : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
      apply hd.trans
      simp only [holeDepthBound]
      exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (by omega)) 1
  · rintro (hh | ⟨w, _, hh, _⟩)
    · exact ⟨[], hh⟩
    · exact ⟨w, hh⟩

/-- A total finite witness bound on the hole language. -/
theorem hole_iff_bounded_length_of_inhabited [Inhabited α] :
    (∃ w, IsReaderHole M R T w) ↔
      ∃ w, IsReaderHole M R T w ∧ w.length ≤ holeLengthBound (Fintype.card Q) := by
  constructor
  · intro hh
    rcases (hole_iff_bounded_depth M R T).mp hh with hnil | hnon
    · exact ⟨[], hnil, Nat.zero_le _⟩
    · obtain ⟨w, hw0, hw, hL⟩ := hnon
      obtain ⟨v, hv, _, hlen⟩ := ElementaryBound.exists_short_hole
        ((isHole_ofReader_iff M R T hw0).mpr hw) hL
      exact ⟨v, (isHole_ofReader_iff M R T hv.ne_nil).mp hv, hlen⟩
  · rintro ⟨w, hw, _⟩
    exact ⟨w, hw⟩

/-- The explicit length bound also covers the empty alphabet. -/
theorem hole_iff_bounded_length :
    (∃ w, IsReaderHole M R T w) ↔
      ∃ w, IsReaderHole M R T w ∧ w.length ≤ holeLengthBound (Fintype.card Q) := by
  classical
  by_cases hn : Nonempty α
  · let : Inhabited α := Classical.inhabited_of_nonempty hn
    exact hole_iff_bounded_length_of_inhabited M R T
  · have hem (w : List α) : w = [] := by
      cases w with
      | nil => rfl
      | cons a w => exact (hn ⟨a⟩).elim
    constructor
    · rintro ⟨w, hw⟩
      exact ⟨w, hw, by simp [hem w]⟩
    · rintro ⟨w, hw, _⟩
      exact ⟨w, hw⟩

/-- Hole existence is a finite search over the words of length at most
`holeLengthBound N`, where `N` is the state count; no default alphabet letter is needed. -/
theorem hole_iff_search [Fintype α] {N : ℕ} (hN : Fintype.card Q = N) :
    (∃ w, IsReaderHole M R T w) ↔
      ∃ w ∈ Packets.boundedLists (Finset.univ : Finset α) (holeLengthBound N),
        IsReaderHole M R T w := by
  subst hN
  rw [hole_iff_bounded_length M R T]
  simp only [Packets.mem_boundedLists, Finset.mem_univ, implies_true,
    and_true]
  exact exists_congr (fun _ => and_comm)

/-- Computable decision for every finite-alphabet rejected-path instance. The state
count `N` is an argument, so the search enumerates words only. -/
def decideHole [Fintype α] [DecidableRel R] [DecidablePred (· ∈ T)] {N : ℕ}
    (hN : Fintype.card Q = N) : Decidable (∃ w, IsReaderHole M R T w) :=
  decidable_of_iff _ (hole_iff_search M R T hN).symm

end DeciNSSE.RejectedTail
