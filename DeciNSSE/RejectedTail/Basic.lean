import DeciNSSE.Holes.Basic

/-! # Rejected paths and the admission cone

Rejection persists between two rejected prefixes, rather than under arbitrary
extensions. If the first rejected cut is `J`, every witnessed admitted
comparison has `s < e ≤ J`, including comparisons ending at `J`. This admission
cone confines all possible admitted endpoints to the initial segment.

## Main declarations

- `IsFirstRejectedPrefix`: the first rejected cut.
- `AdmissionCone`, `RejectedPath`: the invariant of the readers that arise
  from entailment.
- `BoundedRejectedTail`: some hole has a rejected tail of bounded length.

All modules of `RejectedTail/` use the namespace `DeciNSSE.RejectedTail`.
-/

namespace DeciNSSE.RejectedTail
open Holes
variable {α Q : Type*}

/-- The first rejected cut (a cut whose state is in the target), including cut zero. -/
def IsFirstRejectedPrefix (M : DFA α Q) (T : Set Q) (w : List α) (J : ℕ) : Prop :=
  J ≤ w.length ∧ M.eval (w.take J) ∈ T ∧ ∀ i < J, M.eval (w.take i) ∉ T

/-- Every admitted comparison of a rejected word (including terminal comparisons) ends at or
before the first rejected cut `J`. -/
def AdmissionCone (M : DFA α Q) (R : Q → Q → Prop) (T : Set Q) : Prop :=
  ∀ w J, M.eval w ∈ T → IsFirstRejectedPrefix M T w J →
    ∀ s e, s < e → e ≤ w.length → w.drop e <+: w.drop s →
      R (M.eval (w.take s)) (M.eval (w.take e)) → e ≤ J

/-- Rejection holds between rejected prefixes, and admitted comparisons end at or before the
first rejection. -/
class RejectedPath (M : DFA α Q) (R : Q → Q → Prop) (T : Set Q) : Prop where
  /-- A prefix between two rejected prefixes is rejected. -/
  between : ∀ v u w, v <+: u → u <+: w → M.eval v ∈ T → M.eval w ∈ T → M.eval u ∈ T
  /-- Admitted comparisons end at or before the first rejected cut. -/
  cone : AdmissionCone M R T

/-- If a reader has a hole, then it has some hole whose rejected tail has length at most `B`
(existential over holes, not uniform over all rejected prefixes). -/
def BoundedRejectedTail (M : DFA α Q) (R : Q → Q → Prop) (T : Set Q) (B : ℕ) : Prop :=
  (∃ w, IsReaderHole M R T w) →
    ∃ w J, IsReaderHole M R T w ∧ IsFirstRejectedPrefix M T w J ∧ w.length - J ≤ B

/-- A word reaching the target has a first rejected cut. -/
theorem exists_firstRejectedPrefix (M : DFA α Q) (T : Set Q) {w : List α}
    (hw : M.eval w ∈ T) : ∃ J, IsFirstRejectedPrefix M T w J := by
  classical
  have hex : ∃ J, J ≤ w.length ∧ M.eval (w.take J) ∈ T :=
    ⟨w.length, le_rfl, by simpa using hw⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro i hi ht
  exact Nat.find_min hex hi ⟨by have := (Nat.find_spec hex).1; omega, ht⟩

/-- A comparison identifies letters at distance `e - s`. -/
theorem comparison_letters {w : List α} {s e k : ℕ}
    (hse : s < e) (he : e ≤ k) (hk : k < w.length)
    (hp : w.drop e <+: w.drop s) : w[k - (e - s)]? = w[k]? := by
  have hlen : k - e < (w.drop e).length := by simp; omega
  obtain ⟨t, ht⟩ := hp
  have hh := congrArg (fun l : List α => l[k - e]?) ht
  rw [List.getElem?_append_left hlen] at hh
  simp only [List.getElem?_drop] at hh
  have h1 : e + (k - e) = k := by omega
  have h2 : s + (k - e) = k - (e - s) := by omega
  simpa only [h1, h2] using hh.symm

end DeciNSSE.RejectedTail
