import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push
import Mathlib.Tactic.Convert
import Mathlib.Tactic.ByContra

/-! # Holes of finite readers

A hole reaches the target set and has no admitted suffix comparison.
A comparison uses cuts `s < e ≤ |w|` with `w.drop e` a prefix of `w.drop s`,
so terminal comparisons are included.

## Main declarations

- `runPrefix`: the state after the first `i` letters.
- `CoAlignment.IsComp`: comparisons, including terminal cuts.
- `IsReaderHole`: holes of a reader `(M, R, T)`.
- `isReaderHole_iff`: holes in terms of comparisons.

Reader declarations are in `DeciNSSE.Holes`; comparisons are in `DeciNSSE.CoAlignment`.
-/

namespace DeciNSSE.CoAlignment
open scoped List

/-- A comparison `(s,e)` of `u`: `s < e ≤ |u|` and `u[e:] ⪯ u[s:]`. -/
def IsComp {α : Type*} (u : List α) (s e : ℕ) : Prop :=
  s < e ∧ e ≤ u.length ∧ u.drop e <+: u.drop s

end DeciNSSE.CoAlignment

namespace DeciNSSE.Holes
open scoped List

section General
variable {α Q : Type*}

/-- The state reached after the first `i` letters. -/
def runPrefix (M : DFA α Q) (w : List α) (i : ℕ) : Q := M.eval (w.take i)

/-- A hole reaches the target and has no admitted comparison. -/
def IsReaderHole (M : DFA α Q) (R : Q → Q → Prop) (T : Set Q) (w : List α) : Prop :=
  runPrefix M w w.length ∈ T ∧
    ∀ s e, CoAlignment.IsComp w s e → ¬ R (runPrefix M w s) (runPrefix M w e)

/-- Unfolds `IsReaderHole` in terms of `M.eval`, prefixes `w.take`, and suffix prefixes
`w.drop`. -/
theorem isReaderHole_iff (M : DFA α Q) (R : Q → Q → Prop) (T : Set Q) (w : List α) :
    IsReaderHole M R T w ↔ M.eval w ∈ T ∧
      ∀ s e, s < e → e ≤ w.length → w.drop e <+: w.drop s →
        ¬ R (M.eval (w.take s)) (M.eval (w.take e)) := by
  simp only [IsReaderHole, CoAlignment.IsComp, runPrefix, List.take_length, and_imp]

/-- Shortest-word lemma. For a DFA with finitely many states over an arbitrary
alphabet, every word `x` has a sublist `y` (obtained by deleting factors) with
`|y| < |Q|` reaching the same state. -/
theorem exists_short_evalFrom [Fintype Q] (A : DFA α Q) (s : Q) (x : List α) :
    ∃ y, y.Sublist x ∧ y.length < Fintype.card Q ∧ A.evalFrom s y = A.evalFrom s x := by
  induction hn : x.length using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  subst hn
  by_cases hx : x.length < Fintype.card Q
  · exact ⟨x, List.Sublist.refl x, hx, rfl⟩
  · obtain ⟨q, a, b, c, rfl, -, hb, ha, -, hc⟩ :=
      A.evalFrom_split (s := s) (t := A.evalFrom s x) (by omega) rfl
    have hb' : b.length ≠ 0 := fun h0 => hb (List.eq_nil_of_length_eq_zero h0)
    have hlt : (a ++ c).length < (a ++ b ++ c).length := by
      simp only [List.length_append]
      omega
    obtain ⟨y, hy1, hy2, hy3⟩ := ih _ hlt (a ++ c) rfl
    refine ⟨y, hy1.trans (List.Sublist.append (List.sublist_append_left a b)
      (List.Sublist.refl c)), hy2, ?_⟩
    rw [hy3, ← hc, A.evalFrom_of_append s a c, ha]

/-- All lists of length at most `n` with letters in `S`. -/
def boundedLists [DecidableEq α] (S : Finset α) : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => insert [] ((S ×ˢ boundedLists S n).image fun p => p.1 :: p.2)

/-- Membership in `boundedLists S n`. -/
theorem mem_boundedLists [DecidableEq α] (S : Finset α) (n : ℕ) (l : List α) :
    l ∈ boundedLists S n ↔ l.length ≤ n ∧ ∀ a ∈ l, a ∈ S := by
  induction n generalizing l with
  | zero =>
    simp only [boundedLists, Finset.mem_singleton, Nat.le_zero, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · exact fun h => h.1
  | succ n ih =>
    cases l with
    | nil => simp [boundedLists]
    | cons a l =>
      simp only [boundedLists, Finset.mem_insert, reduceCtorEq, false_or, Finset.mem_image,
        Finset.mem_product, Prod.exists, List.cons.injEq, List.length_cons, List.mem_cons,
        forall_eq_or_imp]
      constructor
      · rintro ⟨b, l', ⟨hb, hl'⟩, rfl, rfl⟩
        have := (ih l').mp hl'
        exact ⟨by omega, hb, this.2⟩
      · rintro ⟨hlen, ha, hl⟩
        exact ⟨a, l, ⟨ha, (ih l).mpr ⟨by omega, hl⟩⟩, rfl, rfl⟩

/-- Holehood as a bounded statement. -/
theorem isReaderHole_iff_bounded (M : DFA α Q) (R : Q → Q → Prop) (T : Set Q) (w : List α) :
    IsReaderHole M R T w ↔ runPrefix M w w.length ∈ T ∧
      ∀ s ∈ Finset.range (w.length + 1), ∀ e ∈ Finset.range (w.length + 1), s < e →
        w.drop e <+: w.drop s → ¬ R (runPrefix M w s) (runPrefix M w e) := by
  unfold IsReaderHole
  constructor
  · rintro ⟨hT, hW⟩
    refine ⟨hT, fun s _ e he hse hc => hW s e ⟨hse, ?_, hc⟩⟩
    rw [Finset.mem_range] at he
    omega
  · rintro ⟨hT, hB⟩
    refine ⟨hT, ?_⟩
    rintro s e ⟨hse, hel, hc⟩
    exact hB s (Finset.mem_range.mpr (by omega)) e (Finset.mem_range.mpr (by omega)) hse hc

/-- Reader holes are decidable for decidable relations and targets. -/
instance decHole [DecidableEq α] (M : DFA α Q) (R : Q → Q → Prop) [DecidableRel R]
    (T : Set Q) [DecidablePred (· ∈ T)] (w : List α) : Decidable (IsReaderHole M R T w) :=
  decidable_of_iff _ (isReaderHole_iff_bounded M R T w).symm

end General

end DeciNSSE.Holes
