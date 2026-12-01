import Mathlib.Computability.DFA
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Infix
import Mathlib.Tactic.ByContra

/-! # Finite readers and their holes

A `Reader` equips a deterministic finite automaton with an admission relation on pairs of
states and a set of rejected states. A hole is a word whose run ends in a rejected state
and has no admitted suffix comparison `(s, e)` (`s < e ≤ |w|` with `w.drop e <+: w.drop s`).

## Main declarations

- `IsComparison`, `IsComparison.map`, `isComparison_map_iff`: suffix comparisons and
  boundary-preserving letter maps.
- `Reader`, `Reader.run`, `Reader.IsHole`, `Reader.isHole_iff`, `Reader.isHole_of_hom`,
  `Reader.instDecidableIsHole`: finite readers and their holes.
- `exists_short_evalFrom`, `boundedLists`, `mem_boundedLists`: DFA path shortening and
  bounded word enumeration.
-/

namespace DeciNSSE

open scoped List

section Comparisons

variable {α β : Type*}

/-- A suffix comparison `(s, e)` of `u`: `s < e ≤ |u|` and `u[e:] <+: u[s:]`. -/
def IsComparison (u : List α) (s e : ℕ) : Prop :=
  s < e ∧ e ≤ u.length ∧ u.drop e <+: u.drop s

/-- One step to the left: for `a < b < |u|`, `u[b:] <+: u[a:]` iff the letters agree and
`u[b+1:] <+: u[a+1:]`. -/
theorem drop_prefix_iff_succ (u : List α) {a b : ℕ} (hab : a < b) (hb : b < u.length) :
    u.drop b <+: u.drop a ↔ u[b] = u[a] ∧ u.drop (b + 1) <+: u.drop (a + 1) := by
  rw [List.drop_eq_getElem_cons hb, List.drop_eq_getElem_cons (by omega : a < u.length),
    List.cons_prefix_cons]

/-- Letter maps preserve suffix comparisons. -/
theorem IsComparison.map (f : α → β) {u : List α} {s e : ℕ} (h : IsComparison u s e) :
    IsComparison (u.map f) s e := by
  obtain ⟨hse, he, hc⟩ := h
  refine ⟨hse, by simpa using he, ?_⟩
  rw [← List.map_drop, ← List.map_drop]
  exact hc.map f

/-- A comparison of `f(u)` that is not a comparison of `u` extends to a left-maximal
comparison `(s + 1, e + 1)` of `u` whose boundary letters are distinct with equal `f`-images. -/
private theorem exists_collapse (f : α → β) (u : List α) :
    ∀ k a b, u.length - b = k → a < b → b ≤ u.length →
      (u.map f).drop b <+: (u.map f).drop a → ¬ u.drop b <+: u.drop a →
      ∃ s e, ∃ (hs : s < u.length) (he : e < u.length), s < e ∧
        IsComparison u (s + 1) (e + 1) ∧ u[s] ≠ u[e] ∧ f u[s] = f u[e] := by
  intro k
  induction k with
  | zero =>
    intro a b hk hab hb _ hn
    exact absurd (by rw [show b = u.length by omega]; simp) hn
  | succ k ih =>
    intro a b hk hab hb hm hn
    have hb' : b < u.length := by omega
    have hmb : b < (u.map f).length := by simpa using hb'
    rw [drop_prefix_iff_succ (u.map f) hab hmb] at hm
    simp only [List.getElem_map] at hm
    obtain ⟨hfe, hm⟩ := hm
    by_cases hc : u.drop (b + 1) <+: u.drop (a + 1)
    · refine ⟨a, b, by omega, hb', hab, ⟨by omega, by omega, hc⟩, ?_, hfe.symm⟩
      intro hab'
      exact hn ((drop_prefix_iff_succ u hab hb').mpr ⟨hab'.symm, hc⟩)
    · exact ih (a + 1) (b + 1) (by omega) (by omega) (by omega) hm hc

/-- If a letter map `f` collapses no boundary pair of a left-maximal comparison of `u`,
then `f(u)` has exactly the comparisons of `u`. -/
theorem isComparison_map_iff (f : α → β) (u : List α)
    (hf : ∀ s e (hs : s < u.length) (he : e < u.length), s < e →
      IsComparison u (s + 1) (e + 1) → f u[s] = f u[e] → u[s] = u[e])
    (s e : ℕ) : IsComparison (u.map f) s e ↔ IsComparison u s e := by
  refine ⟨fun h => ?_, IsComparison.map f⟩
  obtain ⟨hse, he, hc⟩ := h
  have he' : e ≤ u.length := by simpa using he
  refine ⟨hse, he', ?_⟩
  by_contra hn
  obtain ⟨s', e', hs', he'', hlt, hcomp, hne, hfe⟩ :=
    exists_collapse f u _ s e rfl hse he' hc hn
  exact hne (hf s' e' hs' he'' hlt hcomp hfe)

end Comparisons

/-- A deterministic reader: a DFA equipped with an admission relation on state pairs and a
set of rejected states. -/
structure Reader (α Q : Type*) where
  /-- The underlying deterministic finite automaton. -/
  dfa : DFA α Q
  /-- Pairs of states that witness an admitted periodic comparison. -/
  admitted : Q → Q → Prop
  /-- The rejected states. -/
  rejected : Set Q

namespace Reader

variable {α Q Q' : Type*}

/-- The state reached after reading the first `i` letters of `w`. -/
def run (R : Reader α Q) (w : List α) (i : ℕ) : Q := R.dfa.eval (w.take i)

/-- A hole reaches a rejected state and has no admitted suffix comparison. -/
def IsHole (R : Reader α Q) (w : List α) : Prop :=
  R.run w w.length ∈ R.rejected ∧
    ∀ s e, IsComparison w s e → ¬ R.admitted (R.run w s) (R.run w e)

/-- Unfolds `Reader.IsHole` in terms of `R.dfa.eval`, `w.take`, and `w.drop`. -/
theorem isHole_iff (R : Reader α Q) (w : List α) :
    R.IsHole w ↔ R.dfa.eval w ∈ R.rejected ∧
      ∀ s e, s < e → e ≤ w.length → w.drop e <+: w.drop s →
        ¬ R.admitted (R.dfa.eval (w.take s)) (R.dfa.eval (w.take e)) := by
  simp only [IsHole, IsComparison, run, List.take_length, and_imp]

/-- A homomorphism of readers that preserves and reflects rejection and admission preserves
and reflects holes. -/
theorem isHole_of_hom {R : Reader α Q} {R' : Reader α Q'} (f : Q → Q')
    (hstart : f R.dfa.start = R'.dfa.start)
    (hstep : ∀ q a, f (R.dfa.step q a) = R'.dfa.step (f q) a)
    (hrej : ∀ q, q ∈ R.rejected ↔ f q ∈ R'.rejected)
    (hadm : ∀ q₁ q₂, R.admitted q₁ q₂ ↔ R'.admitted (f q₁) (f q₂))
    (w : List α) : R.IsHole w ↔ R'.IsHole w := by
  have heval (u : List α) : f (R.dfa.eval u) = R'.dfa.eval u := by
    induction u using List.reverseRecOn with
    | nil => exact hstart
    | append_singleton u a ih =>
      rw [DFA.eval_append_singleton, DFA.eval_append_singleton, hstep, ih]
  simp only [isHole_iff, hrej, hadm, heval]

/-- Holehood as a bounded statement over cut pairs. -/
theorem isHole_iff_bounded (R : Reader α Q) (w : List α) :
    R.IsHole w ↔ R.run w w.length ∈ R.rejected ∧
      ∀ s ∈ Finset.range (w.length + 1), ∀ e ∈ Finset.range (w.length + 1), s < e →
        w.drop e <+: w.drop s → ¬ R.admitted (R.run w s) (R.run w e) := by
  unfold IsHole
  constructor
  · rintro ⟨hT, hW⟩
    refine ⟨hT, fun s _ e he hse hc => hW s e ⟨hse, ?_, hc⟩⟩
    rw [Finset.mem_range] at he
    omega
  · rintro ⟨hT, hB⟩
    refine ⟨hT, ?_⟩
    rintro s e ⟨hse, hel, hc⟩
    exact hB s (Finset.mem_range.mpr (by omega)) e (Finset.mem_range.mpr (by omega)) hse hc

/-- Reader holes are decidable when admission and rejection are decidable. -/
instance instDecidableIsHole [DecidableEq α] (R : Reader α Q)
    [DecidableRel R.admitted] [DecidablePred (· ∈ R.rejected)] (w : List α) :
    Decidable (R.IsHole w) :=
  decidable_of_iff _ (R.isHole_iff_bounded w).symm

end Reader

section Utilities

variable {α Q : Type*}

/-- Shortest-word lemma: in a finite-state DFA, every word `x` has a sublist `y` of length
strictly less than `|Q|` reaching the same state. -/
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

end Utilities

end DeciNSSE
