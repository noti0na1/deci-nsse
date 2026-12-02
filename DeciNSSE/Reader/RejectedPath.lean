import DeciNSSE.Reader.Basic

/-! # Rejected paths and early admission

In a reader with the rejected-path property (`Reader.RejectedPath`), rejection is convex
along prefixes (betweenness) and every admitted comparison of a rejected word ends at or
before its first rejected cut (`EarlyAdmission`). Consequently, every rejected extension
of a hole remains a hole (`Reader.rejected_extension`).

## Main declarations

- `Reader.FirstRejectedCut`, `Reader.exists_firstRejectedCut`: the first rejected cut.
- `Reader.EarlyAdmission`, `Reader.RejectedPath`: the rejected-path property.
- `comparison_letters`, `comparison_take`, `Reader.rejected_extension`: stability of holes
  under rejected extensions.
-/

namespace DeciNSSE

open scoped List

variable {α Q : Type*}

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

/-- Restrict a suffix comparison to a shorter prefix. -/
theorem comparison_take {w : List α} {s e n : ℕ}
    (hse : s ≤ e) (hen : e ≤ n) (hp : w.drop e <+: w.drop s) :
    (w.take n).drop e <+: (w.take n).drop s := by
  rw [List.drop_take, List.drop_take]
  exact (hp.take (n - e)).trans (List.take_prefix_take_left (by omega))

namespace Reader

/-- `J` is the first rejected cut of `w` (including cut `0`). -/
def FirstRejectedCut (R : Reader α Q) (w : List α) (J : ℕ) : Prop :=
  J ≤ w.length ∧ R.dfa.eval (w.take J) ∈ R.rejected ∧ ∀ i < J, R.dfa.eval (w.take i) ∉ R.rejected

/-- Early admission: every admitted comparison of a rejected word (including terminal
comparisons) ends at or before its first rejected cut `J`. -/
def EarlyAdmission (R : Reader α Q) : Prop :=
  ∀ w J, R.dfa.eval w ∈ R.rejected → R.FirstRejectedCut w J →
    ∀ s e, s < e → e ≤ w.length → w.drop e <+: w.drop s →
      R.admitted (R.dfa.eval (w.take s)) (R.dfa.eval (w.take e)) → e ≤ J

/-- The rejected-path property: rejection is convex along prefixes (betweenness), and
admitted comparisons satisfy early admission. -/
class RejectedPath (R : Reader α Q) : Prop where
  /-- A prefix between two rejected prefixes is rejected. -/
  between : ∀ v u w, v <+: u → u <+: w →
    R.dfa.eval v ∈ R.rejected → R.dfa.eval w ∈ R.rejected → R.dfa.eval u ∈ R.rejected
  /-- Every admitted comparison of a rejected word ends at or before the first rejected cut. -/
  earlyAdmission : R.EarlyAdmission

/-- Every rejected word has a first rejected cut. -/
theorem exists_firstRejectedCut (R : Reader α Q) {w : List α} (hw : R.dfa.eval w ∈ R.rejected) :
    ∃ J, R.FirstRejectedCut w J := by
  classical
  have hex : ∃ J, J ≤ w.length ∧ R.dfa.eval (w.take J) ∈ R.rejected :=
    ⟨w.length, le_rfl, by simpa using hw⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro i hi ht
  exact Nat.find_min hex hi ⟨by have := (Nat.find_spec hex).1; omega, ht⟩

/-- Extending a hole to another rejected word preserves holehood under early admission. -/
theorem rejected_extension (R : Reader α Q) (hc : R.EarlyAdmission) {v w : List α}
    (hv : R.IsHole v) (hvw : v <+: w) (hw : R.dfa.eval w ∈ R.rejected) :
    R.IsHole w := by
  obtain ⟨J, hJ⟩ := R.exists_firstRejectedCut hw
  have hvT := (R.isHole_iff v).mp hv |>.1
  have hjv : J ≤ v.length := by
    by_contra hn
    apply hJ.2.2 v.length (by omega)
    simpa only [← List.prefix_iff_eq_take.mp hvw] using hvT
  apply (R.isHole_iff w).mpr
  refine ⟨hw, ?_⟩
  intro s e hse he hp hr
  have heJ := hc w J hw hJ s e hse he hp hr
  have hev : e ≤ v.length := heJ.trans hjv
  have htake : w.take v.length = v := (List.prefix_iff_eq_take.mp hvw).symm
  have hc := comparison_take hse.le hev hp
  rw [htake] at hc
  apply ((R.isHole_iff v).mp hv).2 s e hse hev hc
  rw [← htake, List.take_take, List.take_take, min_eq_left (by omega), min_eq_left hev]
  exact hr

end Reader

end DeciNSSE
