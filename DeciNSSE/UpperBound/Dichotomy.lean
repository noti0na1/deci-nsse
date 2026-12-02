import DeciNSSE.Reader.Periodic
import DeciNSSE.Reader.Transition
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith

/-! # Dichotomy: periodic continuations vs. rejected dead ends

Every finite rejected-path reader with a hole either has a finite dead-end hole (no
rejected one-letter successor) or an eventually periodic omega-hole with preperiod and
period each at most `|Q|`. Any omega-hole truncates to a finite hole of length at most
`|Q|² + 3|Q|`.

## Main declarations

- `UpperBound.DeadEnd`, `UpperBound.OmegaHole`: dead-end states and eventually periodic
  infinite holes.
- `UpperBound.hole_dichotomy`: hole existence splits into dead-end holes and bounded-period
  omega-holes.
- `UpperBound.short_hole_of_omega`: quadratic finite hole bound `|Q|² + 3|Q|` in the
  periodic case.
-/

namespace DeciNSSE.UpperBound

variable {α Q : Type*} (R : Reader α Q)

/-- A dead end is a rejected state all of whose one-letter successors are accepted. -/
def DeadEnd (q : Q) : Prop := q ∈ R.rejected ∧ ∀ a, R.dfa.step q a ∉ R.rejected

/-- An omega-hole is an eventually periodic stream that is eventually always rejected and
has no admitted pair of equal infinite suffixes. -/
def OmegaHole (W : ℕ → α) : Prop :=
  (∃ A d, 0 < d ∧ PeriodicFrom W A d) ∧
  (∃ J, ∀ j ≥ J, R.dfa.eval (streamPrefix W j) ∈ R.rejected) ∧ R.NoAdmittedEqualSuffix W

private theorem truncate (W : ℕ → α) {A d : ℕ} [rp : R.RejectedPath]
    (hd : 0 < d) (per : PeriodicFrom W A d) (clear : R.NoAdmittedEqualSuffix W)
    (ev : ∃ j, ∀ k ≥ j, R.dfa.eval (streamPrefix W k) ∈ R.rejected) :
    ∃ J, (∀ j, R.dfa.eval (streamPrefix W j) ∈ R.rejected → J ≤ j) ∧
      R.IsHole (streamPrefix W (A + J + d)) ∧
      ∀ k ≥ J, R.dfa.eval (streamPrefix W k) ∈ R.rejected := by
  classical
  obtain ⟨j, hj⟩ := ev
  have hit : ∃ t, R.dfa.eval (streamPrefix W t) ∈ R.rejected := ⟨j, hj j le_rfl⟩
  let J := Nat.find hit
  have first : R.dfa.eval (streamPrefix W J) ∈ R.rejected := Nat.find_spec hit
  have after (k) (hk : J ≤ k) : R.dfa.eval (streamPrefix W k) ∈ R.rejected :=
    rp.between _ _ _ (streamPrefix_prefix W hk) (streamPrefix_prefix W (le_max_left k j))
      first (hj _ (le_max_right ..))
  have hJ : R.FirstRejectedCut (streamPrefix W (A + J + d)) J := by
    refine ⟨by simp; omega, by rwa [streamPrefix_take W (by omega)], ?_⟩
    intro i hi
    rw [streamPrefix_take W (by omega)]
    exact Nat.find_min hit hi
  exact ⟨J, fun _ h => Nat.find_min' hit h,
    (periodic_truncation R rp.earlyAdmission W hd per clear (after _ (by omega)) hJ).1, after⟩

variable [Fintype Q]

private theorem closed_lasso [R.RejectedPath] {v : List α} (hv : R.IsHole v)
    (P : Q → Prop) (start : P (R.dfa.eval v)) (reject : ∀ q, P q → q ∈ R.rejected)
    (next : ∀ q, P q → ∃ a, P (R.dfa.step q a)) :
    ∃ W A d, OmegaHole R W ∧ PeriodicFrom W A d ∧
      A ≤ Fintype.card Q ∧ 0 < d ∧ d ≤ Fintype.card Q := by
  classical
  let letter (q : Q) := if h : P q then (next q h).choose else (next _ start).choose
  let f (q : Q) := R.dfa.step q (letter q)
  let q (i : ℕ) := f^[i] (R.dfa.eval v)
  have step (i : ℕ) : q (i + 1) = f (q i) := Function.iterate_succ_apply' ..
  have inv (i : ℕ) : P (q i) := by
    induction i with
    | zero => exact start
    | succ i ih =>
      rw [step]; simpa [f, letter, ih] using (next _ ih).choose_spec
  let tail (i : ℕ) := letter (q i)
  let W := spliceStream v tail 0
  have run (i : ℕ) : R.dfa.eval (streamPrefix W (v.length + i)) = q i := by
    induction i with
    | zero => simp [W, spliceStream_prefix, q]
    | succ i ih =>
      rw [← Nat.add_assoc, streamPrefix_succ, DFA.eval_append_singleton, ih, step]
      congr 1
      simp [W, tail]
  have ev (j) (hj : v.length ≤ j) : R.dfa.eval (streamPrefix W j) ∈ R.rejected := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [run]; exact reject _ (inv i)
  have clear := extension_noAdmittedEqualSuffix R W hv (spliceStream_prefix ..).symm ev
  obtain ⟨m, d, hd, hN, hp⟩ := trajectory_period f q step
  have per : PeriodicFrom W (v.length + m) d := by
    intro k hk
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
    simpa only [W, Nat.add_assoc, spliceStream_after, Nat.zero_add, tail]
      using congrArg letter (hp i)
  obtain ⟨A, _, ha, _, hm⟩ := exists_leastPreperiod per
  obtain ⟨u, hu, he, hper, hclear⟩ := compress_periodic_prefix R hd ha clear hm
  refine ⟨_, u.length, d,
    ⟨⟨u.length, d, hd, hper⟩, ⟨u.length + v.length, ?_⟩, hclear⟩,
    hper, hu, hd, hN⟩
  intro k hk
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show u.length ≤ k by omega)
  rw [spliceStream_eval R.dfa he]
  exact ev _ (by omega)

private theorem early_periodic_hit (W : ℕ → α) {A d : ℕ} (hd : 0 < d)
    (per : PeriodicFrom W A d) (ev : ∃ j, ∀ k ≥ j, R.dfa.eval (streamPrefix W k) ∈ R.rejected) :
    ∃ j ≤ A + Fintype.card Q * d, R.dfa.eval (streamPrefix W j) ∈ R.rejected := by
  let block := streamPrefix (fun i => W (A + i)) d
  let f (q : Q) := R.dfa.evalFrom q block
  let q := R.dfa.eval (streamPrefix W A)
  have run (k : ℕ) : R.dfa.eval (streamPrefix W (A + k * d)) = f^[k] q := by
    induction k with
    | zero => simp [q]
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, streamPrefix_add]
      change R.dfa.evalFrom R.dfa.start (_ ++ _) = _
      rw [DFA.evalFrom_of_append]
      change R.dfa.evalFrom (R.dfa.eval _) _ = _
      rw [ih, Function.iterate_succ_apply']
      congr 1
      change streamPrefix _ d = streamPrefix _ d
      congr 1; funext i
      rw [show A + k * d + i = A + i + k * d by omega]
      exact periodicFrom_mul per (by omega) k
  obtain ⟨k, h⟩ := ev
  have ht := h (A + k * d) (by nlinarith)
  rw [run] at ht
  obtain ⟨i, _, hi, he⟩ := iterate_small f q k
  exact ⟨A + i * d, Nat.add_le_add_left (Nat.mul_le_mul_right _ hi.le) _, by rwa [run, he]⟩

/-- A finite rejected-path reader has a hole iff it has either a dead-end hole or an
omega-hole whose preperiod and positive period are each at most `|Q|`. -/
theorem hole_dichotomy [rp : R.RejectedPath] :
    (∃ w, R.IsHole w) ↔
      (∃ W A d, OmegaHole R W ∧ PeriodicFrom W A d ∧
        A ≤ Fintype.card Q ∧ 0 < d ∧ d ≤ Fintype.card Q) ∨
      ∃ w, R.IsHole w ∧ DeadEnd R (R.dfa.eval w) := by
  classical
  constructor
  · rintro ⟨v, hv⟩
    by_cases dead : ∃ w, R.IsHole w ∧ DeadEnd R (R.dfa.eval w)
    · exact Or.inr dead
    let P (q : Q) := ∃ w, R.IsHole w ∧ R.dfa.eval w = q
    apply Or.inl (closed_lasso R hv P ⟨v, hv, rfl⟩ _ _)
    · rintro _ ⟨w, hw, rfl⟩
      exact ((R.isHole_iff w).mp hw).1
    · rintro _ ⟨w, hw, rfl⟩
      have can : ∃ a, R.dfa.step (R.dfa.eval w) a ∈ R.rejected := by
        by_contra! none
        exact dead ⟨w, hw, ((R.isHole_iff w).mp hw).1, none⟩
      obtain ⟨a, ha⟩ := can
      have he := R.dfa.eval_append_singleton w a
      exact ⟨a, w ++ [a],
        R.rejected_extension rp.earlyAdmission hw (List.prefix_append ..) (he.symm ▸ ha), he⟩
  · rintro (⟨W, A, d, h, per, _, hd, _⟩ | ⟨w, hw, _⟩)
    · obtain ⟨_, _, hh, _⟩ := truncate R W hd per h.2.2 h.2.1
      exact ⟨_, hh⟩
    · exact ⟨_, hw⟩

/-- An omega-hole in an `N`-state rejected-path reader yields a finite hole of length at
most `N² + 3N`. -/
theorem short_hole_of_omega [R.RejectedPath] {W : ℕ → α} (h : OmegaHole R W) :
    ∃ w, R.IsHole w ∧ w.length ≤ Fintype.card Q ^ 2 + 3 * Fintype.card Q := by
  obtain ⟨⟨A, d, hd, per⟩, ev, clear⟩ := h
  obtain ⟨J, _, hole, after⟩ := truncate R W hd per clear ev
  let P (q : Q) := ∃ i ≥ J, R.dfa.eval (streamPrefix W i) = q
  have closed : ∀ q, P q → ∃ a, P (R.dfa.step q a) := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨W i, i + 1, by omega, by rw [streamPrefix_succ, DFA.eval_append_singleton]⟩
  obtain ⟨U, a, b, hu, hp, ha, hb, hbN⟩ :=
    closed_lasso R hole P ⟨A + J + d, by omega, rfl⟩
      (fun _ ⟨i, hi, he⟩ => he ▸ after i hi) closed
  obtain ⟨j, minJ, hh, _⟩ := truncate R U hb hp hu.2.2 hu.2.1
  obtain ⟨i, hi, hit⟩ := early_periodic_hit R U hb hp hu.2.1
  refine ⟨_, hh, ?_⟩
  rw [streamPrefix_length]
  have := minJ _ hit
  have := Nat.mul_le_mul_left (Fintype.card Q) hbN
  nlinarith

end DeciNSSE.UpperBound
