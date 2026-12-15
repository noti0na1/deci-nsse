import DeciNSSE.UpperBound.Finite
import DeciNSSE.UpperBound.Regular
import DeciNSSE.Satisfiability.BoundSets

/-! # A polynomial path check and a bounded-search characterization

Compute rows of the signed relation by folding single-letter images. Recursion
over all paths through the constraint system would not give a polynomial check.
The path bound gives a nondeterministic exponential-time algorithm. -/

namespace DeciNSSE.UpperBound

open SignDuality
open scoped List

variable {n k : ℕ} {ψ : ConstraintSystem n (2 * k)} {X Y : Var (2 * k)}
  {w : Word n} {ϕ : ConstraintSystem n k} {x y : Var k} {c : Fin n → Bool}

/-- Multiply a single row by the relations along a word. -/
def row (ψ : ConstraintSystem n (2 * k)) (z : Var (2 * k)) (u : Word n) :=
  let pairs := derivedPairs ψ
  u.foldl (fun s i => upperStep ψ pairs i s) (upperSet ψ z [])

@[simp] theorem mem_row {z t : Var (2 * k)} :
    t ∈ row ψ z w ↔ UpperAt ψ w z t := by
  have eq : row ψ z w = upperSet ψ z w := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w a ih =>
      rw [upperSet_append, ← ih]
      simp [row]
  rw [eq, mem_upperSet]

/-- Expand the disjointness test into constants and suffix comparisons.
The satisfiability guard is separate. -/
def checkPath (ψ : ConstraintSystem n (2 * k)) (X Y : Var (2 * k)) (w : Word n) : Bool :=
  let pairs := derivedPairs ψ
  let A := fun i => row ψ X (w.take i)
  let C := fun i => A i ∪ row ψ (flipV Y) (w.take i)
  let I := Finset.range (w.length + 1)
  decide (∀ i ∈ I, ∀ z ∈ C i, ¬ ∃ a ∈ topVars ψ, (a, flipV z) ∈ pairs) &&
    (decide (∀ z ∈ A w.length, ¬ ∃ a ∈ upperLits ψ, (z, a.1) ∈ pairs) &&
    decide (∀ i ∈ I, ∀ j ∈ I, w.drop j <+: w.drop i → ∀ z ∈ A j, flipV z ∉ C i))

theorem checkPath_iff :
    checkPath ψ X Y w = true ↔ Checks ψ X Y w := by
  rw [checks_iff_cuts]
  simp only [checkPath, Clear, Final, Compatible, targets, Bool.and_eq_true,
    decide_eq_true_eq, Finset.mem_range, Nat.lt_succ_iff, Finset.mem_union, mem_row,
    List.take_length, mem_derivedPairs,
    ← lowerTop_iff_vars, ← upperF_iff_lits]

/-- Check one word on the chosen side, independently of satisfiability. -/
def sideB (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) (θ : Side) (w : Word n) :=
  checkPath (signed c ϕ) (sideQuery x y θ).1 (sideQuery x y θ).2 w

theorem sideB_iff (hs : Satisfiable c ϕ) (θ : Side) :
    sideB c ϕ x y θ w = true ↔ Unsafe c ϕ x y θ w :=
  checkPath_iff.trans ((checks_iff hs).trans (unsafe_iff_separates θ).symm)

/-- A side and a path checked without quantifying over trees. -/
def Certificate (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) :=
  ∃ θ w, sideB c ϕ x y θ w = true ∧ w.length ≤ bound k

/-- The bounded certificate criterion for arbitrary trees. -/
theorem not_entails_iff_bounded :
    ¬ Entails c ϕ x y ↔ satB c ϕ = true ∧ Certificate c ϕ x y := by
  rw [not_entails_iff, satB_iff]
  constructor
  · rintro ⟨θ, w, h, hl⟩
    obtain ⟨ρ, hs, _⟩ := (unsafe_iff_separates θ).mp h
    exact ⟨⟨ρ, hs⟩, θ, w, (sideB_iff ⟨ρ, hs⟩ θ).mpr h, hl⟩
  · rintro ⟨hs, θ, w, h, hl⟩
    exact ⟨θ, w, (sideB_iff hs θ).mp h, hl⟩

/-- Regular trees use the same satisfiability guard and certificate. -/
theorem not_entailsReg_iff_bounded :
    ¬ EntailsReg c ϕ x y ↔ satB c ϕ = true ∧ Certificate c ϕ x y := by
  constructor
  · exact fun h => not_entails_iff_bounded.mp (fun he => h (fun σ hs => he _ hs))
  · rintro ⟨hs, θ, w, h, _⟩ he
    obtain ⟨σ, hs, hsep⟩ := regular_countermodel ((satB_iff ..).mp hs)
      (checkPath_iff.mp (show checkPath _ _ _ _ = true from h))
    exact hsep.not_le (he σ hs)

/-- For finite trees only the satisfiability guard changes. -/
theorem not_entailsFin_iff_bounded :
    ¬ EntailsFin c ϕ x y ↔ satFinB c ϕ = true ∧ Certificate c ϕ x y := by
  rw [satFinB_iff]
  constructor
  · intro h
    have hc := (not_entails_iff_bounded.mp (fun he : Entails c ϕ x y => h (fun σ hs => he _ hs))).2
    unfold EntailsFin at h
    push Not at h
    obtain ⟨σ, hs, _⟩ := h
    exact ⟨⟨σ, hs⟩, hc⟩
  · rintro ⟨hs, θ, w, h, _⟩ he
    obtain ⟨σ, hs, hsep, _⟩ := finite_completion hs
      (checkPath_iff.mp (show checkPath _ _ _ _ = true from h))
    exact hsep.not_le (he σ hs)

end DeciNSSE.UpperBound

namespace DeciNSSE

section Refutations

variable {n k : ℕ}

/-- Check satisfiability and whether the supplied word passes on its side. -/
def refutesB (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (θ : Side) (w : List (Fin n)) : Bool :=
  satB c ϕ && UpperBound.sideB c ϕ x y θ w

/-- The Boolean certificate holds exactly for unsafe words. -/
theorem refutesB_iff_unsafe (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (θ : Side) (w : List (Fin n)) :
    refutesB c ϕ x y θ w = true ↔ Unsafe c ϕ x y θ w := by
  rw [refutesB, Bool.and_eq_true]
  constructor
  · rintro ⟨hs, hw⟩
    exact (UpperBound.sideB_iff ((satB_iff c ϕ).mp hs) θ).mp hw
  · intro hu
    obtain ⟨ρ, hρ, _⟩ := (unsafe_iff_separates θ).mp hu
    have hs : Satisfiable c ϕ := ⟨ρ, hρ⟩
    exact ⟨(satB_iff c ϕ).mpr hs,
      (UpperBound.sideB_iff hs θ).mpr hu⟩

/-- A successful Boolean certificate refutes unrestricted entailment. -/
theorem refutesB_correct {c : Fin n → Bool} {ϕ : ConstraintSystem n k} {x y : Var k}
    {θ : Side} {w : List (Fin n)} (h : refutesB c ϕ x y θ w = true) :
    ¬ Entails c ϕ x y := by
  exact fun he => (entails_iff_not_sideUnsafe ..).mp he θ w ((refutesB_iff_unsafe ..).mp h)

/-- Every failure of entailment has a side and a word passing the Boolean check. -/
theorem not_entails_iff_refutesB (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) :
    ¬ Entails c ϕ x y ↔ ∃ θ w, refutesB c ϕ x y θ w = true := by
  simp only [refutesB_iff_unsafe, entails_iff_not_sideUnsafe, not_forall, not_not]

end Refutations

variable {n k : ℕ} (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)

/-- The same certificate and satisfiability test work over arbitrary and regular trees. -/
theorem entailsReg_iff_entails : EntailsReg c ϕ x y ↔ Entails c ϕ x y := by
  rw [← not_iff_not, UpperBound.not_entailsReg_iff_bounded, UpperBound.not_entails_iff_bounded]

/-- Finite entailment adds just the case of a system with no finite solution. -/
theorem entailsFin_iff :
    EntailsFin c ϕ x y ↔ ¬ SatisfiableFin c ϕ ∨ Entails c ϕ x y := by
  rw [← not_iff_not, UpperBound.not_entailsFin_iff_bounded, satFinB_iff, not_or, not_not,
    UpperBound.not_entails_iff_bounded, satB_iff]
  exact and_congr_right fun ⟨σ, hs⟩ => (and_iff_right (show Satisfiable c ϕ from ⟨_, hs⟩)).symm

end DeciNSSE
