import DeciNSSE.Certificates.CoverAutomaton

/-! # Certificates for subtype entailment

A negative answer gives a passing path. A positive answer gives either
unsatisfiability or a closed cover for each side. Both checks are justified
by the path criterion.
-/

namespace DeciNSSE.Certificates

open Checker

variable {n k : ℕ} (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)

/-- A refutation names a side and a counterexample path. -/
structure Refutation (n : ℕ) where
  /-- The side of the query. -/
  side : Side
  /-- A path passing the test on that side. -/
  word : List (Fin n)

/-- Entailment is certified by unsatisfiability or by a cover of each side. -/
inductive Entailment (n : ℕ) where
  /-- The system is unsatisfiable. -/
  | unsat
  /-- Covering automata for the left and right sides. -/
  | cover (left right : Cover (Fin n))

/-- Check satisfiability and the path test. -/
def checkRefutation (cert : Refutation n) : Bool :=
  refutesB c ϕ x y cert.side cert.word

/-- The refutation check is `refutesB` by definition. -/
theorem checkRefutation_eq_refutesB (cert : Refutation n) :
    checkRefutation c ϕ x y cert = refutesB c ϕ x y cert.side cert.word := rfl

/-- Check the finite covering automaton of one query side. -/
def checkSide (θ : Side) (cert : Cover (Fin n)) : Bool :=
  checkCover (sidePath c ϕ x y θ) cert

/-- Check an unsatisfiability certificate or both side covers. -/
def checkEntailment : Entailment n → Bool
  | .unsat => !(satB c ϕ)
  | .cover left right =>
    let paths := bothPaths c ϕ x y
    checkCover paths.1 left && checkCover paths.2 right

/-- An accepted refutation disproves arbitrary-tree entailment. -/
theorem checkRefutation_sound (cert : Refutation n)
    (h : checkRefutation c ϕ x y cert = true) : ¬ Entails c ϕ x y :=
  refutesB_correct h

/-- An accepted entailment certificate proves arbitrary-tree entailment. -/
theorem checkEntailment_sound (cert : Entailment n)
    (h : checkEntailment c ϕ x y cert = true) : Entails c ϕ x y := by
  by_contra hn
  obtain ⟨θ, w, hw⟩ := (not_entails_iff_refutesB ..).mp hn
  obtain ⟨hs, hw⟩ := Bool.and_eq_true_iff.mp hw
  cases cert with
  | unsat => simp [checkEntailment, hs] at h
  | cover l r =>
    simp only [checkEntailment, bothPaths_eq, Bool.and_eq_true] at h
    have pass := (sidePath_iff ..).mpr hw
    cases θ
    · exact checkCover_sound _ l h.1 w pass
    · exact checkCover_sound _ r h.2 w pass

/-- The same entailment certificate proves regular-tree entailment. -/
theorem checkEntailment_sound_regular (cert : Entailment n)
    (h : checkEntailment c ϕ x y cert = true) : EntailsReg c ϕ x y :=
  (entailsReg_iff_entails c ϕ x y).mpr (checkEntailment_sound c ϕ x y cert h)

/-- The same entailment certificate proves finite-tree entailment. -/
theorem checkEntailment_sound_finite (cert : Entailment n)
    (h : checkEntailment c ϕ x y cert = true) : EntailsFin c ϕ x y :=
  (entailsFin_iff c ϕ x y).mpr (Or.inr (checkEntailment_sound c ϕ x y cert h))

/-- The same refutation disproves regular-tree entailment. -/
theorem checkRefutation_sound_regular (cert : Refutation n)
    (h : checkRefutation c ϕ x y cert = true) : ¬ EntailsReg c ϕ x y :=
  fun he => checkRefutation_sound c ϕ x y cert h ((entailsReg_iff_entails c ϕ x y).mp he)

end DeciNSSE.Certificates
