import DeciNSSE.Main
import DeciNSSE.Solver.Checked
import DeciNSSE.Solver.Search
import DeciNSSE.Solver.Extraction
import Mathlib.Data.Nat.Find

/-! # A total certifying entailment solver

Search results are checked before they become answers. Exhausted fuel, or a
candidate certificate that fails its check, falls back to the complete decider.
Refutations include regular countermodels whenever requested.
All checks use the packed checkers of `Solver.Checked`, and the fallback evaluates
the singly exponential decider `decideEntails`.

## Main declarations

- `Countermodel`, `SolverEvidence`, `Result`: the answers of the solver and their evidence.
- `Result.answer`, `Result.correct`: every result certifies its Boolean answer.
- `Solver.countermodel`: the reachable regular countermodel of an accepted refutation.
- `Solver.fallback`: the complete decider, as a result.
- `solveWithFuel`, `solve`: the solver, with the correctness theorems
  `solveWithFuel_correct` and `solve_correct`.
-/

namespace DeciNSSE
open Certificates
variable {n k : ℕ}

/-- A regular assignment whose unfolding satisfies `ϕ` and violates `x ≤ y`. -/
structure Countermodel (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) where
  /-- A finite rooted graph for each variable. -/
  graphs : Var k → TreeGraph n
  /-- The unfolded graphs satisfy `ϕ` and violate `x ≤ y`. -/
  correct : Sat c (TreeGraph.unfold ∘ graphs) ϕ ∧
    ¬ Tree.Le c (graphs x).unfold (graphs y).unfold

/-- Evidence for an answer, including the complete-decision fallback. -/
inductive SolverEvidence (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) where
  /-- An entailment certificate accepted by the checker. -/
  | entailed (certificate : Entailment n)
      (checked : Solver.Checked.checkEntailmentPacked c ϕ x y certificate = true)
  /-- The complete decision procedure proved that the entailment holds. -/
  | complete (proof : Entails c ϕ x y)
  /-- A refutation accepted by the checker, with a regular countermodel if one was
  requested. -/
  | refuted (certificate : Refutation n)
      (checked : Solver.Checked.checkRefutationPacked c ϕ x y certificate = true)
      (model : Option (Countermodel c ϕ x y))

/-- An answer retains its evidence and records whether the solver used the
complete-decision fallback. -/
structure Result (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) where
  /-- The evidence that certifies the answer. -/
  evidence : SolverEvidence c ϕ x y
  /-- Whether the solver used the complete-decision fallback. -/
  usedFallback : Bool

/-- The Boolean answer certified by the evidence. -/
def Result.answer {c : Fin n → Bool} {ϕ : ConstraintSystem n k} {x y : Var k}
    (r : Result c ϕ x y) : Bool :=
  match r.evidence with
  | .entailed .. | .complete .. => true
  | .refuted .. => false

/-- Every result certifies its Boolean answer over arbitrary trees. -/
theorem Result.correct {c : Fin n → Bool} {ϕ : ConstraintSystem n k} {x y : Var k}
    (r : Result c ϕ x y) : r.answer = true ↔ Entails c ϕ x y := by
  rcases r with ⟨e, fallback⟩
  cases e with
  | entailed cert h =>
    exact iff_of_true rfl (Solver.Checked.checkEntailmentPacked_sound c ϕ x y cert h)
  | complete h => exact iff_of_true rfl h
  | refuted cert h _ =>
    exact iff_of_false (by simp [Result.answer]) (refutesB_correct
      ((Solver.Checked.checkRefutationPacked_eq_refutesB c ϕ x y cert).symm.trans h))

namespace Solver

/-- The reachable regular countermodel of an accepted refutation. -/
def countermodel (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (cert : Refutation n) (h : Checked.checkRefutationPacked c ϕ x y cert = true) :
    Countermodel c ϕ x y :=
  let model := extractReachable c ϕ x y cert.side cert.word
  have hu : Unsafe c ϕ x y cert.side cert.word :=
    (refutesB_iff_unsafe c ϕ x y cert.side cert.word).mp
      ((Checked.checkRefutationPacked_eq_refutesB c ϕ x y cert).symm.trans h)
  have hm (z : Var k) :
      (model z).unfold = (extractRegular c ϕ x y cert.side cert.word z).unfold :=
    extractReachable_unfold c ϕ x y cert.side cert.word z
  ⟨model, by simpa only [Function.comp_def, hm] using extractRegular_of_unsafe hu⟩

/-- Package an accepted refutation certificate as a `Result`, building its countermodel
only when `withModel` is `true`. -/
def refuted (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (cert : Refutation n) (h : Checked.checkRefutationPacked c ϕ x y cert = true)
    (fallback withModel : Bool) : Result c ϕ x y :=
  ⟨.refuted cert h (if withModel then some (countermodel c ϕ x y cert h) else none), fallback⟩

/-- All words of exact length `ℓ` over `Fin n`. -/
private def wordsOfLength (n : ℕ) : ℕ → List (List (Fin n))
  | 0 => [[]]
  | ℓ + 1 => (wordsOfLength n ℓ).flatMap fun w => (List.finRange n).map fun a => a :: w

private theorem mem_wordsOfLength {n ℓ : ℕ} {w : List (Fin n)} :
    w ∈ wordsOfLength n ℓ ↔ w.length = ℓ := by
  induction ℓ generalizing w with
  | zero => simp [wordsOfLength]
  | succ ℓ ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons a w =>
      simp only [wordsOfLength, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and,
        List.cons.injEq, List.length_cons, Nat.add_right_cancel_iff]
      constructor
      · rintro ⟨w', hw', a', rfl, rfl⟩; exact ih.mp hw'
      · intro h; exact ⟨w, ih.mpr h, a, rfl, rfl⟩

/-- Search words of exact length `ℓ` on both sides for a verified refutation. -/
private def findRefutationOfLength (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (ℓ : ℕ) : Option (Refutation n) :=
  ((wordsOfLength n ℓ).flatMap fun w => [⟨.left, w⟩, ⟨.right, w⟩]).find?
    fun cert => Checked.checkRefutationPacked c ϕ x y cert

/-- Given `¬ Entails c ϕ x y`, search by increasing word length for a verified refutation. -/
def completeRefutation (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (h : ¬ Entails c ϕ x y) :
    {cert : Refutation n // Checked.checkRefutationPacked c ϕ x y cert = true} :=
  have hex : ∃ ℓ, (findRefutationOfLength c ϕ x y ℓ).isSome = true := by
    obtain ⟨θ, w, hw⟩ := (not_entails_iff_refutesB c ϕ x y).mp h
    have hc : Checked.checkRefutationPacked c ϕ x y ⟨θ, w⟩ = true := by
      rw [Checked.checkRefutationPacked_eq_refutesB]; exact hw
    refine ⟨w.length, ?_⟩
    rw [Option.isSome_iff_exists]
    cases hfind : findRefutationOfLength c ϕ x y w.length with
    | some cert => exact ⟨cert, rfl⟩
    | none =>
      have hnone := List.find?_eq_none.mp hfind ⟨θ, w⟩ (by
        rw [List.mem_flatMap]
        exact ⟨w, mem_wordsOfLength.mpr rfl, by cases θ <;> simp⟩)
      exact absurd hc hnone
  let ℓ := Nat.find hex
  have hsome : (findRefutationOfLength c ϕ x y ℓ).isSome = true := Nat.find_spec hex
  let cert := (findRefutationOfLength c ϕ x y ℓ).get hsome
  ⟨cert, List.find?_some (Option.some_get hsome).symm⟩

/-- The complete decider settles every remaining query. -/
def fallback (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (withModel : Bool) : Result c ϕ x y :=
  match decideEntails c ϕ x y with
  | isTrue h => ⟨.complete h, true⟩
  | isFalse h =>
    let cert := completeRefutation c ϕ x y h
    refuted c ϕ x y cert.val cert.property true withModel

end Solver

/-- Run a bounded certificate search, then use the complete decision procedure.
Countermodels of negative answers are built only if `withModel`. -/
def solveWithFuel (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (fuel : ℕ) (window : ℕ := 0) (withModel : Bool := true) : Result c ϕ x y :=
  if h : Solver.Checked.checkEntailmentPacked c ϕ x y .unsat = true then
    ⟨.entailed .unsat h, false⟩
  else
    match Solver.Search.search c ϕ x y fuel window with
    | some (.entailment cert) =>
      if hc : Solver.Checked.checkEntailmentPacked c ϕ x y cert = true then
        ⟨.entailed cert hc, false⟩
      else Solver.fallback c ϕ x y withModel
    | some (.refutation cert) =>
      if hc : Solver.Checked.checkRefutationPacked c ϕ x y cert = true then
        Solver.refuted c ϕ x y cert hc false withModel
      else Solver.fallback c ϕ x y withModel
    | none => Solver.fallback c ϕ x y withModel

/-- Solve with a default budget of one hundred thousand search turns. -/
def solve (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) : Result c ϕ x y :=
  solveWithFuel c ϕ x y 100000

/-- Every returned answer is correct, independently of search fuel. -/
theorem solveWithFuel_correct (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (fuel window : ℕ) (withModel : Bool) :
    (solveWithFuel c ϕ x y fuel window withModel).answer = true ↔ Entails c ϕ x y :=
  Result.correct _

/-- The executable solver decides entailment over arbitrary trees. -/
theorem solve_correct (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) :
    (solve c ϕ x y).answer = true ↔ Entails c ϕ x y := Result.correct _

end DeciNSSE
