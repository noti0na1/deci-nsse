import DeciNSSE.Main
import DeciNSSE.Solver.Search
import DeciNSSE.Solver.Extraction

/-! # A total certifying entailment solver

Search results are checked before they become answers. Exhausted fuel, or a
candidate certificate that fails its check, falls back to the complete decider.
Refutations include regular countermodels whenever requested.
All checks use the packed checkers of `Checker.PackedCheck`, and the fallback
uses the bounded search from `UpperBound`, retaining the first passing word.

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
      (checked : Checker.checkEntailmentPacked c ϕ x y certificate = true)
  /-- The complete decision procedure proved that the entailment holds. -/
  | complete (proof : Entails c ϕ x y)
  /-- A refutation accepted by the checker, with a regular countermodel if one was
  requested. -/
  | refuted (certificate : Refutation n)
      (checked : Checker.checkRefutationPacked c ϕ x y certificate = true)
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
    exact iff_of_true rfl (Checker.checkEntailmentPacked_sound c ϕ x y cert h)
  | complete h => exact iff_of_true rfl h
  | refuted cert h _ =>
    exact iff_of_false (by simp [Result.answer]) (refutesB_correct
      ((Checker.checkRefutationPacked_eq_refutesB c ϕ x y cert).symm.trans h))

namespace Solver

/-- The reachable regular countermodel of an accepted refutation. -/
def countermodel (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (cert : Refutation n) (h : Checker.checkRefutationPacked c ϕ x y cert = true) :
    Countermodel c ϕ x y :=
  let model := extractReachable c ϕ x y cert.side cert.word
  have hu : Unsafe c ϕ x y cert.side cert.word :=
    (refutesB_iff_unsafe c ϕ x y cert.side cert.word).mp
      ((Checker.checkRefutationPacked_eq_refutesB c ϕ x y cert).symm.trans h)
  have hm (z : Var k) :
      (model z).unfold = (extractRegular c ϕ x y cert.side cert.word z).unfold :=
    extractReachable_unfold c ϕ x y cert.side cert.word z
  ⟨model, by simpa only [Function.comp_def, hm] using extractRegular_of_unsafe hu⟩

/-- Package an accepted refutation certificate as a `Result`, building its countermodel
only when `withModel` is `true`. -/
def refuted (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (cert : Refutation n) (h : Checker.checkRefutationPacked c ϕ x y cert = true)
    (fallback withModel : Bool) : Result c ϕ x y :=
  ⟨.refuted cert h (if withModel then some (countermodel c ϕ x y cert h) else none), fallback⟩

/-- Complete search after the heuristic budget runs out. The two tests
share the same signed matrices. Prune only when both sides are blocked. -/
def fallback (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (withModel : Bool) : Result c ϕ x y :=
  if hs : Checker.packedSatB c ϕ = true then
    let paths := Checker.bothPaths c ϕ x y
    let test := fun w => Checker.checkPathPacked paths.1 w || Checker.checkPathPacked paths.2 w
    let blocked := fun w => paths.1.blocked (paths.1.eval w) && paths.2.blocked (paths.2.eval w)
    match h : UpperBound.search test blocked (UpperBound.bound k) [[]] with
    | some w =>
      have pass := UpperBound.search_sound test blocked h
      if hl : Checker.checkPathPacked paths.1 w then
        refuted c ϕ x y ⟨.left, w⟩ (by
          rw [Checker.checkRefutationPacked, Bool.and_eq_true]
          exact ⟨hs, hl⟩) true withModel
      else
        have hr := (Bool.or_eq_true _ _).mp pass |>.resolve_left hl
        refuted c ϕ x y ⟨.right, w⟩ (by
          rw [Checker.checkRefutationPacked, Bool.and_eq_true]
          exact ⟨hs, hr⟩) true withModel
    | none =>
      have live : ∀ u v, test (u ++ v) = true → blocked u = false := by
        intro u v hit
        rcases (Bool.or_eq_true ..).mp hit with l | r
        · simp [blocked, ((Checker.checkPathPacked_iff ..).mp l).live (List.prefix_append u v)]
        · simp [blocked, ((Checker.checkPathPacked_iff ..).mp r).live (List.prefix_append u v)]
      have he : Entails c ϕ x y := by
        by_contra hn
        obtain ⟨_, θ, w, hw, hl⟩ := UpperBound.not_entails_iff_bounded.mp hn
        have pass : test ([] ++ w) = true := by
          simp only [test, paths, List.nil_append, Checker.bothPaths_eq, Bool.or_eq_true,
            Checker.checkPathPacked_iff, Checker.sidePath_iff]
          cases θ <;> simp [hw]
        have hit := (UpperBound.search_iff test blocked live _ [[]]).mpr
          ⟨[], by simp, w, pass, hl⟩
        simp [h] at hit
      ⟨.complete he, true⟩
  else
    ⟨.entailed .unsat (by simp [Checker.checkEntailmentPacked, hs]), true⟩

end Solver

/-- Run a bounded certificate search, then use the complete decision procedure.
Countermodels of negative answers are built only if `withModel`. -/
def solveWithFuel (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (fuel : ℕ) (window : ℕ := 0) (withModel : Bool := true) : Result c ϕ x y :=
  if h : Checker.checkEntailmentPacked c ϕ x y .unsat = true then
    ⟨.entailed .unsat h, false⟩
  else
    match Solver.Search.search c ϕ x y fuel window with
    | some (.entailment cert) =>
      if hc : Checker.checkEntailmentPacked c ϕ x y cert = true then
        ⟨.entailed cert hc, false⟩
      else Solver.fallback c ϕ x y withModel
    | some (.refutation cert) =>
      if hc : Checker.checkRefutationPacked c ϕ x y cert = true then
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
