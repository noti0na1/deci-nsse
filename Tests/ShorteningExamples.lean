import DeciNSSE.Main
import Mathlib.Data.Fin.VecNotation

/-! # Checks on block shortening and bounded decisions

The block examples test what happens to a hole when blocks are shortened independently
or loop erasure tests only the initial core. The decision examples reach the empty-word,
empty-alphabet, or unsatisfiability branches before enumerating words.
-/

namespace DeciNSSE.UpperBound.Examples

open Hierarchy
open scoped List

private def holeB {α Q : Type*} [DecidableEq α] (D : TransitionReader α Q)
    [DecidableRel D.admitted] [DecidableRel D.terminalAdmitted]
    [∀ q a, Decidable (D.finalRejected q a)] (w : List α) : Bool :=
  let cuts := List.range (w.length + 1)
  let last := D.cutLabel w w.length
  (match last with | none => false | some (c, a) => decide (D.finalRejected c a)) &&
    cuts.all (fun s => decide (s < w.length → ¬ D.terminalAdmitted (D.cutLabel w s) last)) &&
    cuts.all (fun s => cuts.all (fun e =>
      decide (s < e → e < w.length → w.drop e <+: w.drop s →
        ¬ D.admitted (D.cutLabel w s) (D.cutLabel w e))))

/-- Sanity check: the executable predicate `holeB` agrees with `TransitionReader.IsHole`. -/
private theorem holeB_iff {α Q : Type*} [DecidableEq α] (D : TransitionReader α Q)
    [DecidableRel D.admitted] [DecidableRel D.terminalAdmitted]
    [∀ q a, Decidable (D.finalRejected q a)] (w : List α) :
    holeB D w = true ↔ D.IsHole w := by
  unfold holeB TransitionReader.IsHole
  cases he : D.cutLabel w w.length with
  | none => simp
  | some p =>
    rcases p with ⟨q, a⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq, Prod.mk.injEq,
      List.all_eq_true, List.mem_range, IsComparison]
    grind

private def pinLast {Q : Type} [DecidableEq Q] (D : TransitionReader Nat Q)
    (entries : List Q) (w : List Nat) : List Nat :=
  let seen := w.dropLast.foldl (fun (stack : List (List Q × List Nat)) a =>
    let (before, word) := stack.getLastD (entries, [])
    let after := before.map (fun q => D.step q a)
    let i := stack.findIdx (fun p => p.1 == after)
    if i < stack.length then stack.take (i + 1) else stack ++ [(after, word ++ [a])])
    [(entries, [])]
  (seen.getLastD (entries, [])).2 ++ w.getLast?.toList

private def independent {Q : Type} (start : Q) (testLetter : Nat)
    (step : Q → Nat → Q) : TransitionReader Nat Q where
  start := start
  step := step
  admitted l r := l = none ∧ r = some (start, testLetter)
  terminalAdmitted _ _ := False
  finalRejected _ _ := True

private def compareBlocks {Q : Type} [DecidableEq Q] (start : Q) (entries : List Q)
    (testLetter : Nat) (step : Q → Nat → Q)
    (blocks : List (List Nat)) : List (List Nat) × Bool × Bool :=
  let D := independent start testLetter step
  letI : DecidableRel D.admitted := fun l r =>
    inferInstanceAs (Decidable (l = none ∧ r = some (start, testLetter)))
  letI : DecidableRel D.terminalAdmitted := fun _ _ => isFalse id
  letI : ∀ c a, Decidable (D.finalRejected c a) := fun _ _ => isTrue trivial
  let image := blocks.map (pinLast D entries)
  (image, holeB D (expand 2 blocks), holeB D (expand 2 image))

-- Independent erasure can identify two block names.
#guard compareBlocks () [()] 2 (fun _ _ => ()) [[0, 1], [1, 1]] == ([[1], [1]], true, false)

-- Even distinct shortened names can acquire an interior admission.
#guard compareBlocks false [false, true] 0 (fun q a => q && a == 2) [[0], [0, 1, 0]] ==
  ([[0], [0, 0]], true, false)

private def targetMonitor : TransitionReader Nat Bool where
  start := false
  step q a := if a = 0 then false else q
  admitted _ _ := False
  terminalAdmitted _ _ := False
  finalRejected q _ := q = false

private def targetAtOne (x : List Nat) : Bool :=
  letI : Decidable (derivedFinalRejected targetMonitor 2 (some true) x) :=
    decidable_of_iff (exitCore targetMonitor 2 (some true) x = false)
      (by simp [derivedFinalRejected, targetMonitor])
  decide (derivedFinalRejected targetMonitor 2 (some true) x)

private def singleEntry : List Nat × List Nat × Bool × Bool × Bool :=
  let x := [0, 1]
  let y := pinLast targetMonitor [false] x
  let z := pinLast targetMonitor [false, true] x
  (y, z, targetAtOne x, targetAtOne y, targetAtOne z)

#guard singleEntry == ([1], [0, 1], true, false, true)

private def answers {n k : ℕ} (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) :
    Bool × Bool × Bool :=
  (@decide _ (decideEntails c ϕ x y), @decide _ (decideEntailsReg c ϕ x y),
    @decide _ (decideEntailsFin c ϕ x y))

-- At arity zero the empty address suffices for either answer.
#guard answers (n := 0) (fun _ => false) [] (0 : Var 2) 1 == (false, false, false)
#guard answers (n := 0) (fun _ => false) [] (0 : Var 1) 0 == (true, true, true)

private def covariant : Fin 2 → Bool := fun _ => false

-- The empty system has a hole at the empty address for a query on distinct roots.
#guard answers covariant [] (0 : Var 2) 1 == (false, false, false)
#guard sideSearch covariant [] (0 : Var 2) 1 .left

-- Assigning both extreme leaves to one root makes every query vacuous.
private def conflict : ConstraintSystem 2 1 := [.eqBot 0, .eqTop 0]

#guard answers covariant conflict 0 0 == (true, true, true)

-- A root equal to its own binary constructor has no finite solution.
private def cycle : ConstraintSystem 2 1 := [.leF 0 ![0, 0], .fLe ![0, 0] 0]

#guard @decide _ (decideEntailsFin covariant cycle 0 0)

end DeciNSSE.UpperBound.Examples
