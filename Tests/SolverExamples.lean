import DeciNSSE.Solver
import Mathlib.Data.Fin.VecNotation

/-! # Executable path search and certificate validation -/

namespace DeciNSSE.Solver.Examples

open Certificates Checker

private def co : Fin 2 → Bool := fun _ => false

-- 00 and 01 end at the same cut. The suffix comparison rules out only 00.
-- A breadth-first pass that merged these histories could miss the witness.
private def upper : ConstraintSystem 2 2 := [.leF 0 ![1, 1]]
private def path := sidePath co upper 0 1 .left

#guard path.eval [0, 0] == path.eval [0, 1]
#guard !checkPathPacked path [0, 0]
#guard checkPathPacked path [0, 1]
#guard !checkRefutationPacked co upper 0 1 ⟨.left, [0, 0]⟩
#guard checkRefutationPacked co upper 0 1 ⟨.left, [0, 1]⟩

-- A constant conflict survives even when the terminal rows are empty.
private def blocked : ConstraintSystem 2 3 := [.leF 0 ![2, 1], .eqBot 2]
#guard !checkPathPacked (sidePath co blocked 0 1 .left) [0, 1]

private def transitive : ConstraintSystem 2 4 := [.leF 0 ![2, 3], .fLe ![2, 3] 1]
private def cover : Cover (Fin 2) := ⟨0, [], [[], [0], [1]]⟩

#guard checkEntailmentPacked co transitive 0 1 (.cover cover cover)
#guard !checkEntailmentPacked co transitive 0 1 (.cover {cover with stateWitnesses := [[]]} cover)
#guard !checkEntailmentPacked co transitive 0 1 (.cover cover {cover with lassos := [⟨[], []⟩]})
#guard !checkEntailmentPacked co [] (0 : Var 2) 1 (.cover cover cover)
#guard !checkEntailmentPacked co transitive 0 1 .unsat

private def answers {k : ℕ} (ϕ : ConstraintSystem 2 k) (x y : Var k) (window : ℕ) :=
  let result := solveWithFuel co ϕ x y 200 window false
  (result.answer, result.usedFallback)

#guard answers transitive 0 1 0 == (true, false)
#guard answers upper 0 1 0 == (false, false)
#guard answers [.eqBot 0, .eqTop 0] (0 : Var 1) 0 2 == (true, false)

-- Both sides have to break the period at the first cut. A search that
-- kept just one representative of each pair of rows would miss 01.
private def both : ConstraintSystem 2 2 := [.leF 0 ![1, 1], .fLe ![0, 0] 1]
#guard answers both 0 1 0 == (false, false)
#guard answers both 0 1 2 == (false, false)

-- Only strings of zeros can survive. After the first zero a conflict
-- persists along the period [0]. Both window sizes must close the cover.
private def periodic : ConstraintSystem 2 5 :=
  [.leF 0 ![1, 3], .fLe ![2, 4] 1, .fLe ![2, 4] 2, .eqBot 3, .eqTop 4]
#guard answers periodic 0 1 0 == (true, false)
#guard answers periodic 0 1 2 == (true, false)

-- The complete search both proves and refutes, even with no heuristic fuel.
#guard (solveWithFuel co transitive 0 1 0 0 false).answer
#guard !(solveWithFuel co both 0 1 0 0 false).answer
#guard (solveWithFuel co both 0 1 0 0 false).usedFallback

end DeciNSSE.Solver.Examples
