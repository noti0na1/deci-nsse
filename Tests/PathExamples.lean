import DeciNSSE.Main
import DeciNSSE.Instances
import DeciNSSE.Checker.PackedCheck

/-! # Path certificates and packed checks -/

namespace DeciNSSE.UpperBound.Examples

/-- The practical test checks exactly the same paths, even before the SAT guard. -/
example {n k : ℕ} (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (θ : Side) (w : Word n) :
    Checker.checkPathPacked (Checker.sidePath c ϕ x y θ) w = sideB c ϕ x y θ w :=
  Bool.eq_iff_iff.mpr ((Checker.checkPathPacked_iff ..).trans (Checker.sidePath_iff ..))

private def upper : ConstraintSystem 2 2 := [.leF 0 ![1, 1]]
private def lower : ConstraintSystem 2 2 := [.fLe ![0, 0] 1]

-- Removing the first letter gives a prefix of 00, but not of 01.
#guard !sideB productVariance upper 0 1 .left [0, 0]
#guard sideB productVariance upper 0 1 .left [0, 1]
#guard !sideB productVariance lower 0 1 .right [0, 0]
#guard sideB productVariance lower 0 1 .right [0, 1]

-- Following the negative child exposes a conflict with the opposite copy of x.
private def self : ConstraintSystem 2 2 := [.leF 0 ![0, 0]]
#guard !sideB arrowVariance self 0 1 .left [0]
#guard sideB arrowVariance self 0 1 .left [0, 1]

-- The regular solution of x = f(x) gives a countermodel. No finite solution exists.
private def cycle : ConstraintSystem 1 2 := [.leF 0 ![0], .fLe ![0] 0]
private def co : Fin 1 → Bool := fun _ => false
#guard !@decide _ (decideEntails co cycle 0 1)
#guard !@decide _ (decideEntailsReg co cycle 0 1)
#guard @decide _ (decideEntailsFin co cycle 0 1)

-- Contradictory constants discharge the query, and arity zero has only the empty path.
private def clash : ConstraintSystem 2 2 := [.eqTop 0, .eqBot 0]
#guard @decide _ (decideEntails arrowVariance clash 0 1)
#guard @decide _ (decideEntails (n := 0) (fun _ => false) (k := 1) [] 0 0)

end DeciNSSE.UpperBound.Examples
