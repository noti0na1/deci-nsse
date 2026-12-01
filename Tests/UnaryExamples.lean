import DeciNSSE.Complexity.Unary
import Mathlib.Data.Fin.VecNotation

/-! # Checks of the arity-one deciders

Kernel evaluation of the arity-one deciders on two variables.
-/

namespace DeciNSSE.Complexity.Unary

private def lowerUpper : ConstraintSystem 1 2 := [.leF 0 ![0], .fLe ![1] 1]
private def lowerLower : ConstraintSystem 1 2 := [.leF 0 ![0], .leF 1 ![1]]
private def crossed : ConstraintSystem 1 2 := [.leF 0 ![1], .leF 1 ![0]]
private def covariant : Fin 1 → Bool := fun _ => false
private def contravariant : Fin 1 → Bool := fun _ => true

example : SatisfiableFin covariant lowerUpper :=
  (satFinB_iff _ _).mp (by decide +kernel)

example : SatisfiableFin covariant lowerLower :=
  (satFinB_iff _ _).mp (by decide +kernel)

example : Entails covariant lowerUpper 0 1 :=
  (decideEntailsUnary_correct _ _ _ _).mp (by decide +kernel)

example : EntailsReg covariant lowerUpper 0 1 :=
  (decideEntailsRegUnary_correct _ _ _ _).mp (by decide +kernel)

example : EntailsFin covariant lowerUpper 0 1 :=
  (decideEntailsFinUnary_correct _ _ _ _).mp (by decide +kernel)

example : ¬ Entails covariant lowerLower 0 1 :=
  fun h => absurd ((decideEntailsUnary_correct _ _ _ _).mpr h) (by decide +kernel)

example : ¬ EntailsReg covariant lowerLower 0 1 :=
  fun h => absurd ((decideEntailsRegUnary_correct _ _ _ _).mpr h) (by decide +kernel)

example : ¬ EntailsFin covariant lowerLower 0 1 :=
  fun h => absurd ((decideEntailsFinUnary_correct _ _ _ _).mpr h) (by decide +kernel)

example : SatisfiableFin contravariant lowerUpper :=
  (satFinB_iff _ _).mp (by decide +kernel)

example : Entails contravariant lowerUpper 0 1 :=
  (decideEntailsUnary_correct _ _ _ _).mp (by decide +kernel)

example : ¬ Entails contravariant crossed 0 1 :=
  fun h => absurd ((decideEntailsUnary_correct _ _ _ _).mpr h) (by decide +kernel)

end DeciNSSE.Complexity.Unary
