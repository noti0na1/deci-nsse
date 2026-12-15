import DeciNSSE.UpperBound

/-! # Public entailment decisions

All three domains use the same bounded path search. Only the finite domain
requires the stronger satisfiability test. The deciders are explicit so callers
may also choose the specialized unary procedure.
-/

namespace DeciNSSE

open UpperBound

variable {n k : ℕ} (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)

/-- Decide entailment over arbitrary trees using the bounded path criterion. -/
@[instance_reducible] def decideEntails : Decidable (Entails c ϕ x y) :=
  decidable_of_iff (¬ (satB c ϕ = true ∧ hasPath c ϕ x y = true))
    (by rw [hasPath_iff, ← not_entails_iff_bounded, not_not])

/-- Decide entailment over regular trees using the bounded path criterion. -/
@[instance_reducible] def decideEntailsReg : Decidable (EntailsReg c ϕ x y) :=
  decidable_of_iff (¬ (satB c ϕ = true ∧ hasPath c ϕ x y = true))
    (by rw [hasPath_iff, ← not_entailsReg_iff_bounded, not_not])

/-- Decide entailment over finite trees using the bounded path criterion. -/
@[instance_reducible] def decideEntailsFin : Decidable (EntailsFin c ϕ x y) :=
  decidable_of_iff (¬ (satFinB c ϕ = true ∧ hasPath c ϕ x y = true))
    (by rw [hasPath_iff, ← not_entailsFin_iff_bounded, not_not])

/-- The decision returns true exactly when unrestricted entailment holds. -/
theorem decideEntails_correct :
    @decide _ (decideEntails c ϕ x y) = true ↔ Entails c ϕ x y :=
  @decide_eq_true_iff _ (decideEntails c ϕ x y)

/-- The decision returns true exactly when regular-tree entailment holds. -/
theorem decideEntailsReg_correct :
    @decide _ (decideEntailsReg c ϕ x y) = true ↔ EntailsReg c ϕ x y :=
  @decide_eq_true_iff _ (decideEntailsReg c ϕ x y)

/-- The decision returns true exactly when finite-tree entailment holds. -/
theorem decideEntailsFin_correct :
    @decide _ (decideEntailsFin c ϕ x y) = true ↔ EntailsFin c ϕ x y :=
  @decide_eq_true_iff _ (decideEntailsFin c ϕ x y)

/-- Failure requires satisfiability and a passing path on one of the two sides. -/
theorem decideEntails_eq :
    @decide _ (decideEntails c ϕ x y) = (!satB c ϕ || !hasPath c ϕ x y) := by
  apply Bool.eq_iff_iff.mpr
  rw [decideEntails_correct, ← not_iff_not, not_entails_iff_bounded]
  simp [hasPath_iff]

/-- `decideEntailsReg` returns the same Boolean value as `decideEntails`. -/
theorem decideEntailsReg_eq :
    @decide _ (decideEntailsReg c ϕ x y) = @decide _ (decideEntails c ϕ x y) :=
  Bool.eq_iff_iff.mpr (by
    rw [decideEntailsReg_correct, decideEntails_correct, entailsReg_iff_entails])

/-- Express `decideEntailsFin` as `!satFinB c ϕ || decideEntails c ϕ x y`. -/
theorem decideEntailsFin_eq :
    @decide _ (decideEntailsFin c ϕ x y) =
      (!satFinB c ϕ || @decide _ (decideEntails c ϕ x y)) :=
  Bool.eq_iff_iff.mpr (by
    rw [decideEntailsFin_correct, entailsFin_iff]
    simp only [Bool.or_eq_true, Bool.not_eq_true', satFinB_eq_false_iff, decideEntails_correct])

end DeciNSSE
