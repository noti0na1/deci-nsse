import DeciNSSE.Shortening.Side

/-! # Decidability of non-structural subtype entailment

Entailment for one constructor of any finite arity and variance is decidable
over arbitrary, regular and finite trees. Satisfiability and two singly
exponential bounded hole searches (`Shortening.sideBound k`) decide
unrestricted entailment; transfer gives the other two domains.
Importing this module is enough for the three decision procedures.

The deciders are `@[instance_reducible] def`s rather than instances because the
arity-one special case also supplies a decider and instance search should not
choose one silently; the attribute gives them the reducibility of an instance
where they are installed with `letI` or passed to `@decide`.

## Main declarations

- `decideEntails`, `decideEntailsReg`, `decideEntailsFin`: entailment over arbitrary,
  regular and finite trees, for every arity and variance.
- `decideEntails_correct`, `decideEntailsReg_correct`, `decideEntailsFin_correct`: each
  decision returns true exactly when the entailment holds.
- `decideEntails_eq`, `decideEntailsReg_eq`, `decideEntailsFin_eq`: Boolean
  expansions in terms of `satB`, `satFinB`, and `Shortening.sideSearchExp`.
-/

namespace DeciNSSE

variable {n k : ℕ} (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)

/-- Decide entailment over arbitrary trees for the given variance by testing
satisfiability and searching side holes up to `Shortening.sideBound k`. -/
@[instance_reducible] def decideEntails : Decidable (Entails c ϕ x y) :=
  LabelReader.decideEntailsWith (Shortening.decideSideHolesExp c ϕ x y)

/-- Decide entailment over regular trees for the given variance. -/
@[instance_reducible] def decideEntailsReg : Decidable (EntailsReg c ϕ x y) :=
  LabelReader.decideEntailsRegWith (Shortening.decideSideHolesExp c ϕ x y)

/-- Decide entailment over finite trees for the given variance. -/
@[instance_reducible] def decideEntailsFin : Decidable (EntailsFin c ϕ x y) :=
  LabelReader.decideEntailsFinWith (Shortening.decideSideHolesExp c ϕ x y)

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

/-- Express `decideEntails` as a Boolean combination of `satB` and the two bounded side
searches `Shortening.sideSearchExp`. -/
theorem decideEntails_eq :
    @decide _ (decideEntails c ϕ x y) =
      (!satB c ϕ || !(Shortening.sideSearchExp c ϕ x y .left ||
        Shortening.sideSearchExp c ϕ x y .right)) :=
  Bool.eq_iff_iff.mpr (by
    rw [decideEntails_correct, LabelReader.entails_iff_sideHoles]
    simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, not_or,
      Shortening.sideSearchExp_correct])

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
    rw [decideEntailsFin_correct, LabelReader.entailsFin_iff_satFinB]
    simp only [Bool.or_eq_true, Bool.not_eq_true', decideEntails_correct])

end DeciNSSE
