import DeciNSSE.Spine.Witness
import DeciNSSE.Constraints.Safety
import DeciNSSE.Satisfiability.ShapeGraph

/-! # Executable regular countermodels

The upper bound establishes existence. To compute a graph for a supplied
witness, extend the constraints along that word and read the variance shape
of the original variables. `Solver.extractReachable` compacts this graph.
-/

namespace DeciNSSE.RegularTransfer

variable {n k : ℕ}

open Spine SignDuality

/-- The regular countermodel at the word `w` on side `θ`: the variance graphs of the
variance extension of the query of that side, read at the old variables. -/
def countermodel (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) (θ : Side)
    (w : List (Fin n)) (z : Var k) : TreeGraph n :=
  varianceGraph c (shapeGraph (fourSpineExtension c ϕ (sideQuery x y θ).1 (sideQuery x y θ).2 w))
    (Fin.castAdd _ z)

/-- The regular countermodel unfolds to the variance shape of the variance extension. -/
theorem unfold_countermodel (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) (θ : Side)
    (w : List (Fin n)) :
    TreeGraph.unfold ∘ countermodel c ϕ x y θ w = varianceShape c
      (twoSpineExtension c ϕ (sideQuery x y θ).1 (sideQuery x y θ).2 w) ∘
        Fin.castAdd _ :=
  funext fun z => unfold_varianceGraph c (unfold_shapeGraph _) (Fin.castAdd _ z)

/-- If `w` is unsafe on side `θ`, the regular assignment `countermodel c ϕ x y θ w`
solves the system and fails the query at `w`: there `w` reaches a polarized top in `x`
but not in `y`, or a polarized bottom in `y` but not in `x`. -/
theorem countermodel_spec {c : Fin n → Bool} {ϕ : ConstraintSystem n k} {x y : Var k} {θ : Side}
    {w : List (Fin n)} (hu : Unsafe c ϕ x y θ w) :
    Sat c (TreeGraph.unfold ∘ countermodel c ϕ x y θ w) ϕ ∧
      ¬ ((prefTop c w (countermodel c ϕ x y θ w x).unfold →
          prefTop c w (countermodel c ϕ x y θ w y).unfold) ∧
        (prefBot c w (countermodel c ϕ x y θ w y).unfold →
          prefBot c w (countermodel c ϕ x y θ w x).unfold)) := by
  have free := witness_iff_not_labelClash.mp ((unsafe_iff_separates θ).mp hu)
  have result := witness_of_sat (varianceShape_sat free)
  rw [← unfold_countermodel] at result
  exact ⟨result.1, Separates.not_safeAt (θ := θ) result.2⟩

/-- If `w` is unsafe on side `θ`, the regular assignment `countermodel c ϕ x y θ w`
solves the system and fails the query. -/
theorem countermodel_not_le {c : Fin n → Bool} {ϕ : ConstraintSystem n k} {x y : Var k} {θ : Side}
    {w : List (Fin n)} (hu : Unsafe c ϕ x y θ w) :
    Sat c (TreeGraph.unfold ∘ countermodel c ϕ x y θ w) ϕ ∧
      ¬ Tree.Le c (countermodel c ϕ x y θ w x).unfold (countermodel c ϕ x y θ w y).unfold :=
  ⟨(countermodel_spec hu).1,
    fun hle => (countermodel_spec hu).2 ((treeLe_iff_safe c _ _).mp hle w)⟩

end DeciNSSE.RegularTransfer
