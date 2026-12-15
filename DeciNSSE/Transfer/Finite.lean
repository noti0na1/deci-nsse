import DeciNSSE.Constraints.RankedExtension
import DeciNSSE.Satisfiability.Variance
import DeciNSSE.Transfer.Regular

/-! # Finite countermodel transfer

When a system has a finite solution, every countermodel can be replaced by a
finite one. A finite solution excludes cycle clashes in the signed translation,
and the ranked four-spine extension adds none (`Ranked.Extension.cycle_reflect`).
The least shapes of the extension therefore have bounded depth, and so does the
variance shape. The regular countermodel of an unsafe word thus has bounded
depth, and its truncation at the depth bound is a finite countermodel.

## Main declarations

- `FiniteTransfer.countermodel`, `FiniteTransfer.countermodel_toTree`,
  `FiniteTransfer.countermodel_spec`: the truncated regular countermodel, equal to the
  regular one under finite satisfiability, and a countermodel at an unsafe word.
-/

namespace DeciNSSE

namespace FiniteTransfer

open Spine SignDuality

variable {n k : ℕ} {c : Fin n → Bool} {ϕ : ConstraintSystem n k} {x y : Var k} {θ : Side}
  {w : List (Fin n)}

/-- Under finite satisfiability, the regular countermodel has bounded depth. -/
theorem countermodel_depth (hs : SatisfiableFin c ϕ) (z : Var k) (π : List (Fin n))
    (hπ : ((RegularTransfer.countermodel c ϕ x y θ w z).unfold.fn π).isSome) :
    π.length ≤ (2 * (k + (2 * w.length + 2))) ^ 2 + 1 := by
  let q := sideQuery x y θ
  have hcy : ¬ CycleClash (fourSpineExtension c ϕ q.1 q.2 w) := by
    rintro ⟨π, a, b, hn, hl, hd, hu⟩
    obtain ⟨u, v, hl', hd', hu'⟩ :=
      (extension_ranked c _ _ w ϕ).cycle_reflect hn hl hd hu
    exact (satFin_iff.mp ((satFin_iff_signed c ϕ).mp hs)).2 ⟨π, u, v, hn, hl', hd', hu'⟩
  rw [show (RegularTransfer.countermodel c ϕ x y θ w z).unfold = _ from
    congrFun (RegularTransfer.unfold_countermodel c ϕ x y θ w) z] at hπ
  simpa only [Nat.pow_two] using varianceShape_depth (leastShape_depth hcy) _ π hπ

/-- The finite countermodel at the word `w` on side `θ`: the regular countermodel,
truncated at the depth bound of its four-spine extension. -/
def countermodel (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) (θ : Side)
    (w : List (Fin n)) (z : Var k) : FiniteTree n :=
  FiniteTree.ofTree ((2 * (k + (2 * w.length + 2))) ^ 2 + 1)
    (RegularTransfer.countermodel c ϕ x y θ w z).unfold

/-- Under finite satisfiability, truncation preserves the regular countermodel. -/
theorem countermodel_toTree (hs : SatisfiableFin c ϕ) (z : Var k) :
    (countermodel c ϕ x y θ w z).toTree =
      (RegularTransfer.countermodel c ϕ x y θ w z).unfold :=
  FiniteTree.toTree_ofTree (countermodel_depth hs z)

/-- On a finitely satisfiable system, the finite assignment `countermodel c ϕ x y θ w`
of an unsafe word solves the system and fails the query. -/
theorem countermodel_spec (hs : SatisfiableFin c ϕ) (hu : Unsafe c ϕ x y θ w) :
    Sat c (FiniteTree.toTree ∘ countermodel c ϕ x y θ w) ϕ ∧
      ¬ Tree.Le c (countermodel c ϕ x y θ w x).toTree (countermodel c ϕ x y θ w y).toTree := by
  have he (z : Var k) := countermodel_toTree (x := x) (y := y) (θ := θ) (w := w) hs z
  obtain ⟨hsol, hbad⟩ := RegularTransfer.countermodel_not_le hu
  refine ⟨?_, ?_⟩
  · simpa only [Function.comp_def, he] using hsol
  · rwa [he, he]

end FiniteTransfer

end DeciNSSE
