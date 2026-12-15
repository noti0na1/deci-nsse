import DeciNSSE.UpperBound.Decision
import DeciNSSE.Transfer.Finite

/-! # Computable countermodel extraction

A side and a word determine a regular assignment. Satisfiability and the
path check certify that it refutes the query. Under finite satisfiability, bounded
truncation of the same assignment gives a finite countermodel.

## Main declarations

- `extractRegular`, `extractRegular_of_unsafe`, `extractRegular_spec`: the regular
  countermodel of an unsafe word, or of a passing side and word.
- `extractFinite`, `extractFinite_of_unsafe`, `extractFinite_spec`: the finite
  countermodel under finite satisfiability.
-/

namespace DeciNSSE

variable {n k : ℕ}

/-- The regular assignment determined by a side and a word. -/
def extractRegular (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (θ : Side) (w : List (Fin n)) : Var k → TreeGraph n :=
  RegularTransfer.countermodel c ϕ x y θ w

/-- An unsafe word makes the extracted regular assignment a countermodel. -/
theorem extractRegular_of_unsafe {c : Fin n → Bool} {ϕ : ConstraintSystem n k}
    {x y : Var k} {θ : Side} {w : List (Fin n)} (hu : Unsafe c ϕ x y θ w) :
    Sat c (TreeGraph.unfold ∘ extractRegular c ϕ x y θ w) ϕ ∧
      ¬ Tree.Le c (extractRegular c ϕ x y θ w x).unfold
        (extractRegular c ϕ x y θ w y).unfold :=
  RegularTransfer.countermodel_not_le hu

/-- In a satisfiable system, a passing path certifies the regular countermodel. -/
theorem extractRegular_spec {c : Fin n → Bool} {ϕ : ConstraintSystem n k}
    {x y : Var k} {θ : Side} {w : List (Fin n)} (hs : satB c ϕ = true)
    (hw : UpperBound.sideB c ϕ x y θ w = true) :
    Sat c (TreeGraph.unfold ∘ extractRegular c ϕ x y θ w) ϕ ∧
      ¬ Tree.Le c (extractRegular c ϕ x y θ w x).unfold
        (extractRegular c ϕ x y θ w y).unfold :=
  extractRegular_of_unsafe
    ((UpperBound.sideB_iff ((satB_iff c ϕ).mp hs) θ).mp hw)

/-- The finite assignment determined by a side and a word: the regular assignment,
truncated at the depth bound of its four-spine extension. -/
def extractFinite (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (θ : Side) (w : List (Fin n)) (z : Var k) : FiniteTree n :=
  FiniteTransfer.countermodel c ϕ x y θ w z

/-- Under finite satisfiability, truncation preserves the extracted regular trees. -/
theorem extractFinite_toTree {c : Fin n → Bool} {ϕ : ConstraintSystem n k}
    {x y : Var k} {θ : Side} {w : List (Fin n)} (hs : SatisfiableFin c ϕ) (z : Var k) :
    (extractFinite c ϕ x y θ w z).toTree = (extractRegular c ϕ x y θ w z).unfold :=
  FiniteTransfer.countermodel_toTree hs z

/-- An unsafe word in a finitely satisfiable system yields a finite countermodel. -/
theorem extractFinite_of_unsafe {c : Fin n → Bool} {ϕ : ConstraintSystem n k}
    {x y : Var k} {θ : Side} {w : List (Fin n)} (hs : SatisfiableFin c ϕ)
    (hu : Unsafe c ϕ x y θ w) :
    Sat c (FiniteTree.toTree ∘ extractFinite c ϕ x y θ w) ϕ ∧
      ¬ Tree.Le c (extractFinite c ϕ x y θ w x).toTree
        (extractFinite c ϕ x y θ w y).toTree :=
  FiniteTransfer.countermodel_spec hs hu

/-- In a finitely satisfiable system, a passing path certifies the finite
countermodel. -/
theorem extractFinite_spec {c : Fin n → Bool} {ϕ : ConstraintSystem n k}
    {x y : Var k} {θ : Side} {w : List (Fin n)} (hs : SatisfiableFin c ϕ)
    (hw : UpperBound.sideB c ϕ x y θ w = true) :
    Sat c (FiniteTree.toTree ∘ extractFinite c ϕ x y θ w) ϕ ∧
      ¬ Tree.Le c (extractFinite c ϕ x y θ w x).toTree
        (extractFinite c ϕ x y θ w y).toTree := by
  obtain ⟨σ, hσ⟩ := hs
  exact extractFinite_of_unsafe ⟨σ, hσ⟩
    ((UpperBound.sideB_iff ⟨_, hσ⟩ θ).mp hw)

end DeciNSSE
