import DeciNSSE.Checker.Closure
import DeciNSSE.Satisfiability.BoundSets

/-! # Packed one-letter relations

The path solver advances both signed rows through `upperRows`. Countermodel
extraction also uses `lowerRows` to compute the least shape.
-/

namespace DeciNSSE.Checker

open BitSet

variable {n m : ℕ}

/-- The transpose closure rows. -/
def inverseRows (d : Rows m) : Rows m :=
  table fun y => Fin.foldl m (fun acc x => if (d x)[y.val] then acc ||| singleton x else acc) 0#m

/-- A transposed row holds exactly the sources of a column. -/
@[simp] theorem bit_inverseRows (d : Rows m) (x y : Fin m) :
    (inverseRows d y)[x.val] = true ↔ (d x)[y.val] = true := by
  simp [inverseRows, bit_finFoldl_or]

/-- One-letter upper paths, with closure and pre-bucketed upper steps shared across rows. -/
def upperRows (ψ : ConstraintSystem n m) (d : Rows m) : Table n (Rows m) :=
  table fun i =>
    let step := scatterOr ((upperLits ψ).map fun p => (p.1, d (p.2 i)))
    table fun x => image step (d x)

/-- One-letter lower paths, with transposed closure `di` and pre-bucketed lower steps shared. -/
def lowerRows (ψ : ConstraintSystem n m) (di : Rows m) : Table n (Rows m) :=
  table fun i =>
    let step := scatterOr ((lowerLits ψ).map fun p => (p.2, di (p.1 i)))
    table fun y => image step (di y)

/-- The upper rows of a letter are the one-letter upper path judgments. -/
theorem upperRows_spec (ψ : ConstraintSystem n m) (i : Fin n) (x y : Var m) :
    (upperRows ψ (derivedRows ψ) i x)[y.val] = true ↔
      PathDecision.upper ψ (derivedPairs ψ) [i] x y = true := by
  simp only [upperRows, table_eq, bit_image, bit_scatterOr, List.mem_map, Prod.mk.injEq,
    PathDecision.upper, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, mem_derivedPairs,
    bit_derivedRows]
  constructor
  · rintro ⟨v, hxv, _, ⟨p, hp, rfl, rfl⟩, hpy⟩
    exact ⟨p, hp, hxv, (bit_derivedRows ψ (p.2 i) y).mp hpy⟩
  · rintro ⟨p, hp, hxv, hpy⟩
    exact ⟨p.1, hxv, derivedRows ψ (p.2 i), ⟨p, hp, rfl, rfl⟩, (bit_derivedRows ψ (p.2 i) y).mpr hpy⟩

/-- The lower rows of a letter are the one-letter lower path judgments. -/
theorem lowerRows_spec (ψ : ConstraintSystem n m) (i : Fin n) (x y : Var m) :
    (lowerRows ψ (inverseRows (derivedRows ψ)) i y)[x.val] = true ↔
      PathDecision.lower ψ (derivedPairs ψ) [i] x y = true := by
  simp only [lowerRows, table_eq, bit_image, bit_scatterOr, List.mem_map, Prod.mk.injEq,
    bit_inverseRows, PathDecision.lower, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    mem_derivedPairs, bit_derivedRows]
  constructor
  · rintro ⟨v, hvy, _, ⟨p, hp, rfl, rfl⟩, hpx⟩
    exact ⟨p, hp, hvy, (bit_derivedRows ψ x (p.1 i)).mp ((bit_inverseRows _ x _).mp hpx)⟩
  · rintro ⟨p, hp, hvy, hpx⟩
    exact ⟨p.2, hvy, inverseRows (derivedRows ψ) (p.1 i), ⟨p, hp, rfl, rfl⟩,
      (bit_inverseRows _ x _).mpr ((bit_derivedRows ψ x (p.1 i)).mpr hpx)⟩

end DeciNSSE.Checker
