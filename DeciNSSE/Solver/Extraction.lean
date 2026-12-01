import Mathlib.Data.BitVec
import DeciNSSE.Countermodels
import DeciNSSE.Solver.Reader
import DeciNSSE.Solver.Graph

/-! # Reachable regular countermodels

Packed bound sets present the same least shape. Restricting the variance
graphs to reachable states preserves their unfolding.

## Main declarations

- `Solver.shapeReader`: the packed bound-set automaton of a covariant system.
- `Solver.packedShapes`, `Solver.unfold_packedShapes`: packed graphs of the least shapes.
- `Solver.packedRegular`, `Solver.unfold_packedRegular`: the packed graphs of the regular
  countermodel `extractRegular`.
- `Solver.extractReachable`, `Solver.extractReachable_unfold`: their reachable parts, with
  the unfolding of `extractRegular`.
-/

namespace DeciNSSE.Solver
open Mask
attribute [-simp] BitVec.getLsbD_eq_getElem
variable {n m k : ℕ}

/-- Cached predicates and transitions for the least-shape graph. -/
structure ShapeReader (n m : ℕ) where
  initial : Var m → BitVec m × BitVec m
  next : (BitVec m × BitVec m) → Fin n → BitVec m × BitVec m
  label : (BitVec m × BitVec m) → Label

/-- The packed bound-set automaton of `ψ`, with the transition matrices of the packed
label reader. -/
def shapeReader (ψ : ConstraintSystem n m) : ShapeReader n m :=
  let d := derivedRows ψ
  let di := inverseRows d
  let lower := lowerRows ψ d
  let upper := upperRows ψ d
  let lo := ofList ((lowerLits ψ).map Prod.snd)
  let up := ofList ((upperLits ψ).map Prod.fst)
  let bot := ofList (botVars ψ)
  ⟨fun z => (di z, d z),
    fun s i => (image (lower i) s.1, image (upper i) s.2),
    fun s => if meets s.1 lo && meets s.2 up then .f
      else if !(meets s.1 lo) && (meets s.2 bot || meets s.2 up) then .bot else .top⟩

private def decodePair (s : BitVec m × BitVec m) : Finset (Var m) × Finset (Var m) :=
  (decode s.1, decode s.2)

theorem shapeReader_initial (ψ : ConstraintSystem n m) (z : Var m) :
    decodePair ((shapeReader ψ).initial z) = boundSets ψ z [] := by
  apply Prod.ext <;> ext x <;> simp [decodePair, shapeReader, boundSets]

theorem shapeReader_next (ψ : ConstraintSystem n m) (s : BitVec m × BitVec m) (i : Fin n) :
    decodePair ((shapeReader ψ).next s i) = boundStep ψ (decodePair s) i := by
  apply Prod.ext <;> ext x
  · simp only [shapeReader, decodePair, boundStep, mem_decode, bit_image, lowerStep,
      Finset.mem_filter, Finset.mem_univ, true_and, lowerRows_spec]
  · simp only [shapeReader, decodePair, boundStep, mem_decode, bit_image, upperStep,
      Finset.mem_filter, Finset.mem_univ, true_and, upperRows_spec]

theorem shapeReader_label (ψ : ConstraintSystem n m) (s : BitVec m × BitVec m) :
    (shapeReader ψ).label s = shapeLabelOf ψ (decodePair s) := by
  have hl (v : BitVec m) :
      meets v (ofList ((lowerLits ψ).map Prod.snd)) = true ↔ SupportsF ψ (decode v) := by
    simp only [meets_iff, bit_ofList, List.mem_map, SupportsF, mem_decode]
  have hu (v : BitVec m) :
      meets v (ofList ((upperLits ψ).map Prod.fst)) = true ↔ LimitsF ψ (decode v) := by
    simp only [meets_iff, bit_ofList, List.mem_map, LimitsF, mem_decode]
  have hb (v : BitVec m) :
      meets v (ofList (botVars ψ)) = true ↔ LimitsBot ψ (decode v) := by
    simp [LimitsBot]
  simp only [shapeReader, shapeLabelOf, decodePair, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hl, hu, hb]
  rfl

/-- Changing the state representation preserves a graph's unfolding. -/
theorem unfold_ofEquiv_map {S T : Type} {a b : ℕ} (e : S ≃ Fin a) (e' : T ≃ Fin b)
    (f : S → T) (root : S) (label : S → Label) (child : S → Fin n → S)
    (label' : T → Label) (child' : T → Fin n → T)
    (hl : ∀ s, label s = label' (f s))
    (hc : ∀ s i, f (child s i) = child' (f s) i) :
    (TreeGraph.ofEquiv e root label child).unfold =
      (TreeGraph.ofEquiv e' (f root) label' child').unfold := by
  let g := TreeGraph.ofEquiv e root label child
  let g' := TreeGraph.ofEquiv e' (f root) label' child'
  have hw (w : List (Fin n)) (s : S) :
      (g.walkFrom (e s) w).map g.label = (g'.walkFrom (e' (f s)) w).map g'.label := by
    induction w generalizing s with
    | nil => simp [g, g', TreeGraph.walkFrom, TreeGraph.ofEquiv, hl]
    | cons i w ih =>
      simp only [TreeGraph.walkFrom, g, g', TreeGraph.ofEquiv, Equiv.symm_apply_apply, hl]
      split
      · simpa only [g, g', TreeGraph.ofEquiv, hc, hl] using ih (child s i)
      · rfl
  exact Tree.ext (funext fun w => hw w root)

/-- A binary numbering of packed bound pairs. -/
def pairEquiv (m : ℕ) : (BitVec m × BitVec m) ≃ Fin (2 ^ m * 2 ^ m) :=
  (Equiv.prodCongr BitVec.equivFin.toEquiv BitVec.equivFin.toEquiv).trans finProdFinEquiv

/-- A finite array of rooted graphs. -/
abbrev GraphFamily (n m : ℕ) := Table m (TreeGraph n)

/-- A shared family of packed least-shape graphs. -/
def packedShapes (ψ : ConstraintSystem n m) : GraphFamily n m :=
  let r := shapeReader (ψ.map cacheLiteral)
  table fun z => TreeGraph.ofEquiv (pairEquiv m) (r.initial z) r.label r.next

theorem unfold_packedShapes (ψ : ConstraintSystem n m) (z : Var m) :
    (packedShapes ψ z).unfold = (shapeGraph ψ z).unfold := by
  simp only [packedShapes, map_cacheLiteral, table_eq]
  unfold shapeGraph
  rw [← shapeReader_initial]
  exact unfold_ofEquiv_map _ _ decodePair _ _ _ _ _ (shapeReader_label ψ) (shapeReader_next ψ)

/-- The variance graphs of the packed least shapes of the four-spine extension of a side
and a word. -/
def packedRegular (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (θ : Side) (w : List (Fin n)) : GraphFamily n k :=
  let q := Spine.sideQuery x y θ
  let graphs := packedShapes (Spine.fourSpineExtension c ϕ q.1 q.2 w)
  table fun z => varianceGraph c graphs (Fin.castAdd _ z)

theorem unfold_packedRegular (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (θ : Side) (w : List (Fin n)) (z : Var k) :
    (packedRegular c ϕ x y θ w z).unfold = (extractRegular c ϕ x y θ w z).unfold := by
  simp only [packedRegular, table_eq, extractRegular, RegularTransfer.countermodel]
  exact (unfold_varianceGraph c
    (fun v => (unfold_packedShapes _ v).trans (unfold_shapeGraph _ v)) _).trans
    (unfold_varianceGraph c (unfold_shapeGraph _) _).symm

/-- Extract only the reachable part of each regular countermodel graph. -/
def extractReachable (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (θ : Side) (w : List (Fin n)) : GraphFamily n k :=
  let gs := packedRegular c ϕ x y θ w
  table fun z => Graph.compact (gs z)

theorem extractReachable_unfold (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (θ : Side) (w : List (Fin n)) (z : Var k) :
    (extractReachable c ϕ x y θ w z).unfold = (extractRegular c ϕ x y θ w z).unfold := by
  simp only [extractReachable, table_eq, Graph.unfold_compact, unfold_packedRegular]

end DeciNSSE.Solver
