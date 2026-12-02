import DeciNSSE.Countermodels
import DeciNSSE.Checker.Reader
import DeciNSSE.Solver.Graph

/-! # Reachable regular countermodels

Packed bound sets present the same least shape as `shapeGraph`, and compacting
the typed variance transition system directly avoids constructing or numbering
the exponential ambient state space.

## Main declarations

- `Solver.ShapeReader`, `Solver.shapeReader`: the packed bound-set automaton of
  a covariant system, sharing closure and transposed transition matrices.
- `Solver.VarianceState`: typed state `(pos, neg, pol)` for variance unfolding.
- `Solver.extractReachable`, `Solver.extractReachable_unfold`: reachable
  tabulated graphs for every variable, unfolding identically to `extractRegular`.
-/

namespace DeciNSSE.Solver

open Checker Checker.BitSet SignDuality

variable {n m k : ℕ}

/-- Cached predicates and transitions for the least-shape automaton. -/
structure ShapeReader (n m : ℕ) where
  initial : Var m → BitVec m × BitVec m
  next : (BitVec m × BitVec m) → Fin n → BitVec m × BitVec m
  label : (BitVec m × BitVec m) → Label

/-- The packed bound-set automaton of `ψ`, computing closure and its transpose once. -/
def shapeReader (ψ : ConstraintSystem n m) : ShapeReader n m :=
  let d := derivedRows ψ
  let di := inverseRows d
  let lower := lowerRows ψ di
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

/-- Typed state of a variance unfolding: positive bounds, negative bounds, and current polarity. -/
structure VarianceState (m : ℕ) where
  pos : BitVec m × BitVec m
  neg : BitVec m × BitVec m
  pol : Bool
  deriving DecidableEq, BEq, Hashable, Inhabited

/-- The label emitted at a variance state. -/
def varianceLabel (r : ShapeReader n m) (s : VarianceState m) : Label :=
  if s.pol then r.label s.neg else r.label s.pos

/-- One child transition of a variance state under variance `c`. -/
def varianceChild (c : Fin n → Bool) (r : ShapeReader n m) (s : VarianceState m) (i : Fin n) :
    VarianceState m :=
  ⟨r.next s.pos i, r.next s.neg i, Bool.xor s.pol (c i)⟩

/-- Initial variance state for variable `u` in a signed system of size `2 * k`. -/
def varianceRoot (r : ShapeReader n (2 * k)) (u : Var k) : VarianceState (2 * k) :=
  ⟨r.initial (sv u false), r.initial (sv u true), false⟩

/-- Walking the packed variance transition system computes `varianceShape`. -/
theorem walkSys_variance (c : Fin n → Bool) (ψ' : ConstraintSystem n k) (u : Var k)
    (π : List (Fin n)) :
    let r := shapeReader (signed c ψ')
    (Graph.walkSys (varianceLabel r) (varianceChild c r) (varianceRoot r u) π).map
      (varianceLabel r) = (varianceShape c ψ' u).fn π := by
  classical
  dsimp only
  have hflip : FlipClosed (signed c ψ') := signed_flipClosed c ψ'
  have hvf : flipV (sv u false) = sv u true := by simp
  have hwalk (w : List (Fin n)) :
      (Graph.walkSys (varianceLabel (shapeReader (signed c ψ')))
          (varianceChild c (shapeReader (signed c ψ')))
          (varianceRoot (shapeReader (signed c ψ')) u) w).map
        (fun s => (decodePair s.pos, decodePair s.neg, s.pol)) =
        if Active (shapeLabel (signed c ψ') (sv u false)) w then
          some (boundSets (signed c ψ') (sv u false) w,
            boundSets (signed c ψ') (sv u true) w, polarity c w)
        else none := by
    induction w using List.reverseRecOn with
    | nil =>
      simp [Graph.walkSys, varianceRoot, shapeReader_initial]
    | append_singleton w i ih =>
      rw [Graph.walkSys_append_singleton, active_append_singleton]
      cases hw : Graph.walkSys (varianceLabel (shapeReader (signed c ψ')))
          (varianceChild c (shapeReader (signed c ψ')))
          (varianceRoot (shapeReader (signed c ψ')) u) w with
      | none =>
        rw [hw] at ih
        have hna : ¬ Active (shapeLabel (signed c ψ') (sv u false)) w := by
          intro ha; simp [ha] at ih
        simp [hna]
      | some s =>
        rw [hw] at ih
        have ha : Active (shapeLabel (signed c ψ') (sv u false)) w := by
          by_contra hna; simp [hna] at ih
        simp only [ha, ite_true, Option.map_some, Option.some.injEq, Prod.mk.injEq] at ih
        obtain ⟨hpos, hneg, hpol⟩ := ih
        have hlab : varianceLabel (shapeReader (signed c ψ')) s =
            shapeLabel (signed c ψ') (sv u s.pol) w := by
          cases hp : s.pol
          · simp [varianceLabel, hp, shapeReader_label, hpos, shapeLabelOf_boundSets]
          · simp [varianceLabel, hp, shapeReader_label, hneg, shapeLabelOf_boundSets]
        have hf_iff : varianceLabel (shapeReader (signed c ψ')) s = .f ↔
            shapeLabel (signed c ψ') (sv u false) w = .f := by
          rw [hlab]
          cases s.pol
          · rfl
          · exact (by simpa [hvf] using (shapeLabel_flip_f hflip (sv u false) w).symm)
        by_cases hf : varianceLabel (shapeReader (signed c ψ')) s = .f
        · have hf0 : shapeLabel (signed c ψ') (sv u false) w = .f := hf_iff.mp hf
          simp only [Option.bind_some, hf, ite_true, ha, hf0, and_self, Option.map_some,
            varianceChild, shapeReader_next, hpos, hneg, hpol, boundSets_append,
            polarity_append_singleton]
        · have hf0 : shapeLabel (signed c ψ') (sv u false) w ≠ .f := mt hf_iff.mpr hf
          simp [hf, hf0]
  have hπ := hwalk π
  rw [varianceShape_fn, leastShape_fn]
  have hact : Active (shapeLabel (signed c ψ') (sv u (polarity c π))) π ↔
      Active (shapeLabel (signed c ψ') (sv u false)) π := by
    cases polarity c π
    · rfl
    · simpa [hvf] using (active_shape_flip hflip (sv u false) π).symm
  cases hw : Graph.walkSys (varianceLabel (shapeReader (signed c ψ')))
      (varianceChild c (shapeReader (signed c ψ')))
      (varianceRoot (shapeReader (signed c ψ')) u) π with
  | none =>
    rw [hw] at hπ
    have hna : ¬ Active (shapeLabel (signed c ψ') (sv u false)) π := by
      intro ha; simp [ha] at hπ
    simp [mt hact.mp hna]
  | some s =>
    rw [hw] at hπ
    have ha : Active (shapeLabel (signed c ψ') (sv u false)) π := by
      by_contra hna; simp [hna] at hπ
    simp only [ha, ite_true, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hπ
    obtain ⟨hpos, hneg, hpol⟩ := hπ
    simp only [hact.mpr ha, ite_true, Option.map_some, Option.some.injEq]
    rw [← hpol]
    cases hp : s.pol
    · simp [varianceLabel, hp, shapeReader_label, hpos, shapeLabelOf_boundSets]
    · simp [varianceLabel, hp, shapeReader_label, hneg, shapeLabelOf_boundSets]

/-- A finite table of rooted graphs. -/
abbrev GraphFamily (n m : ℕ) := Table m (TreeGraph n)

/-- Extract the reachable tabulated countermodel graph for each variable directly from the
packed variance transition system, sharing one `shapeReader` across all variables. -/
def extractReachable (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (θ : Side) (w : List (Fin n)) (fuel : ℕ := 100000) : GraphFamily n k :=
  let q := Spine.sideQuery x y θ
  let ψ := Spine.fourSpineExtension c ϕ q.1 q.2 w
  let r := shapeReader (ψ.map cacheLiteral)
  table fun z =>
    let u := Fin.castAdd _ z
    Graph.compactSystem
      (varianceRoot r u)
      (varianceLabel r)
      (varianceChild c r)
      (fun () => extractRegular c ϕ x y θ w z)
      fuel

theorem extractReachable_unfold (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (θ : Side) (w : List (Fin n)) (z : Var k) (fuel : ℕ := 100000) :
    (extractReachable c ϕ x y θ w fuel z).unfold = (extractRegular c ϕ x y θ w z).unfold := by
  simp only [extractReachable, table_eq, map_cacheLiteral]
  refine Graph.unfold_compactSystem _ _ _ _ fuel fun π => ?_
  have hreg : (extractRegular c ϕ x y θ w z).unfold =
      varianceShape c (Spine.twoSpineExtension c ϕ (Spine.sideQuery x y θ).1
        (Spine.sideQuery x y θ).2 w) (Fin.castAdd _ z) :=
    congrFun (RegularTransfer.unfold_countermodel c ϕ x y θ w) z
  rw [hreg]
  exact (walkSys_variance c _ _ π).symm

end DeciNSSE.Solver
