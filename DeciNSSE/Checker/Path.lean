import DeciNSSE.Checker.Rows
import DeciNSSE.UpperBound.Decision

/-! # Packed implementation of the path criterion

At each cut we need the row A forced to top and the union C of both
requirements. They advance by the same signed relation. A constant conflict
or a conflict at a cut with itself excludes all extensions. Other conflicts
depend on the suffixes and must be reconsidered when extending the word.
-/

namespace DeciNSSE.Checker

open BitSet UpperBound SignDuality
open scoped List

variable {n k : ℕ}

private theorem bit_rotateLeft_flipV (v : BitVec (2 * k)) (i : Fin (2 * k)) :
    (v.rotateLeft k)[i.val] = v[(SignDuality.flipV i).val] := by
  rw [BitVec.getElem_rotateLeft]
  have hi := i.isLt
  have hmod : k % (2 * k) = k := Nat.mod_eq_of_lt (by omega)
  split_ifs with h'
  · congr 1
    have hlt : i.val < k := by omega
    unfold SignDuality.flipV sv base sign
    simp only [hlt, dite_true, ite_true, Bool.not_false, hmod]
    omega
  · congr 1
    have hge : ¬ i.val < k := by omega
    unfold SignDuality.flipV sv base sign
    simp only [hge, dite_false, ite_false, Bool.not_true, Bool.false_eq_true, hmod]

/-- The two masks at a cut: A and C = A ∪ B in the paper. -/
structure Cut (k : ℕ) where
  ones : BitVec (2 * k)
  targets : BitVec (2 * k)
  deriving DecidableEq, BEq, Hashable, Ord, Inhabited

/-- An earlier target opposes a later top demand. Rotating swaps the two signs. -/
def conflict (s t : Cut k) : Bool :=
  meets t.ones (s.targets.rotateLeft k)

/-- Data shared by all paths on one side of a query. -/
structure PathIndex (n k : ℕ) where
  edges : Table n (Rows (2 * k))
  bottom : BitVec (2 * k)
  constructors : BitVec (2 * k)
  start : Cut k

/-- Advance both rows with the same precomputed one-letter relation. -/
def PathIndex.step (p : PathIndex n k) (s : Cut k) (a : Fin n) : Cut k :=
  ⟨image (p.edges a) s.ones, image (p.edges a) s.targets⟩

def PathIndex.eval (p : PathIndex n k) (w : Word n) : Cut k :=
  w.foldl p.step p.start

@[simp] theorem PathIndex.eval_nil (p : PathIndex n k) : p.eval [] = p.start := rfl

@[simp] theorem PathIndex.eval_snoc (p : PathIndex n k) (w : Word n) (a : Fin n) :
    p.eval (w ++ [a]) = p.step (p.eval w) a := by simp [eval]

/-- No extension of this prefix can be a witness. -/
def PathIndex.blocked (p : PathIndex n k) (s : Cut k) : Bool :=
  meets s.targets p.bottom || conflict s s

/-- Constructor bounds exclude this endpoint but may disappear after another step. -/
def PathIndex.hasChild (p : PathIndex n k) (s : Cut k) : Bool :=
  meets s.ones p.constructors

/-- Precompute the two closed root masks once, outside the path search. -/
private def pathIndexOf (ψ : ConstraintSystem n (2 * k)) (d : Rows (2 * k))
    (X Y : Var (2 * k)) : PathIndex n k :=
  let roots := ofList ((upperLits ψ).map Prod.fst)
  let children := ofList ((List.finRange (2 * k)).filter fun z => meets (d z) roots)
  ⟨upperRows ψ d, (union (topVars ψ) d).rotateLeft k, children, ⟨d X, d X ||| d (flipV Y)⟩⟩

def pathIndex (ψ : ConstraintSystem n (2 * k)) (X Y : Var (2 * k)) : PathIndex n k :=
  pathIndexOf ψ (derivedRows ψ) X Y

def sidePath (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) (θ : Side) :=
  pathIndex (signed c ϕ) (sideQuery x y θ).1 (sideQuery x y θ).2

/-- Left and right use the same union and differ only in which row must reach top. -/
def bothPaths (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) :=
  let ψ := signed c ϕ
  let d := derivedRows ψ
  let left := pathIndexOf ψ d (sv x false) (sv y false)
  (left, { left with start := ⟨d (sv y true), d (sv y true) ||| d (flipV (sv x true))⟩ })

theorem bothPaths_eq (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) :
    bothPaths c ϕ x y = (sidePath c ϕ x y .left, sidePath c ϕ x y .right) := rfl

variable {ψ : ConstraintSystem n (2 * k)} {X Y : Var (2 * k)}

private theorem edge_iff (a : Fin n) (x y : Var (2 * k)) :
    ((pathIndex ψ X Y).edges a x)[y.val] = true ↔ UpperAt ψ [a] x y :=
  (upperRows_spec ψ a x y).trans (upperAtB_iff ψ [a] x y)

/-- The packed masks are the relation images at every prefix. -/
private theorem cut_spec (w : Word n) (z : Var (2 * k)) :
    (((pathIndex ψ X Y).eval w).ones[z.val] = true ↔ UpperAt ψ w X z) ∧
    (((pathIndex ψ X Y).eval w).targets[z.val] = true ↔ targets X Y (UpperAt ψ w) z) := by
  induction w using List.reverseRecOn generalizing z with
  | nil => simp [pathIndex, pathIndexOf, targets, BitVec.getElem_or]
  | append_singleton w a ih =>
    simp only [PathIndex.eval_snoc, PathIndex.step, bit_image, edge_iff,
      fun z => (ih z).1, fun z => (ih z).2, targets, upper_append, compose]
    simp only [or_and_right, exists_or, and_self]

private theorem bit_ones (w : Word n) (z : Var (2 * k)) :
    ((pathIndex ψ X Y).eval w).ones[z.val] = true ↔ UpperAt ψ w X z :=
  (cut_spec w z).1

private theorem bit_targets (w : Word n) (z : Var (2 * k)) :
    ((pathIndex ψ X Y).eval w).targets[z.val] = true ↔ targets X Y (UpperAt ψ w) z :=
  (cut_spec w z).2

private theorem clear_iff (w : Word n) :
    meets ((pathIndex ψ X Y).eval w).targets (pathIndex ψ X Y).bottom = false ↔
      Clear ψ X Y (UpperAt ψ w) := by
  have bottom (z : Var (2 * k)) :
      (pathIndex ψ X Y).bottom[z.val] = true ↔ LowerTop ψ (flipV z) := by
    simp only [pathIndex, pathIndexOf, bit_rotateLeft_flipV, bit_union, bit_derivedRows,
      lowerTop_iff_vars]
  simp only [Bool.eq_false_iff, ne_eq, meets_iff, bit_targets, bottom, not_exists,
    not_and, Clear]

private theorem final_iff (w : Word n) :
    (pathIndex ψ X Y).hasChild ((pathIndex ψ X Y).eval w) = false ↔
      Final ψ X (UpperAt ψ w) := by
  have child (z : Var (2 * k)) :
      (pathIndex ψ X Y).constructors[z.val] = true ↔ UpperF ψ z := by
    simp only [pathIndex, pathIndexOf, bit_ofList, List.mem_filter, List.mem_finRange, true_and,
      meets_iff, bit_derivedRows, List.mem_map, upperF_iff_lits]
    exact ⟨fun ⟨_, hd, p, hp, he⟩ => ⟨p, hp, he.symm ▸ hd⟩,
      fun ⟨p, hp, hd⟩ => ⟨_, hd, p, hp, rfl⟩⟩
  simp only [PathIndex.hasChild, Bool.eq_false_iff, ne_eq, meets_iff, bit_ones,
    child, not_exists, not_and, Final]

private theorem conflict_iff (u v : Word n) :
    conflict ((pathIndex ψ X Y).eval u) ((pathIndex ψ X Y).eval v) = false ↔
      Compatible X Y (UpperAt ψ u) (UpperAt ψ v) := by
  simp only [conflict, Bool.eq_false_iff, ne_eq, meets_iff, bit_rotateLeft_flipV,
    bit_ones, bit_targets, not_exists, not_and, Compatible]

/-- Packed form of the three conditions in `UpperBound.checks_iff_cuts`. -/
def PathIndex.Passes (p : PathIndex n k) (w : Word n) : Prop :=
  (∀ i ≤ w.length, meets (p.eval (w.take i)).targets p.bottom = false) ∧
  p.hasChild (p.eval w) = false ∧
  ∀ i ≤ w.length, ∀ j ≤ w.length, w.drop j <+: w.drop i →
    conflict (p.eval (w.take i)) (p.eval (w.take j)) = false

theorem passes_iff (w : Word n) :
    (pathIndex ψ X Y).Passes w ↔ Checks ψ X Y w := by
  simp only [PathIndex.Passes, checks_iff_cuts, clear_iff, final_iff, conflict_iff]

theorem sidePath_iff (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (θ : Side) (w : Word n) :
    (sidePath c ϕ x y θ).Passes w ↔ sideB c ϕ x y θ w = true :=
  (passes_iff w).trans checkPath_iff.symm

/-- Every prefix of a passing word survives the local pruning test. -/
theorem PathIndex.Passes.live {p : PathIndex n k} {w u : Word n}
    (h : p.Passes w) (hu : u <+: w) : p.blocked (p.eval u) = false := by
  rw [List.prefix_iff_eq_take.mp hu, blocked, h.1 _ hu.length_le,
    h.2.2 _ hu.length_le _ hu.length_le (List.prefix_refl _)]
  rfl

end DeciNSSE.Checker
