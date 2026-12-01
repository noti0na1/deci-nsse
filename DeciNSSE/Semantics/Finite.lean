import DeciNSSE.Semantics.Safety

/-! # Finite tree terms

Inductive terms embed injectively into path trees. Their covariant order is
the order inherited from this embedding.

## Main declarations
- `FiniteTree`, the embedding `FiniteTree.toTree`, and its injectivity `FiniteTree.toTree_injective`
- `FiniteTree.bot_le`, `FiniteTree.le_top`, `FiniteTree.node_le_node_iff`: the inherited order
- `FiniteTree.normalize`, with `FiniteTree.normalize_toTree`
-/

namespace DeciNSSE

/-- Finite terms over bottom, top and one constructor of arity `n`. -/
inductive FiniteTree (n : ℕ) where
  | bot
  | top
  | node (children : Fin n → FiniteTree n)

namespace FiniteTree
variable {n : ℕ}

/-- Embed a finite term as a well-formed partial labeling of paths. -/
def toTree : FiniteTree n → Tree n
  | bot => Tree.bot
  | top => Tree.top
  | node a => Tree.node (fun i => toTree (a i))

@[simp] theorem toTree_bot : toTree (bot : FiniteTree n) = Tree.bot := rfl
@[simp] theorem toTree_top : toTree (top : FiniteTree n) = Tree.top := rfl
@[simp] theorem toTree_node (a : Fin n → FiniteTree n) :
    toTree (node a) = Tree.node (fun i => toTree (a i)) := rfl

/-- Distinct finite terms represent distinct path trees. -/
theorem toTree_injective : Function.Injective (@toTree n) := by
  intro a b h
  induction a generalizing b with
  | bot => cases b <;> simp_all [toTree]
  | top => cases b <;> simp_all [toTree]
  | node a ih =>
    cases b with
    | bot => simp [toTree] at h
    | top => simp [toTree] at h
    | node b =>
      apply congrArg node
      funext i
      exact ih i (congrFun ((Tree.node_eq_node_iff ..).mp h) i)

instance : PartialOrder (FiniteTree n) :=
  PartialOrder.lift toTree toTree_injective

@[simp] theorem toTree_le_iff (a b : FiniteTree n) : a.toTree ≤ b.toTree ↔ a ≤ b := Iff.rfl

@[simp] theorem node_le_node_iff (a b : Fin n → FiniteTree n) :
    node a ≤ node b ↔ ∀ i, a i ≤ b i := Tree.node_le_node_iff _ _

/-- The bottom term is least. -/
theorem bot_le (t : FiniteTree n) : (bot : FiniteTree n) ≤ t := Tree.bot_le t.toTree

/-- The top term is greatest. -/
theorem le_top (t : FiniteTree n) : t ≤ top := Tree.le_top t.toTree

/-- Descending into a constructor term gives the embedded child. -/
@[simp] theorem descend_toTree_node (a : Fin n → FiniteTree n) (i : Fin n) :
    Safety.descend (node a).toTree i = (a i).toTree := by
  simp

/-- Normalize a finite tree by flipping each leaf according to `p` XOR the polarity of its
path. -/
def normalize (c : Fin n → Bool) (p : Bool) : FiniteTree n → FiniteTree n
  | .bot => if p then .top else .bot
  | .top => if p then .bot else .top
  | .node a => .node fun i => normalize c (Bool.xor p (c i)) (a i)

@[simp] theorem normalize_toTree (c : Fin n → Bool) (p : Bool) (t : FiniteTree n) :
    (normalize c p t).toTree = Tree.normalize c p t.toTree := by
  induction t generalizing p with
  | bot => cases p <;> simp [normalize]
  | top => cases p <;> simp [normalize]
  | node a ih => simp [normalize, ih]

end FiniteTree
end DeciNSSE
