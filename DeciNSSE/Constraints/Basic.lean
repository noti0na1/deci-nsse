import DeciNSSE.Semantics.Finite
import DeciNSSE.Semantics.Regular
import DeciNSSE.Semantics.Safety

/-! # Flat constraints and entailment

A constraint system is a finite list of constructor inequalities and equations
to bottom or top. `Sat c ρ ϕ` means satisfaction by the specified valuation;
`Satisfiable c ϕ` existentially quantifies it. Entailment quantifies over all
solutions in the chosen tree domain.

## Main declarations
- `Lit`, `ConstraintSystem`, `Sat`, `Satisfiable`, `SatisfiableFin`
- `Entails`, `EntailsReg`, `EntailsFin`
- `Covariant.Sat`, with `sat_false` and the list lemmas `Covariant.sat_cons`,
  `Covariant.sat_append` and `Covariant.sat_map`
- `entails_iff_safe`: entailment as preservation of top and bottom prefixes
-/

namespace DeciNSSE
/-- The finite set of variables of a constraint system. -/
abbrev Var (k : ℕ) := Fin k

/-- Flat constructor inequalities and equations to bottom or top. -/
inductive Lit (n k : ℕ) where
  /-- `leF x a` is the inequality `x ≤ f(a)`. -/
  | leF (x : Var k) (children : Fin n → Var k)
  /-- `fLe a x` is the inequality `f(a) ≤ x`. -/
  | fLe (children : Fin n → Var k) (x : Var k)
  /-- `eqBot x` is the equation `x = ⊥`. -/
  | eqBot (x : Var k)
  /-- `eqTop x` is the equation `x = ⊤`. -/
  | eqTop (x : Var k)

/-- A finite conjunction of flat literals, represented as a list. -/
abbrev ConstraintSystem (n k : ℕ) := List (Lit n k)

/-- Interpret a literal under the given variance and tree valuation. -/
def Lit.holds {n k : ℕ} (c : Fin n → Bool)
    (ρ : Var k → Tree n) : Lit n k → Prop
  | .leF x a => Tree.Le c (ρ x) (Tree.node (ρ ∘ a))
  | .fLe a x => Tree.Le c (Tree.node (ρ ∘ a)) (ρ x)
  | .eqBot x => ρ x = Tree.bot
  | .eqTop x => ρ x = Tree.top

/-- An assignment satisfies every literal under the given variance. -/
def Sat {n k : ℕ} (c : Fin n → Bool)
    (ρ : Var k → Tree n) (ϕ : ConstraintSystem n k) : Prop :=
  ∀ l ∈ ϕ, Lit.holds c ρ l

/-- The constraint system has a solution by arbitrary trees. -/
abbrev Satisfiable {n k : ℕ} (c : Fin n → Bool) (ϕ : ConstraintSystem n k) : Prop :=
  ∃ ρ, Sat c ρ ϕ

/-- The constraint system has a solution by finite trees. -/
abbrev SatisfiableFin {n k : ℕ} (c : Fin n → Bool) (ϕ : ConstraintSystem n k) : Prop :=
  ∃ σ : Var k → FiniteTree n, Sat c (FiniteTree.toTree ∘ σ) ϕ

/-- Every arbitrary-tree solution satisfies the queried variable inequality. -/
def Entails {n : ℕ} {k : ℕ} (c : Fin n → Bool)
    (ϕ : ConstraintSystem n k) (x y : Var k) : Prop :=
  ∀ ρ, Sat c ρ ϕ → Tree.Le c (ρ x) (ρ y)

/-- Every solution represented by finite rooted graphs satisfies the query. -/
def EntailsReg {n : ℕ} {k : ℕ} (c : Fin n → Bool)
    (ϕ : ConstraintSystem n k) (x y : Var k) : Prop :=
  ∀ σ : Var k → TreeGraph n,
    Sat c (TreeGraph.unfold ∘ σ) ϕ →
      Tree.Le c (σ x).unfold (σ y).unfold

/-- Every solution by finite tree terms satisfies the query. -/
def EntailsFin {n : ℕ} {k : ℕ} (c : Fin n → Bool)
    (ϕ : ConstraintSystem n k) (x y : Var k) : Prop :=
  ∀ σ : Var k → FiniteTree n,
    Sat c (FiniteTree.toTree ∘ σ) ϕ →
      Tree.Le c (σ x).toTree (σ y).toTree

/-- Covariant satisfaction for the target of signed translation. -/
def Covariant.holds {n k : ℕ} (ρ : Var k → Tree n) : Lit n k → Prop
  | .leF x a => ρ x ≤ Tree.node (ρ ∘ a)
  | .fLe a x => Tree.node (ρ ∘ a) ≤ ρ x
  | .eqBot x => ρ x = Tree.bot
  | .eqTop x => ρ x = Tree.top

/-- An assignment satisfies every literal in the covariant order. -/
def Covariant.Sat {n k : ℕ} (ρ : Var k → Tree n) (ϕ : ConstraintSystem n k) : Prop :=
  ∀ l ∈ ϕ, Covariant.holds ρ l

namespace Covariant

variable {n k : ℕ} (ρ : Var k → Tree n)

/-- The empty system is satisfied by every valuation. -/
theorem sat_nil : Covariant.Sat ρ ([] : ConstraintSystem n k) := fun _ h => absurd h List.not_mem_nil

/-- Prepending a literal requires satisfying both that literal and the remaining system. -/
theorem sat_cons (l : Lit n k) (ϕ : ConstraintSystem n k) :
    Covariant.Sat ρ (l :: ϕ) ↔ Covariant.holds ρ l ∧ Covariant.Sat ρ ϕ :=
  List.forall_mem_cons

/-- A concatenation is satisfied when both parts are. -/
theorem sat_append (ϕ ψ : ConstraintSystem n k) :
    Covariant.Sat ρ (ϕ ++ ψ) ↔ Covariant.Sat ρ ϕ ∧ Covariant.Sat ρ ψ :=
  List.forall_mem_append

/-- A system of the literals `f b` for `b ∈ l` is satisfied when each literal holds. -/
theorem sat_map {β : Type*} (f : β → Lit n k) (l : List β) :
    Covariant.Sat ρ (l.map f) ↔ ∀ b ∈ l, Covariant.holds ρ (f b) :=
  List.forall_mem_map

end Covariant

@[simp] theorem holds_false {n k : ℕ} (ρ : Var k → Tree n) (l : Lit n k) :
    Lit.holds (fun _ => false) ρ l ↔ Covariant.holds ρ l := by
  cases l <;> simp [Lit.holds, Covariant.holds]

@[simp] theorem sat_false {n k : ℕ} (ρ : Var k → Tree n) (ϕ : ConstraintSystem n k) :
    Sat (fun _ => false) ρ ϕ ↔ Covariant.Sat ρ ϕ := by simp [Sat, Covariant.Sat]

/-- Entailment is preservation of top and bottom prefixes in every solution. -/
theorem entails_iff_safe {n k : ℕ} (c : Fin n → Bool)
    (ϕ : ConstraintSystem n k) (x y : Var k) :
    Entails c ϕ x y ↔ ∀ w ρ, Sat c ρ ϕ →
      (prefTop c w (ρ x) → prefTop c w (ρ y)) ∧
      (prefBot c w (ρ y) → prefBot c w (ρ x)) := by
  simp only [Entails, treeLe_iff_safe]
  constructor
  · intro h w ρ hs; exact h ρ hs w
  · intro h ρ hs w; exact h w ρ hs

end DeciNSSE
