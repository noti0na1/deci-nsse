import DeciNSSE.Constraints.Basic
import DeciNSSE.Semantics.Characterization

/-! # Expressibility of variable inequalities by flat constraints

Flat constraints express a variable inequality with two existential auxiliary
variables exactly at positive arity. At arity zero, flat systems only constrain
each variable independently.
-/

namespace DeciNSSE.Characterization

open DeciNSSE.Tree

variable {n : ℕ}

/-- Entailment over all trees implies entailment over regular trees. -/
theorem entails_toReg (c : Fin n → Bool) {k : ℕ} (ϕ : ConstraintSystem n k) (x y : Var k)
    (h : Entails c ϕ x y) : EntailsReg c ϕ x y :=
  fun _ hσ => h _ hσ

/-- Entailment over regular trees implies entailment over finite trees. -/
theorem entailsReg_toFin (c : Fin n → Bool) {k : ℕ} (ϕ : ConstraintSystem n k) (x y : Var k)
    (h : EntailsReg c ϕ x y) : EntailsFin c ϕ x y := by
  intro σ hσ
  choose g hg using fun v => (unfold_range_iff (σ v).toTree).mpr
    (subtrees_finite_of_domain_finite _ (domain_toTree_finite (σ v)))
  have hcomp : TreeGraph.unfold ∘ g = FiniteTree.toTree ∘ σ := funext hg
  have := h g (by rw [hcomp]; exact hσ)
  simpa [hg] using this

/-- The child vector `(v, u, …, u)`. -/
def firstChild {m : ℕ} (v u : Tree (m + 1)) : Fin (m + 1) → Tree (m + 1) :=
  fun i => if i = 0 then v else u

/-- `x ≤ y ↔ ∃ z u, f(x', u, …) ≤ z ∧ z ≤ f(y', u, …)` with `(x', y') = (x, y)` if the
first coordinate is covariant and `(y, x)` if it is contravariant. -/
theorem le_expressible {m : ℕ} (c : Fin (m + 1) → Bool) (x y : Tree (m + 1)) :
    Tree.Le c x y ↔ ∃ z u : Tree (m + 1),
      Tree.Le c (node (firstChild (if c 0 then y else x) u)) z ∧
      Tree.Le c z (node (firstChild (if c 0 then x else y) u)) := by
  constructor
  · intro h
    refine ⟨node (firstChild (if c 0 then y else x) bot), bot, treeLe_refl _ _, ?_⟩
    apply (node_treeLe_node_iff ..).mpr
    intro i
    by_cases hi : i = 0
    · subst hi
      cases hc : c 0 <;> simp [firstChild, h]
    · simp only [firstChild, hi, ite_false]
      split <;> exact treeLe_refl _ _
  · rintro ⟨z, u, h1, h2⟩
    have h3 := (node_treeLe_node_iff ..).mp (treeLe_trans h1 h2) 0
    cases hc : c 0 <;> simp_all [firstChild]

/-- Two flat literals express order between variables `0` and `1`, with auxiliaries `2` and `3`. -/
def leSystem {m : ℕ} (c : Fin (m + 1) → Bool) : ConstraintSystem (m + 1) 4 :=
  [.fLe (fun i => if i = 0 then (if c 0 then 1 else 0) else 3) 2,
   .leF 2 (fun i => if i = 0 then (if c 0 then 0 else 1) else 3)]

/-- Existentially assigning the two auxiliary variables expresses the queried order. -/
theorem leSystem_iff {m : ℕ} (c : Fin (m + 1) → Bool) (ρ : Var 4 → Tree (m + 1)) :
    (∃ tz tu : Tree (m + 1), Sat c (fun v => if v = 2 then tz else if v = 3 then tu
      else ρ v) (leSystem c)) ↔ Tree.Le c (ρ 0) (ρ 1) := by
  rw [le_expressible]
  have key : ∀ (tz tu : Tree (m + 1)) (u v : Var 4) (_ : u ≠ 2) (_ : u ≠ 3) (_ : v ≠ 2) (_ : v ≠ 3)
      (b : Bool),
      ((fun w : Var 4 => if w = 2 then tz else if w = 3 then tu else ρ w) ∘
        (fun i : Fin (m + 1) => if i = 0 then (if b then u else v) else 3)) =
        firstChild (if b then ρ u else ρ v) tu := by
    intro tz tu u v hu2 hu3 hv2 hv3 b
    funext i
    by_cases hi : i = 0 <;> cases b <;> simp [firstChild, hi, hu2, hu3, hv2, hv3]
  simp only [Sat, leSystem, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, Lit.holds, key _ _ 1 0 (by decide) (by decide) (by decide) (by decide),
    key _ _ 0 1 (by decide) (by decide) (by decide) (by decide)]
  simp

/-- The unique variable occurring in a nullary literal. -/
def nullaryVar {k : ℕ} : Lit 0 k → Var k
  | .leF x _ => x
  | .fLe _ x => x
  | .eqBot x => x
  | .eqTop x => x

/-- A nullary literal depends only on its single variable. -/
theorem holds_zero_local {k : ℕ} (c : Fin 0 → Bool) (ρ ρ' : Var k → Tree 0)
    (l : Lit 0 k) (h : ρ (nullaryVar l) = ρ' (nullaryVar l)) :
    Lit.holds c ρ l ↔ Lit.holds c ρ' l := by
  have hv : ∀ a : Fin 0 → Var k, ρ ∘ a = ρ' ∘ a := fun a => funext fun i => i.elim0
  cases l with
  | leF x a => simp only [Lit.holds, nullaryVar] at h ⊢; rw [h, hv a]
  | fLe a x => simp only [Lit.holds, nullaryVar] at h ⊢; rw [h, hv a]
  | eqBot x => simp only [Lit.holds, nullaryVar] at h ⊢; rw [h]
  | eqTop x => simp only [Lit.holds, nullaryVar] at h ⊢; rw [h]

/-- At `n = 0` no flat constraint `ϕ` (possibly with auxiliary variables) defines
`x ≤ y` for distinct `x y`: the solution set of `ϕ` is a product of per-variable sets. -/
theorem nullary_not_definable {k : ℕ} (c : Fin 0 → Bool) (x y : Var k) (hxy : x ≠ y) :
    ¬ ∃ ϕ : ConstraintSystem 0 k, ∀ ρ : Var k → Tree 0,
      (∃ ρ' : Var k → Tree 0, ρ' x = ρ x ∧ ρ' y = ρ y ∧ Sat c ρ' ϕ) ↔
        Tree.Le c (ρ x) (ρ y) := by
  rintro ⟨ϕ, hϕ⟩
  obtain ⟨ρ1, h1x, h1y, h1⟩ := (hϕ (fun _ => bot)).mpr (treeLe_refl _ _)
  obtain ⟨ρ2, h2x, h2y, h2⟩ := (hϕ (fun _ => top)).mpr (treeLe_refl _ _)
  let ρ3 : Var k → Tree 0 := fun v => if v = x then ρ2 v else ρ1 v
  have h3 : Sat c ρ3 ϕ := by
    intro l hl
    by_cases hv : nullaryVar l = x
    · exact (holds_zero_local c ρ3 ρ2 l (by simp [ρ3, hv])).mpr (h2 l hl)
    · exact (holds_zero_local c ρ3 ρ1 l (by simp [ρ3, hv])).mpr (h1 l hl)
  have hle := (hϕ ρ3).mp ⟨ρ3, rfl, rfl, h3⟩
  have e3x : ρ3 x = top := by simp [ρ3, h2x]
  have e3y : ρ3 y = bot := by simp [ρ3, Ne.symm hxy, h1y]
  rw [e3x, e3y] at hle
  exact not_top_treeLe_bot c hle

/-- A flat system with two existential auxiliaries defines order exactly at positive arity. -/
theorem le_definable_iff (c : Fin n → Bool) :
    (∃ ϕ : ConstraintSystem n 4, ∀ ρ : Var 4 → Tree n,
      (∃ ρ' : Var 4 → Tree n, ρ' 0 = ρ 0 ∧ ρ' 1 = ρ 1 ∧ Sat c ρ' ϕ) ↔
        Tree.Le c (ρ 0) (ρ 1)) ↔ 0 < n := by
  cases n with
  | zero =>
    exact iff_of_false (nullary_not_definable c 0 1 (by decide)) (by omega)
  | succ m =>
    refine iff_of_true ?_ (by omega)
    refine ⟨leSystem c, fun ρ => ?_⟩
    constructor
    · rintro ⟨ρ', hx, hy, hs⟩
      have he : (fun v : Var 4 => if v = 2 then ρ' 2 else if v = 3 then ρ' 3
          else ρ' v) = ρ' := by
        funext v
        by_cases h2 : v = 2 <;> by_cases h3 : v = 3 <;> simp [h2, h3]
      have hle := (leSystem_iff c ρ').mp ⟨ρ' 2, ρ' 3, by simpa only [he] using hs⟩
      simpa only [hx, hy] using hle
    · intro hle
      obtain ⟨tz, tu, hs⟩ := (leSystem_iff c ρ).mpr hle
      exact ⟨_, by simp, by simp, hs⟩

/-- Non-vacuity: the empty system does not entail `x ≤ y` (any arity, any variance). -/
theorem nil_not_entails (c : Fin n → Bool) : ¬ Entails c ([] : ConstraintSystem n 2) 0 1 := by
  intro h
  have := h (fun v => if v = 0 then top else bot) (by simp [Sat])
  simp at this

end DeciNSSE.Characterization
