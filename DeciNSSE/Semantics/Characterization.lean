import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.FixedPoints
import DeciNSSE.Semantics.Finite
import DeciNSSE.Semantics.Regular
import DeciNSSE.Semantics.Safety

/-! # Semantic characterizations of trees and subtyping

The pathwise variance order is the greatest fixed point of the constructor rule;
its least fixed point differs at positive arity. Finite terms represent exactly
the trees with finite domains, and finite graphs represent exactly the trees with
finitely many subtrees.
-/

namespace DeciNSSE.Characterization

open DeciNSSE.Tree

variable {n : ℕ}

/-- One-step unfolding of the polarized non-structural order:
`⊥ ≤ t`, `t ≤ ⊤`, and `f(a) ≤ f(b)` iff each child pair is related covariantly or
contravariantly according to `c i`. -/
def Step (c : Fin n → Bool) (R : Tree n → Tree n → Prop) (t u : Tree n) : Prop :=
  t = bot ∨ u = top ∨ ∃ a b, t = node a ∧ u = node b ∧
    ∀ i, if c i then R (b i) (a i) else R (a i) (b i)

/-- `Step c` as a monotone map on binary relations. -/
def stepHom (c : Fin n → Bool) :
    (Tree n → Tree n → Prop) →o (Tree n → Tree n → Prop) where
  toFun := Step c
  monotone' := by
    intro R S hRS t u h
    rcases h with h1 | h1 | ⟨a, b, rfl, rfl, hab⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · refine Or.inr (Or.inr ⟨a, b, rfl, rfl, fun i => ?_⟩)
      have hi := hab i
      cases hc : c i <;> simp only [hc, Bool.false_eq_true, ite_false, ite_true] at hi ⊢ <;>
        exact hRS _ _ hi

/-- Coinduction: every post-fixed point of `Step c` is contained in `Tree.Le c`. -/
theorem le_of_postfixed (c : Fin n → Bool) (R : Tree n → Tree n → Prop)
    (hR : ∀ t u, R t u → Step c R t u) : ∀ t u, R t u → Tree.Le c t u := by
  intro t u h π
  induction π generalizing t u with
  | nil =>
    intro a b ha hb
    simp only [polarity_nil, Bool.false_eq_true, ite_false]
    rcases hR t u h with rfl | rfl | ⟨A, B, rfl, rfl, _⟩
    · simp only [bot_fn_nil, Option.some.injEq] at ha; subst ha; exact Label.bot_le b
    · simp only [top_fn_nil, Option.some.injEq] at hb; subst hb; exact Label.le_top a
    · simp only [node_fn_nil, Option.some.injEq] at ha hb; subst ha; subst hb; exact le_rfl
  | cons i π ih =>
    intro a b ha hb
    rcases hR t u h with rfl | rfl | ⟨A, B, rfl, rfl, hAB⟩
    · simp at ha
    · simp at hb
    · simp only [node_fn_cons] at ha hb
      have hi := hAB i
      cases hc : c i <;> cases hp : polarity c π <;>
        simp only [polarity_cons, hc, hp, Bool.false_xor, Bool.true_xor, Bool.not_false,
          Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hi ⊢
      · simpa [hp] using ih (A i) (B i) hi a b ha hb
      · simpa [hp] using ih (A i) (B i) hi a b ha hb
      · simpa [hp] using ih (B i) (A i) hi b a hb ha
      · simpa [hp] using ih (B i) (A i) hi b a hb ha

/-- The variance order is a post-fixed point of the constructor rule. -/
theorem treeLe_postfixed (c : Fin n → Bool) : Tree.Le c ≤ stepHom c (Tree.Le c) := by
  intro t u h
  exact (treeLe_iff_root_cases c t u).mp h

/-- `Tree.Le c` is exactly the greatest fixed point of the constructor rule. -/
theorem treeLe_eq_gfp (c : Fin n → Bool) : Tree.Le c = OrderHom.gfp (stepHom c) := by
  apply _root_.le_antisymm
  · exact OrderHom.le_gfp _ (treeLe_postfixed c)
  · intro t u h
    apply le_of_postfixed c (OrderHom.gfp (stepHom c)) _ t u h
    intro t' u' h'
    have hfix := OrderHom.map_gfp (stepHom c)
    rw [← hfix] at h'
    exact h'

/-- The tree with a constructor at every path, infinite precisely at positive arity. -/
abbrev fullTree (n : ℕ) : Tree n := (TreeGraph.allF n).unfold

/-- The inductive (least fixed point) reading is a different relation for `n ≥ 1`:
it does not relate `f^ω` to itself, whereas `Tree.Le c` is reflexive. -/
theorem lfp_misses_fullTree (c : Fin n → Bool) (i0 : Fin n) :
    ¬ OrderHom.lfp (stepHom c) (fullTree n) (fullTree n) := by
  intro h
  let R : Tree n → Tree n → Prop := fun t u => ¬ (t = fullTree n ∧ u = fullTree n)
  have hpre : stepHom c R ≤ R := by
    intro t u hs ⟨ht, hu⟩
    subst ht; subst hu
    have hn := TreeGraph.allF_unfold_node (n := n)
    rcases hs with h1 | h1 | ⟨a, b, ha, hb, hab⟩
    · exact node_ne_bot _ (hn.symm.trans h1)
    · exact node_ne_top _ (hn.symm.trans h1)
    · have ea : a = fun _ => fullTree n := (node_eq_node_iff _ _).mp (ha.symm.trans hn)
      have eb : b = fun _ => fullTree n := (node_eq_node_iff _ _).mp (hb.symm.trans hn)
      subst ea; subst eb
      have hi := hab i0
      cases hc : c i0 <;> simp [hc, R] at hi
  exact OrderHom.lfp_le _ hpre _ _ h ⟨rfl, rfl⟩

/-- The least fixed point of the constructor rule is not `Tree.Le c` (for `n ≥ 1`). -/
theorem lfp_ne_treeLe (c : Fin n → Bool) (i0 : Fin n) :
    OrderHom.lfp (stepHom c) ≠ Tree.Le c := by
  intro h
  exact lfp_misses_fullTree c i0 (h ▸ treeLe_refl c (fullTree n))

/-- The polarity of a path is the parity of its number of contravariant letters. -/
theorem polarity_eq_odd (c : Fin n → Bool) (π : List (Fin n)) :
    polarity c π = decide (Odd (π.countP (fun i => c i))) := by
  induction π with
  | nil => simp
  | cons i π ih =>
    rw [polarity_cons, ih, List.countP_cons]
    cases c i
    · simp
    · simp only [Bool.true_xor, ite_true, Nat.odd_add_one]
      by_cases ho : Odd (π.countP (fun i => c i)) <;> simp [ho]

/-- A constructor tree is never below bottom in the variance order. -/
theorem not_node_treeLe_bot (c : Fin n → Bool) (a : Fin n → Tree n) :
    ¬ Tree.Le c (node a) bot := by simp
/-- Top is never below a constructor tree in the variance order. -/
theorem not_top_treeLe_node (c : Fin n → Bool) (a : Fin n → Tree n) :
    ¬ Tree.Le c top (node a) := by simp
/-- Top is never below bottom in the variance order. -/
theorem not_top_treeLe_bot (c : Fin n → Bool) : ¬ Tree.Le c (top : Tree n) bot := by simp
/-- Bottom is below top for every variance. -/
theorem bot_treeLe_top (c : Fin n → Bool) : Tree.Le c (bot : Tree n) top := bot_treeLe c _

/-- Strictness of the label order is inherited: `⊥ < f(a) < ⊤` in `Tree.Le c`. -/
theorem bot_lt_node_lt_top (c : Fin n → Bool) (a : Fin n → Tree n) :
    (Tree.Le c bot (node a) ∧ ¬ Tree.Le c (node a) bot) ∧
      (Tree.Le c (node a) top ∧ ¬ Tree.Le c top (node a)) := by simp

/-- The textbook inductive order on finite terms, indexed by a polarity `p`:
`LeF c s false u` means `s ≤ u`, and `LeF c s true u` means `u ≤ s`. -/
def LeF (c : Fin n → Bool) : FiniteTree n → Bool → FiniteTree n → Prop
  | .bot, false, _ => True
  | .bot, true, u => u = .bot
  | .top, false, u => u = .top
  | .top, true, _ => True
  | .node a, p, u =>
    match u with
    | .bot => p = true
    | .top => p = false
    | .node b => ∀ i, LeF c (a i) (Bool.xor p (c i)) (b i)

/-- The inductive order `LeF` agrees with `Tree.Le c` on `toTree` images, at both polarities. -/
theorem leF_iff (c : Fin n → Bool) (s : FiniteTree n) (p : Bool) (u : FiniteTree n) :
    LeF c s p u ↔
      if p then Tree.Le c u.toTree s.toTree else Tree.Le c s.toTree u.toTree := by
  induction s generalizing p u with
  | bot =>
    cases p
    · simp [LeF]
    · simp only [LeF, ite_true, FiniteTree.toTree_bot, treeLe_bot_iff]
      rw [← FiniteTree.toTree_bot]
      exact FiniteTree.toTree_injective.eq_iff.symm
  | top =>
    cases p
    · simp only [LeF, Bool.false_eq_true, ite_false, FiniteTree.toTree_top, top_treeLe_iff]
      rw [← FiniteTree.toTree_top]
      exact FiniteTree.toTree_injective.eq_iff.symm
    · simp [LeF]
  | node a ih =>
    cases u with
    | bot => cases p <;> simp [LeF]
    | top => cases p <;> simp [LeF]
    | node b =>
      simp only [LeF, FiniteTree.toTree_node, node_treeLe_node_iff, ih]
      cases p
      · simp
      · simp only [Bool.true_xor, ite_true]
        apply forall_congr'
        intro i
        cases c i <;> simp

/-- In particular, for `s u : FiniteTree n`, `Tree.Le c s.toTree u.toTree` is the inductive order. -/
theorem treeLe_toTree_iff_leF (c : Fin n → Bool) (s u : FiniteTree n) :
    Tree.Le c s.toTree u.toTree ↔ LeF c s false u := by
  rw [leF_iff]; simp

/-- The domain of a path tree. -/
def domain (t : Tree n) : Set (List (Fin n)) := {π | (t.fn π).isSome}

/-- Every finite term has a finite path domain. -/
theorem domain_toTree_finite (s : FiniteTree n) : (domain s.toTree).Finite := by
  induction s with
  | bot | top =>
    apply (Set.finite_singleton ([] : List (Fin n))).subset
    intro π h
    cases π with
    | nil => rfl
    | cons i π => simp [domain] at h
  | node a ih =>
    apply ((Set.finite_singleton ([] : List (Fin n))).union
      (Set.finite_iUnion (fun i => (ih i).image (List.cons i)))).subset
    intro π h
    cases π with
    | nil => exact Or.inl rfl
    | cons i π =>
      refine Or.inr (Set.mem_iUnion.mpr ⟨i, π, ?_, rfl⟩)
      simpa [domain] using h

/-- A uniform bound on path lengths gives a finite term representing the tree. -/
theorem exists_ftree_of_bounded :
    ∀ (N : ℕ) (t : Tree n), (∀ π, (t.fn π).isSome → π.length < N) →
      ∃ s : FiniteTree n, s.toTree = t := by
  intro N
  induction N with
  | zero =>
    intro t h
    exact absurd (h [] t.root_isSome) (by simp)
  | succ N ih =>
    intro t h
    rcases t.eq_bot_or_eq_top_or_node with rfl | rfl | ⟨a, rfl⟩
    · exact ⟨.bot, rfl⟩
    · exact ⟨.top, rfl⟩
    · have hc : ∀ i, ∃ s : FiniteTree n, s.toTree = a i := by
        intro i
        apply ih (a i)
        intro π hπ
        have := h (i :: π) (by simpa using hπ)
        simp only [List.length_cons] at this
        omega
      choose s hs using hc
      exact ⟨.node s, by simp [hs]⟩

/-- The finite embedding hits exactly the trees with a finite domain. -/
theorem toTree_range_iff (t : Tree n) :
    (∃ s : FiniteTree n, s.toTree = t) ↔ (domain t).Finite := by
  constructor
  · rintro ⟨s, rfl⟩; exact domain_toTree_finite s
  · intro hfin
    obtain ⟨B, hB⟩ := (hfin.image List.length).bddAbove
    apply exists_ftree_of_bounded (B + 1) t
    intro π hπ
    have : π.length ≤ B := hB ⟨π, hπ, rfl⟩
    omega

/-- The set of subtrees of a tree. -/
def subtrees (t : Tree n) : Set (Tree n) := {u | ∃ π, t.subtree π = some u}

/-- The subtree at the empty path is the tree itself. -/
theorem subtree_nil (t : Tree n) : t.subtree [] = some t := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp
    ((subtree_isSome_iff t []).mpr t.root_isSome)
  rw [hv]
  congr 1
  apply Tree.ext; funext ρ
  rw [subtree_fn hv ρ]; rfl

/-- Taking a child of a subtree appends its child index to the path. -/
theorem subtree_branch {t u : Tree n} {π : List (Fin n)} (h : t.subtree π = some u)
    (i : Fin n) (hf : u.fn [] = some Label.f) :
    t.subtree (π ++ [i]) = some (u.branch i hf) := by
  have hπ : t.fn π = some Label.f := by rw [← hf, subtree_fn h []]; simp
  have hdom : (t.fn (π ++ [i])).isSome := (t.child_isSome_iff π i).mpr hπ
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp ((subtree_isSome_iff t _).mpr hdom)
  rw [hv]
  congr 1
  apply Tree.ext; funext ρ
  rw [subtree_fn hv ρ]
  change t.fn (π ++ [i] ++ ρ) = u.fn (i :: ρ)
  rw [subtree_fn h]
  simp [List.append_assoc]

/-- Every subtree of an unfolding is obtained by rerooting the finite graph. -/
theorem subtree_unfold (g : TreeGraph n) {π : List (Fin n)} {u : Tree n}
    (h : g.unfold.subtree π = some u) : ∃ p, u = (g.reroot p).unfold := by
  have hdom : (g.unfold.fn π).isSome := (subtree_isSome_iff _ _).mp (by simp [h])
  obtain ⟨p, hp⟩ : ∃ p, g.walk π = some p := by
    rw [TreeGraph.unfold_fn] at hdom
    exact Option.isSome_iff_exists.mp (by simpa using hdom)
  refine ⟨p, Tree.ext (funext fun ρ => ?_)⟩
  rw [subtree_fn h ρ, TreeGraph.unfold_fn, TreeGraph.unfold_fn]
  change (g.walkFrom g.root (π ++ ρ)).map g.label =
    ((g.reroot p).walkFrom p ρ).map g.label
  rw [TreeGraph.walkFrom_append, TreeGraph.walkFrom_reroot]
  change ((g.walk π).bind _).map _ = _
  rw [hp]; rfl

/-- A finite graph unfolds to a tree with finitely many subtrees. -/
theorem unfold_regular (g : TreeGraph n) : (subtrees g.unfold).Finite := by
  apply (Set.finite_range (fun p : Fin g.size => (g.reroot p).unfold)).subset
  rintro u ⟨π, h⟩
  obtain ⟨p, hp⟩ := subtree_unfold g h
  exact ⟨p, hp.symm⟩

section Construction
variable (t : Tree n) (hS : (subtrees t).Finite)

/-- Each subtree belongs to the finite enumeration of subtrees. -/
theorem mem_toFinset_of_subtree {π : List (Fin n)} {u : Tree n}
    (h : t.subtree π = some u) : u ∈ hS.toFinset := hS.mem_toFinset.mpr ⟨π, h⟩

/-- Label of a subtree: its root symbol. -/
def rootLabel (u : Tree n) : Label := (u.fn []).getD Label.bot

/-- The root label is the symbol read at the empty path. -/
theorem fn_nil_eq_rootLabel (u : Tree n) : u.fn [] = some (rootLabel u) := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp u.root_isSome
  simp [rootLabel, ha]

/-- Each constructor child remains in the finite enumeration of subtrees. -/
theorem branch_mem (u : hS.toFinset) (i : Fin n) (hf : u.val.fn [] = some Label.f) :
    u.val.branch i hf ∈ hS.toFinset := by
  obtain ⟨π, hπ⟩ := hS.mem_toFinset.mp u.property
  exact mem_toFinset_of_subtree t hS (subtree_branch hπ i hf)

/-- The graph whose nodes are the finitely many subtrees of `t` (a semantic witness). -/
noncomputable def graphOf : TreeGraph n where
  size := hS.toFinset.card
  root := hS.toFinset.equivFin ⟨t, mem_toFinset_of_subtree t hS (subtree_nil t)⟩
  label := fun p => rootLabel (hS.toFinset.equivFin.symm p).val
  child := fun p i =>
    if hf : (hS.toFinset.equivFin.symm p).val.fn [] = some Label.f then
      hS.toFinset.equivFin ⟨_, branch_mem t hS _ i hf⟩
    else p

/-- Walking the subtree graph reads the corresponding tree labels. -/
theorem graphOf_walkFrom (ρ : List (Fin n)) (p : Fin (graphOf t hS).size) :
    ((graphOf t hS).walkFrom p ρ).map (graphOf t hS).label =
      (hS.toFinset.equivFin.symm p).val.fn ρ := by
  induction ρ generalizing p with
  | nil =>
    change some (rootLabel _) = _
    exact (fn_nil_eq_rootLabel _).symm
  | cons i ρ ih =>
    have hlab : (graphOf t hS).label p = rootLabel (hS.toFinset.equivFin.symm p).val := rfl
    by_cases hf : (hS.toFinset.equivFin.symm p).val.fn [] = some Label.f
    · have hl : (graphOf t hS).label p = Label.f := by
        rw [hlab]; have := fn_nil_eq_rootLabel (hS.toFinset.equivFin.symm p).val
        rw [hf] at this; exact (Option.some.inj this).symm
      have hc : (graphOf t hS).child p i =
          hS.toFinset.equivFin ⟨_, branch_mem t hS _ i hf⟩ := by
        simp only [graphOf]
        exact dite_eq_left hf
      rw [TreeGraph.walkFrom, ite_eq_left hl, ih, hc, Equiv.symm_apply_apply]
      rfl
    · have hl : (graphOf t hS).label p ≠ Label.f := by
        rw [hlab]; intro h'
        apply hf
        rw [fn_nil_eq_rootLabel, h']
      rw [TreeGraph.walkFrom, ite_eq_right hl]
      exact (fn_cons_eq_none_of_root_ne_f _ hf i ρ).symm

/-- The graph of finitely many subtrees unfolds to the original tree. -/
theorem graphOf_unfold : (graphOf t hS).unfold = t := by
  apply Tree.ext; funext ρ
  rw [TreeGraph.unfold_fn]
  change ((graphOf t hS).walkFrom (graphOf t hS).root ρ).map (graphOf t hS).label = _
  rw [graphOf_walkFrom]
  change (hS.toFinset.equivFin.symm (hS.toFinset.equivFin _)).val.fn ρ = _
  rw [Equiv.symm_apply_apply]

end Construction

/-- The regular embedding hits exactly the regular trees (finitely many subtrees). -/
theorem unfold_range_iff (t : Tree n) :
    (∃ g : TreeGraph n, g.unfold = t) ↔ (subtrees t).Finite := by
  constructor
  · rintro ⟨g, rfl⟩; exact unfold_regular g
  · intro hS; exact ⟨graphOf t hS, graphOf_unfold t hS⟩

/-- Finite trees are regular. -/
theorem subtrees_finite_of_domain_finite (t : Tree n) (h : (domain t).Finite) :
    (subtrees t).Finite := by
  apply (h.image (fun π => (t.subtree π).getD t)).subset
  rintro u ⟨π, hπ⟩
  refine ⟨π, ?_, by simp [hπ]⟩
  show (t.fn π).isSome
  exact (subtree_isSome_iff t π).mp (by simp [hπ])

end DeciNSSE.Characterization
