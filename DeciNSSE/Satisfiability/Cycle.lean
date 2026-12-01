import DeciNSSE.Constraints.PathBounds
import Mathlib.Data.Finset.Max

/-! # Cycle clashes force infinite depth

Matching nonempty lower and upper self-paths, joined by closure, force paths
of unbounded length in every solution. Such a cycle clash excludes finite
solutions.

## Main declarations

- `CycleClash`: a nonempty lower self-path below a matching upper self-path.
- `CycleStep`, `cycleClash_iff_transGen`: a cycle clash is a derived pair on a cycle of
  the graph of letter steps on pairs of variables.
- `FiniteTree.height`, `FiniteTree.length_le_height`: the height of a finite tree bounds its paths.
- `CycleClash.no_finite_solution`: a cycle clash excludes finite solutions.
-/

namespace DeciNSSE

variable {n k : ℕ} {ϕ : ConstraintSystem n k}

/-- A nonempty lower self-path lies below a matching upper self-path. -/
def CycleClash (ϕ : ConstraintSystem n k) : Prop :=
  ∃ π x y, π ≠ [] ∧ LowerAt ϕ π x x ∧ Derives ϕ x y ∧ UpperAt ϕ π y y

/-- One step of the cycle graph on pairs of variables: along a common letter, the first
variable passes to a lower bound and the second to an upper bound. -/
def CycleStep (ϕ : ConstraintSystem n k) (p q : Var k × Var k) : Prop :=
  ∃ i : Fin n, LowerAt ϕ [i] q.1 p.1 ∧ UpperAt ϕ [i] p.2 q.2

/-- A cycle clash is a derived pair of variables on a cycle of the cycle graph. -/
theorem cycleClash_iff_transGen (ϕ : ConstraintSystem n k) :
    CycleClash ϕ ↔ ∃ p : Var k × Var k, Derives ϕ p.1 p.2 ∧
      Relation.TransGen (CycleStep ϕ) p p := by
  have path {π : List (Fin n)} (hπ : π ≠ []) : ∀ {p q : Var k × Var k},
      LowerAt ϕ π q.1 p.1 → UpperAt ϕ π p.2 q.2 → Relation.TransGen (CycleStep ϕ) p q := by
    induction π with
    | nil => exact (hπ rfl).elim
    | cons i π ih =>
      intro p q hl hu
      cases π with
      | nil => exact .single ⟨i, hl, hu⟩
      | cons j π =>
        obtain ⟨x, hix, hx⟩ := hl.factor (π := [i]) (π' := j :: π)
        obtain ⟨y, hiy, hy⟩ := hu.factor (π := [i]) (π' := j :: π)
        exact .head (b := (x, y)) ⟨i, hix, hiy⟩ (ih (by simp) hx hy)
  constructor
  · rintro ⟨π, x, y, hπ, hl, hd, hu⟩
    exact ⟨(x, y), hd, path hπ hl hu⟩
  · rintro ⟨p, hd, hp⟩
    suffices h : ∀ q, Relation.TransGen (CycleStep ϕ) p q →
        ∃ π, π ≠ [] ∧ LowerAt ϕ π q.1 p.1 ∧ UpperAt ϕ π p.2 q.2 by
      obtain ⟨π, hπ, hl, hu⟩ := h p hp
      exact ⟨π, p.1, p.2, hπ, hl, hd, hu⟩
    intro q hq
    induction hq with
    | single h => obtain ⟨i, hl, hu⟩ := h; exact ⟨[i], by simp, hl, hu⟩
    | tail _ h ih =>
      obtain ⟨π, _, hl, hu⟩ := ih
      obtain ⟨i, hli, hui⟩ := h
      exact ⟨π ++ [i], by simp, hli.comp hl, hu.comp hui⟩

namespace PathBounds

/-- Embedding along a path is monotone. -/
theorem embed_mono (filler : Tree n) (π : List (Fin n)) {t u : Tree n}
    (h : t ≤ u) : embed filler π t ≤ embed filler π u := by
  induction π with
  | nil => exact h
  | cons i π ih =>
    rw [embed_cons, embed_cons, Tree.node_le_node_iff]
    intro j
    by_cases hj : j = i
    · simpa [hj] using ih
    · simp [hj]

/-- Embedding along a concatenation is the composite of the two embeddings. -/
theorem embed_append (filler t : Tree n) (π τ : List (Fin n)) :
    embed filler (π ++ τ) t = embed filler π (embed filler τ t) := by
  induction π with
  | nil => rfl
  | cons i π ih => simp [embed_cons, ih]

/-- Iterating a lower self-bound preserves the bound. -/
theorem embed_repeat_le {t : Tree n} {π : List (Fin n)}
    (h : embed Tree.bot π t ≤ t) (m : ℕ) :
    embed Tree.bot (List.replicate m π).flatten t ≤ t := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    simpa [List.replicate_succ, embed_append] using
      le_trans (embed_mono Tree.bot π ih) h

/-- Iterating an upper self-bound preserves the bound. -/
theorem le_embed_repeat {t : Tree n} {π : List (Fin n)}
    (h : t ≤ embed Tree.top π t) (m : ℕ) :
    t ≤ embed Tree.top (List.replicate m π).flatten t := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    simpa [List.replicate_succ, embed_append] using
      le_trans h (embed_mono Tree.top π ih)

/-- Matching lower and upper cycles force every power of the path to exist. -/
theorem repeat_isSome {t u : Tree n} {π : List (Fin n)}
    (hl : embed Tree.bot π t ≤ t) (htu : t ≤ u)
    (hu : u ≤ embed Tree.top π u) (m : ℕ) :
    (t.fn (List.replicate m π).flatten).isSome := by
  apply Tree.middle_isSome (embed_repeat_le hl m)
    (le_trans htu (le_embed_repeat hu m))
  · rw [show (embed Tree.bot (List.replicate m π).flatten t).fn (List.replicate m π).flatten =
      t.fn [] by simpa using embed_fn_append Tree.bot t (List.replicate m π).flatten []]
    exact t.root_isSome
  · rw [show (embed Tree.top (List.replicate m π).flatten u).fn (List.replicate m π).flatten =
      u.fn [] by simpa using embed_fn_append Tree.top u (List.replicate m π).flatten []]
    exact u.root_isSome

end PathBounds

namespace FiniteTree

/-- Maximum edge depth of a finite tree. -/
def height : FiniteTree n → ℕ
  | .bot | .top => 0
  | .node a => (Finset.univ.sup fun i => (a i).height) + 1

/-- A leaf has height zero. -/
@[simp] theorem height_bot : (bot : FiniteTree n).height = 0 := rfl
/-- A leaf has height zero. -/
@[simp] theorem height_top : (top : FiniteTree n).height = 0 := rfl

/-- A node is one higher than its highest child. -/
theorem height_node (a : Fin n → FiniteTree n) :
    (node a).height = (Finset.univ.sup fun i => (a i).height) + 1 := rfl

/-- Every child is strictly lower than its node. -/
theorem height_child_lt (a : Fin n → FiniteTree n) (i : Fin n) :
    (a i).height < (node a).height := by
  rw [height_node]
  have := Finset.le_sup (f := fun i => (a i).height) (Finset.mem_univ i)
  omega

/-- Every path in the domain of a finite tree is at most its height. -/
theorem length_le_height {t : FiniteTree n} {π : List (Fin n)}
    (h : (t.toTree.fn π).isSome) : π.length ≤ t.height := by
  induction t generalizing π with
  | bot => cases π <;> simp_all [toTree]
  | top => cases π <;> simp_all [toTree]
  | node a ih =>
    cases π with
    | nil => simp
    | cons i π =>
      have hp := ih i (π := π) (by simpa [toTree] using h)
      have hlt := height_child_lt a i
      simp only [List.length_cons]
      omega

end FiniteTree

/-- No valuation into finite trees can satisfy a cycle clash. -/
theorem CycleClash.no_finite_solution (hc : CycleClash ϕ) :
    ¬ ∃ σ : Var k → FiniteTree n, Covariant.Sat (FiniteTree.toTree ∘ σ) ϕ := by
  rintro ⟨σ, hσ⟩
  obtain ⟨π, x, y, hπ, hl, hd, hu⟩ := hc
  have hdom := PathBounds.repeat_isSome (hl.embed_le hσ) (hd.sound _ hσ)
    (hu.le_embed hσ) ((σ x).height + 1)
  have hlen := FiniteTree.length_le_height hdom
  have hpos : 0 < π.length := List.length_pos_iff.mpr hπ
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate_nat] at hlen
  have := Nat.le_mul_of_pos_right ((σ x).height + 1) hpos
  omega

end DeciNSSE
