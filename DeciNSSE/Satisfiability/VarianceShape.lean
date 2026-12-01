import DeciNSSE.Constraints.SignDuality
import DeciNSSE.Satisfiability.LeastShape

/-! # The variance shape

Because the signed translation is closed under sign duality, the least shapes
of the two signs of a variable have the same constructor positions. The
variance shape of a variable reads, at each path, the label of the least shape
of its signed copy whose sign is the polarity of the path. Without a label clash
in the signed translation it solves the variance system.

## Main declarations

- `SignDuality.leastShape_flip_f`: the two signs of a variable have the same
  constructor positions in the least shape.
- `varianceShape`, `varianceShape_sat`, `varianceShape_depth`: the variance shape
  solution and its depth bound.
- `satisfiable_iff_signed_not_labelClash`, `signed_not_labelClash`: satisfiability
  equivalence for arbitrary variance.
-/

namespace DeciNSSE.SignDuality

variable {n k : ℕ} {ψ : ConstraintSystem n (2 * k)}

theorem lowerLabel_f_flip (hc : FlipClosed ψ) (z : Var (2 * k)) (π : List (Fin n)) :
    LowerLabel ψ π .f z ↔ UpperLabel ψ π .f (flipV z) := by
  constructor
  · rintro ⟨a, y, hl, hp⟩
    exact ⟨flipV y, flipV ∘ a, hc _ hl, lowerAt_flip hc hp⟩
  · rintro ⟨y, b, hl, hp⟩
    exact ⟨flipV ∘ b, flipV y, hc _ hl, by simpa using upperAt_flip hc hp⟩

theorem upperLabel_f_flip (hc : FlipClosed ψ) (z : Var (2 * k)) (π : List (Fin n)) :
    UpperLabel ψ π .f z ↔ LowerLabel ψ π .f (flipV z) := by
  have h := lowerLabel_f_flip hc (flipV z) π
  simp only [flipV_flipV] at h
  exact h.symm

/-- The constructor label of the least shape is `σ`-invariant. -/
theorem shapeLabel_flip_f (hc : FlipClosed ψ) (z : Var (2 * k)) (π : List (Fin n)) :
    shapeLabel ψ z π = .f ↔ shapeLabel ψ (flipV z) π = .f := by
  rw [shapeLabel_eq_f_iff, shapeLabel_eq_f_iff, lowerLabel_f_flip hc z, upperLabel_f_flip hc z,
    and_comm]

theorem active_shape_flip (hc : FlipClosed ψ) (z : Var (2 * k)) (π : List (Fin n)) :
    Active (shapeLabel ψ z) π ↔ Active (shapeLabel ψ (flipV z)) π := by
  simp only [Active, shapeLabel_flip_f hc z]

/-- Constructor positions of the least shape agree at `u^p` and `u^{1−p}`. -/
theorem leastShape_flip_f (hc : FlipClosed ψ) (z : Var (2 * k)) (π : List (Fin n)) :
    (leastShape ψ z).fn π = some .f ↔ (leastShape ψ (flipV z)).fn π = some .f := by
  classical
  have ha := active_shape_flip hc z π
  have hf := shapeLabel_flip_f hc z π
  rw [leastShape_fn, leastShape_fn]
  split_ifs <;> simp_all

end DeciNSSE.SignDuality

namespace DeciNSSE

open SignDuality

variable {n k : ℕ}

/-- The variance shape: at the path `π`, the label of the least shape of the signed
translation at the sign `u^{pol π}`. -/
noncomputable def varianceShape (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (u : Var k) : Tree n where
  fn π := (leastShape (signed c ϕ) (sv u (polarity c π))).fn π
  wf := by
    refine ⟨(leastShape _ _).wf.1, fun π i => ?_⟩
    rw [Tree.child_isSome_iff, polarity_append_singleton]
    cases hc : c i
    · simp
    · have := leastShape_flip_f (signed_flipClosed c ϕ) (sv u (polarity c π)) π
      simpa using this.symm

@[simp] theorem varianceShape_fn (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (u : Var k)
    (π : List (Fin n)) :
    (varianceShape c ϕ u).fn π = (leastShape (signed c ϕ) (sv u (polarity c π))).fn π := rfl

/-- Every depth bound of the least shapes of the signed translation bounds the variance
shape. -/
theorem varianceShape_depth {c : Fin n → Bool} {ϕ : ConstraintSystem n k} {D : ℕ}
    (hD : ∀ z π, ((leastShape (signed c ϕ) z).fn π).isSome → π.length ≤ D) (u : Var k)
    (π : List (Fin n)) (hπ : ((varianceShape c ϕ u).fn π).isSome) : π.length ≤ D :=
  hD _ π hπ

/-- Without a label clash in the signed translation, the variance shape is a solution. -/
theorem varianceShape_sat {c : Fin n → Bool} {ϕ : ConstraintSystem n k}
    (hn : ¬ LabelClash (signed c ϕ)) : Sat c (varianceShape c ϕ) ϕ := by
  have hS := leastShape_sat hn
  intro l hl
  cases l with
  | eqBot u =>
    have h0 : leastShape (signed c ϕ) (sv u false) = Tree.bot :=
      hS (.eqBot (sv u false)) (mem_signed hl (by simp [signedLit]))
    change varianceShape c ϕ u = Tree.bot
    exact (Tree.root_eq_bot_iff _).mp (by simp [h0])
  | eqTop u =>
    have h0 : leastShape (signed c ϕ) (sv u false) = Tree.top :=
      hS (.eqTop (sv u false)) (mem_signed hl (by simp [signedLit]))
    change varianceShape c ϕ u = Tree.top
    exact (Tree.root_eq_top_iff _).mp (by simp [h0])
  | leF u a =>
    have hp : leastShape (signed c ϕ) (sv u false) ≤
        Tree.node (leastShape (signed c ϕ) ∘ fun i => sv (a i) (c i)) :=
      hS (.leF (sv u false) fun i => sv (a i) (c i)) (mem_signed hl (by simp [signedLit]))
    have hm : Tree.node (leastShape (signed c ϕ) ∘ fun i => sv (a i) (!(c i))) ≤
        leastShape (signed c ϕ) (sv u true) :=
      hS (.fLe (fun i => sv (a i) (!(c i))) (sv u true)) (mem_signed hl (by simp [signedLit]))
    intro π r s hr hs
    cases π with
    | nil =>
      obtain rfl : s = .f := (Option.some.inj hs).symm
      exact hp [] _ _ hr rfl
    | cons i π =>
      change (leastShape (signed c ϕ) (sv u (polarity c (i :: π)))).fn (i :: π) = some r at hr
      change (leastShape (signed c ϕ) (sv (a i) (polarity c π))).fn π = some s at hs
      rw [polarity_cons] at hr ⊢
      cases hci : c i <;> cases hpi : polarity c π <;> simp only [hci, hpi, Bool.xor_false,
        Bool.xor_true, Bool.not_false, Bool.not_true] at hr hs ⊢
      · exact hp (i :: π) _ _ hr (by simpa [hci] using hs)
      · exact hm (i :: π) _ _ (by simpa [hci] using hs) hr
      · exact hm (i :: π) _ _ (by simpa [hci] using hs) hr
      · exact hp (i :: π) _ _ hr (by simpa [hci] using hs)
  | fLe a u =>
    have hp : Tree.node (leastShape (signed c ϕ) ∘ fun i => sv (a i) (c i)) ≤
        leastShape (signed c ϕ) (sv u false) :=
      hS (.fLe (fun i => sv (a i) (c i)) (sv u false)) (mem_signed hl (by simp [signedLit]))
    have hm : leastShape (signed c ϕ) (sv u true) ≤
        Tree.node (leastShape (signed c ϕ) ∘ fun i => sv (a i) (!(c i))) :=
      hS (.leF (sv u true) fun i => sv (a i) (!(c i))) (mem_signed hl (by simp [signedLit]))
    intro π r s hr hs
    cases π with
    | nil =>
      obtain rfl : r = .f := (Option.some.inj hr).symm
      exact hp [] _ _ rfl hs
    | cons i π =>
      change (leastShape (signed c ϕ) (sv u (polarity c (i :: π)))).fn (i :: π) = some s at hs
      change (leastShape (signed c ϕ) (sv (a i) (polarity c π))).fn π = some r at hr
      rw [polarity_cons] at hs ⊢
      cases hci : c i <;> cases hpi : polarity c π <;> simp only [hci, hpi, Bool.xor_false,
        Bool.xor_true, Bool.not_false, Bool.not_true] at hr hs ⊢
      · exact hp (i :: π) _ _ (by simpa [hci] using hr) hs
      · exact hm (i :: π) _ _ hs (by simpa [hci] using hr)
      · exact hm (i :: π) _ _ hs (by simpa [hci] using hr)
      · exact hp (i :: π) _ _ (by simpa [hci] using hr) hs

/-- A variance system is satisfiable exactly when its signed translation has no label
clash. -/
theorem satisfiable_iff_signed_not_labelClash (c : Fin n → Bool) (ϕ : ConstraintSystem n k) :
    Satisfiable c ϕ ↔ ¬ LabelClash (signed c ϕ) :=
  ⟨fun hs hc => hc.unsatisfiable (sat_implies_signed_sat c ϕ hs),
    fun hn => ⟨_, varianceShape_sat hn⟩⟩

/-- A satisfiable variance system has no label clash in its signed translation. -/
theorem signed_not_labelClash {c : Fin n → Bool} {ϕ : ConstraintSystem n k}
    (hs : Satisfiable c ϕ) : ¬ LabelClash (signed c ϕ) :=
  (satisfiable_iff_signed_not_labelClash c ϕ).mp hs

end DeciNSSE
