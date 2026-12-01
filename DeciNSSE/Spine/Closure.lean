import DeciNSSE.Constraints.Signs
import DeciNSSE.Spine.Syntax
import DeciNSSE.Data.Words

/-! # Closure of the four-spine extension

Explicit path formulas describe derivations between old variables and spine
positions: from a lower position to an old variable, from an old variable to an
upper position, and from a lower to an upper position. Source and sink
separation makes the list of possible new derivations exhaustive.

## Main declarations

- `Spine.UAt`, `Spine.LAt`: upper and lower path bounds at the cuts of a word.
- `Spine.Bridge`: the bridge formula between a lower and an upper spine.
- `Spine.Inv`, `Spine.derives_inv`: every derivation of the four-spine extension
  satisfies the path formulas.
- `Spine.derives_lowerVar_of_uAt`, `Spine.derives_upperVar_of_lAt`,
  `Spine.derives_bridge`: conversely, the path formulas give derivations.
-/

namespace DeciNSSE.Spine

open SignDuality Words

variable {n K : ℕ}

section Sets

variable (ψ : ConstraintSystem n K) (X Z : Var K) (w : List (Fin n))

/-- `v ∈ U_j`: an upper path bound of `X` along `w[:j]`. -/
def UAt (j : ℕ) (v : Var K) : Prop := UpperAt ψ (w.take j) X v

/-- `v ∈ L^Z_k`: a lower path bound of `Z` along `w[:k]`. -/
def LAt (j : ℕ) (v : Var K) : Prop := LowerAt ψ (w.take j) v Z

/-- The bridge formula: two cuts `a ≤ j`, `b ≤ k` with `j - a = k - b = d`,
`w[a:j] = w[b:k]` and a common element of `U_a` and `L^Z_b`. -/
def Bridge (j k : ℕ) : Prop :=
  ∃ a b d, a + d = j ∧ b + d = k ∧ (w.drop a).take d = (w.drop b).take d ∧
    ∃ v, UAt ψ X w a v ∧ LAt ψ Z w b v

end Sets

section Facts

variable {ψ : ConstraintSystem n K} {X Z : Var K} {w : List (Fin n)}

@[simp] theorem uAt_zero {v : Var K} : UAt ψ X w 0 v ↔ Derives ψ X v := by
  simp [UAt]

@[simp] theorem lAt_zero {v : Var K} : LAt ψ Z w 0 v ↔ Derives ψ v Z := by
  simp [LAt]

/-- At the terminal cut the path is the whole word. -/
theorem uAt_length {v : Var K} : UAt ψ X w w.length v ↔ UpperAt ψ w X v := by
  rw [UAt, List.take_length]

theorem uAt_trans {j : ℕ} {u v : Var K} (h : UAt ψ X w j u) (hd : Derives ψ u v) :
    UAt ψ X w j v := by
  simpa [UAt] using UpperAt.comp h (UpperAt.nil hd)

theorem lAt_trans {k : ℕ} {u v : Var K} (hd : Derives ψ u v) (h : LAt ψ Z w k v) :
    LAt ψ Z w k u := by
  simpa [LAt] using LowerAt.comp (LowerAt.nil hd) h

theorem uAt_succ {j : ℕ} (hj : j < w.length) {v : Var K} {b : Fin n → Var K}
    (h : UAt ψ X w j v) (hb : Lit.leF v b ∈ ψ) : UAt ψ X w (j + 1) (b w[j]) := by
  unfold UAt at h ⊢
  rw [List.take_succ_eq_append_getElem hj]
  exact UpperAt.comp h (.cons (.refl v) hb (.nil (.refl _)))

theorem lAt_succ {k : ℕ} (hk : k < w.length) {u : Var K} {a : Fin n → Var K}
    (h : LAt ψ Z w k u) (ha : Lit.fLe a u ∈ ψ) : LAt ψ Z w (k + 1) (a w[k]) := by
  unfold LAt at h ⊢
  rw [List.take_succ_eq_append_getElem hk]
  exact LowerAt.comp (.cons ha (.refl u) (.nil (.refl _))) h

theorem bridge_base {j k : ℕ} {v : Var K} (hu : UAt ψ X w j v) (hl : LAt ψ Z w k v) :
    Bridge ψ X Z w j k :=
  ⟨j, k, 0, rfl, rfl, by simp, v, hu, hl⟩

theorem bridge_zero_left {k : ℕ} (h : Bridge ψ X Z w 0 k) : LAt ψ Z w k X := by
  obtain ⟨a, b, d, ha, hb, -, v, hu, hl⟩ := h
  obtain ⟨rfl, rfl⟩ : a = 0 ∧ d = 0 := by omega
  simp only [Nat.add_zero] at hb
  subst hb
  exact lAt_trans (uAt_zero.mp hu) hl

theorem bridge_zero_right {j : ℕ} (h : Bridge ψ X Z w j 0) : UAt ψ X w j Z := by
  obtain ⟨a, b, d, ha, hb, -, v, hu, hl⟩ := h
  obtain ⟨rfl, rfl⟩ : b = 0 ∧ d = 0 := by omega
  simp only [Nat.add_zero] at ha
  subst ha
  exact uAt_trans hu (lAt_zero.mp hl)

/-- Extend the bridge formula by one common letter. -/
theorem bridge_succ {j k : ℕ} (hj : j < w.length) (hk : k < w.length) (he : w[j] = w[k])
    (h : Bridge ψ X Z w j k) : Bridge ψ X Z w (j + 1) (k + 1) := by
  obtain ⟨a, b, d, ha, hb, hw, v, hu, hl⟩ := h
  subst ha; subst hb
  refine ⟨a, b, d + 1, by omega, by omega, ?_, v, hu, hl⟩
  rw [take_drop_succ hj, take_drop_succ hk, hw, he]

end Facts

section Flip

variable {k : ℕ} {ψ : ConstraintSystem n (2 * k)} {X Z : Var (2 * k)} {w : List (Fin n)}

/-- `L^{σX}_j = σ U_j`. -/
theorem lAt_flip_iff (hf : FlipClosed ψ) {j : ℕ} {u : Var (2 * k)} :
    LAt ψ (flipV X) w j u ↔ UAt ψ X w j (flipV u) := by
  unfold LAt UAt
  have h := lowerAt_flip_iff hf (π := w.take j) (x := u) (y := flipV X)
  rw [flipV_flipV] at h
  exact h.symm

/-- Purity: `U_j` and `L^{σX}_j` are disjoint, since their signs differ. -/
theorem not_uAt_lAt_flip {c : Fin n → Bool} (hc : SignCoherent c ψ) {j : ℕ} {v : Var (2 * k)}
    (hu : UAt ψ X w j v) (hl : LAt ψ (flipV X) w j v) : False := by
  have h₁ := Signs.upperAt_sign hc hu
  have h₂ := Signs.lowerAt_sign hc hl
  rw [sign_flipV, h₁] at h₂
  revert h₂
  cases sign X <;> cases polarity c (w.take j) <;> decide

/-- Sign duality exchanges the two sides of a bridge. -/
theorem bridge_flip (hf : FlipClosed ψ) {j j' : ℕ} (h : Bridge ψ X Z w j j') :
    Bridge ψ (flipV Z) (flipV X) w j' j := by
  obtain ⟨a, b, d, ha, hb, hw, v, hu, hl⟩ := h
  refine ⟨b, a, d, hb, ha, hw.symm, flipV v, ?_, ?_⟩
  · have h := (lAt_flip_iff hf (X := flipV Z) (w := w) (j := b) (u := v)).mp
    rw [flipV_flipV] at h
    exact h hl
  · exact (lAt_flip_iff hf).mpr (by rwa [flipV_flipV])

end Flip

section Invariant

variable {k : ℕ} (c : Fin n → Bool) (ψ : ConstraintSystem n (2 * k)) (X Y : Var (2 * k))
  (w : List (Fin n))

/-- The closure invariant: old-to-old pairs, lower position to old variable,
old variable to upper position, and lower to upper position. Upper positions
are the sign duals `σ (lowerVar s j)` of lower positions, with roots `σ (lowerRoot s)`. -/
structure Inv (a b : Var (2 * (k + (2 * w.length + 2)))) : Prop where
  oo : ∀ u v, a = lift u → b = lift v → Derives ψ u v
  lo : ∀ s j v, j ≤ w.length → a = lowerVar c X Y w s j → b = lift v →
    UAt ψ (lowerRoot X Y s) w j v
  ou : ∀ s u j, j ≤ w.length → a = lift u → b = flipV (lowerVar c X Y w s j) →
    LAt ψ (flipV (lowerRoot X Y s)) w j u
  lu : ∀ s s' j j', j ≤ w.length → j' ≤ w.length → a = lowerVar c X Y w s j →
    b = flipV (lowerVar c X Y w s' j') →
    Bridge ψ (lowerRoot X Y s) (flipV (lowerRoot X Y s')) w j j'

variable {c ψ X Y w}

private theorem inv_flip (hf : FlipClosed ψ) {a b : Var (2 * (k + (2 * w.length + 2)))}
    (h : Inv c ψ X Y w a b) : Inv c ψ X Y w (flipV b) (flipV a) where
  oo u v hu hv := by
    have ha : a = lift (flipV v) := (eq_flipV_of_flipV_eq hv).trans (flipV_lift v)
    have hb : b = lift (flipV u) := (eq_flipV_of_flipV_eq hu).trans (flipV_lift u)
    simpa only [flipV_flipV] using derives_flip hf (h.oo _ _ ha hb)
  lo s j v hj hu hv := by
    have ha : a = lift (flipV v) := (eq_flipV_of_flipV_eq hv).trans (flipV_lift v)
    have hb : b = flipV (lowerVar c X Y w s j) := eq_flipV_of_flipV_eq hu
    simpa only [flipV_flipV] using (lAt_flip_iff hf).mp (h.ou s (flipV v) j hj ha hb)
  ou s u j hj hu hv := by
    have ha : a = lowerVar c X Y w s j := flipV_injective hv
    have hb : b = lift (flipV u) := (eq_flipV_of_flipV_eq hu).trans (flipV_lift u)
    exact (lAt_flip_iff hf).mpr (h.lo s j (flipV u) hj ha hb)
  lu s s' j j' hj hj' hu hv := by
    have ha : a = lowerVar c X Y w s' j' := flipV_injective hv
    have hb : b = flipV (lowerVar c X Y w s j) := eq_flipV_of_flipV_eq hu
    simpa only [flipV_flipV] using bridge_flip hf (h.lu s' s j' j hj' hj ha hb)

private theorem inv_old_old {u v : Var (2 * k)} (h : Derives ψ u v) :
    Inv c ψ X Y w (lift u) (lift v) where
  oo u' v' hu hv := by
    obtain rfl := lift_injective hu
    obtain rfl := lift_injective hv
    exact h
  lo s j v' hj hu hv := by
    obtain ⟨rfl, rfl⟩ := lowerVar_eq_lift hj hu.symm
    obtain rfl := lift_injective hv
    exact uAt_zero.mpr h
  ou s u' j hj hu hv := by
    obtain ⟨rfl, rfl⟩ := flipV_lowerVar_eq_lift hj hv.symm
    obtain rfl := lift_injective hu
    exact lAt_zero.mpr h
  lu s s' j j' hj hj' hu hv := by
    obtain ⟨rfl, rfl⟩ := lowerVar_eq_lift hj hu.symm
    obtain ⟨rfl, rfl⟩ := flipV_lowerVar_eq_lift hj' hv.symm
    exact bridge_base (uAt_zero.mpr (.refl _)) (lAt_zero.mpr h)

private theorem inv_low_old {s : Bool} {j : ℕ} (hj : j ≤ w.length) {v : Var (2 * k)}
    (h : UAt ψ (lowerRoot X Y s) w j v) : Inv c ψ X Y w (lowerVar c X Y w s j) (lift v) where
  oo u' v' hu hv := by
    obtain ⟨rfl, rfl⟩ := lowerVar_eq_lift hj hu
    obtain rfl := lift_injective hv
    exact uAt_zero.mp h
  lo s' j' v' hj' hu hv := by
    obtain ⟨rfl, hr⟩ := lowerVar_eq_lowerVar hj hj' hu
    obtain rfl := lift_injective hv
    rw [← hr]; exact h
  ou s' u' j' hj' hu hv := by
    obtain ⟨rfl, rfl⟩ := lowerVar_eq_lift hj hu
    obtain ⟨rfl, rfl⟩ := flipV_lowerVar_eq_lift hj' hv.symm
    exact lAt_zero.mpr (uAt_zero.mp h)
  lu s'' s' j'' j' hj'' hj' hu hv := by
    obtain ⟨rfl, hr⟩ := lowerVar_eq_lowerVar hj hj'' hu
    obtain ⟨rfl, rfl⟩ := flipV_lowerVar_eq_lift hj' hv.symm
    rw [← hr]
    exact bridge_base h (lAt_zero.mpr (.refl _))

private theorem inv_old_up (hf : FlipClosed ψ) {s : Bool} {j : ℕ} (hj : j ≤ w.length)
    {u : Var (2 * k)} (h : LAt ψ (flipV (lowerRoot X Y s)) w j u) :
    Inv c ψ X Y w (lift u) (flipV (lowerVar c X Y w s j)) := by
  simpa only [flipV_lift, flipV_flipV] using
    inv_flip hf (inv_low_old hj ((lAt_flip_iff hf).mp h))

private theorem inv_low_up {s s' : Bool} {j j' : ℕ} (hj : j ≤ w.length) (hj' : j' ≤ w.length)
    (h : Bridge ψ (lowerRoot X Y s) (flipV (lowerRoot X Y s')) w j j') :
    Inv c ψ X Y w (lowerVar c X Y w s j) (flipV (lowerVar c X Y w s' j')) where
  oo u' v' hu hv := by
    obtain ⟨rfl, rfl⟩ := lowerVar_eq_lift hj hu
    obtain ⟨rfl, rfl⟩ := flipV_lowerVar_eq_lift hj' hv
    exact lAt_zero.mp (bridge_zero_left h)
  lo s'' j'' v' hj'' hu hv := by
    obtain ⟨rfl, hr⟩ := lowerVar_eq_lowerVar hj hj'' hu
    obtain ⟨rfl, rfl⟩ := flipV_lowerVar_eq_lift hj' hv
    rw [← hr]
    exact bridge_zero_right h
  ou s'' u' j'' hj'' hu hv := by
    obtain ⟨rfl, rfl⟩ := lowerVar_eq_lift hj hu
    obtain ⟨rfl, hr⟩ := lowerVar_eq_lowerVar hj' hj'' (flipV_injective hv)
    rw [← hr]
    exact bridge_zero_left h
  lu s₁ s₂ j₁ j₂ hj₁ hj₂ hu hv := by
    obtain ⟨rfl, hr⟩ := lowerVar_eq_lowerVar hj hj₁ hu
    obtain ⟨rfl, hr'⟩ := lowerVar_eq_lowerVar hj' hj₂ (flipV_injective hv)
    rw [← hr, ← hr']; exact h

private theorem inv_botFiller (q : Bool) (b : Var (2 * (k + (2 * w.length + 2)))) :
    Inv c ψ X Y w (botFiller w q) b where
  oo _ _ hu _ := absurd hu (botFiller_ne_lift q _)
  lo _ _ _ hj hu _ := absurd hu (botFiller_ne_lowerVar q hj)
  ou _ _ _ _ hu _ := absurd hu (botFiller_ne_lift q _)
  lu _ _ _ _ hj _ hu _ := absurd hu (botFiller_ne_lowerVar q hj)

private theorem inv_topFiller (hf : FlipClosed ψ) (q : Bool)
    (a : Var (2 * (k + (2 * w.length + 2)))) :
    Inv c ψ X Y w a (flipV (botFiller w q)) := by
  simpa only [flipV_flipV] using inv_flip hf (inv_botFiller q (flipV a))

private theorem inv_refl (a : Var (2 * (k + (2 * w.length + 2)))) : Inv c ψ X Y w a a where
  oo u v hu hv := by
    obtain rfl := lift_injective (hu.symm.trans hv)
    exact .refl _
  lo s j v hj hu hv := by
    obtain ⟨rfl, rfl⟩ := lowerVar_eq_lift hj (hu.symm.trans hv)
    exact uAt_zero.mpr (.refl _)
  ou s u j hj hu hv := by
    obtain ⟨rfl, rfl⟩ := flipV_lowerVar_eq_lift hj (hv.symm.trans hu)
    exact lAt_zero.mpr (.refl _)
  lu s s' j j' hj hj' hu hv := by
    obtain ⟨rfl, rfl, hr⟩ := lowerVar_eq_flipV_lowerVar hj hj' (hu.symm.trans hv)
    exact bridge_base (uAt_zero.mpr (.refl _)) (lAt_zero.mpr (by rw [← hr]; exact .refl _))

/-- Transitivity through an old variable. -/
private theorem inv_trans_old {a b : Var (2 * (k + (2 * w.length + 2)))} {u : Var (2 * k)}
    (h₁ : Inv c ψ X Y w a (lift u)) (h₂ : Inv c ψ X Y w (lift u) b) : Inv c ψ X Y w a b where
  oo u' v hu hv := (h₁.oo u' u hu rfl).trans (h₂.oo u v rfl hv)
  lo s j v hj hu hv := uAt_trans (h₁.lo s j u hj hu rfl) (h₂.oo u v rfl hv)
  ou s u' j hj hu hv := lAt_trans (h₁.oo u' u hu rfl) (h₂.ou s u j hj rfl hv)
  lu s s' j j' hj hj' hu hv := bridge_base (h₁.lo s j u hj hu rfl) (h₂.ou s' u j' hj' rfl hv)

private theorem mem_fLe_child {ϕ : ConstraintSystem n k}
    {a : Fin n → Var (2 * (k + (2 * w.length + 2)))}
    {u : Var (2 * (k + (2 * w.length + 2)))} (i : Fin n)
    (h : Lit.fLe a u ∈ fourSpineExtension c ϕ X Y w) :
    (∃ a' u', Lit.fLe a' u' ∈ signed c ϕ ∧ a i = lift (a' i) ∧ u = lift u') ∨
      (∃ s j, ∃ hj : j < w.length, w[j] = i ∧ a i = lowerVar c X Y w s (j + 1) ∧
        u = lowerVar c X Y w s j) ∨
      (∃ q, a i = botFiller w q) := by
  rcases mem_fLe h with ⟨a', u', hl', rfl, rfl⟩ | ⟨s, j, hj, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨a', u', hl', rfl, rfl⟩
  · by_cases hi : i = w[j]
    · exact Or.inr (Or.inl ⟨s, j, hj, hi.symm, by rw [hi, linkChildren_self], rfl⟩)
    · exact Or.inr (Or.inr ⟨_, linkChildren_of_ne hi⟩)
  · exact Or.inr (Or.inr ⟨_, rfl⟩)

private theorem mem_leF_child {ϕ : ConstraintSystem n k}
    {v : Var (2 * (k + (2 * w.length + 2)))}
    {b : Fin n → Var (2 * (k + (2 * w.length + 2)))} (i : Fin n)
    (h : Lit.leF v b ∈ fourSpineExtension c ϕ X Y w) :
    (∃ v' b', Lit.leF v' b' ∈ signed c ϕ ∧ v = lift v' ∧ b i = lift (b' i)) ∨
      (∃ s j, ∃ hj : j < w.length, w[j] = i ∧ v = flipV (lowerVar c X Y w s j) ∧
        b i = flipV (lowerVar c X Y w s (j + 1))) ∨
      (∃ q, b i = flipV (botFiller w q)) := by
  rcases mem_fLe_child i (signed_flipClosed c _ (.leF v b) h) with
    ⟨a', u', hl', hbi, hv⟩ | ⟨s, j, hj, hwi, hbi, hv⟩ | ⟨q, hbi⟩
  · exact Or.inl ⟨flipV u', flipV ∘ a', signed_flipClosed c ϕ (.fLe a' u') hl',
      (eq_flipV_of_flipV_eq hv).trans (flipV_lift u'),
      (eq_flipV_of_flipV_eq hbi).trans (flipV_lift (a' i))⟩
  · exact Or.inr (Or.inl ⟨s, j, hj, hwi, eq_flipV_of_flipV_eq hv, eq_flipV_of_flipV_eq hbi⟩)
  · exact Or.inr (Or.inr ⟨q, eq_flipV_of_flipV_eq hbi⟩)

/-- Every derived pair satisfies the four clauses of the closure invariant. -/
theorem derives_inv {ϕ : ConstraintSystem n k} {a b : Var (2 * (k + (2 * w.length + 2)))}
    (h : Derives (fourSpineExtension c ϕ X Y w) a b) : Inv c (signed c ϕ) X Y w a b := by
  have hf := signed_flipClosed c ϕ
  induction h with
  | refl a => exact inv_refl a
  | @trans a m b h₁ h₂ ih₁ ih₂ =>
    rcases variable_cases m with ⟨m', rfl⟩ | hm | hm
    · exact inv_trans_old ih₁ ih₂
    · obtain rfl := derives_into_source h₁ hm; exact ih₂
    · obtain rfl := derives_out_of_sink h₂ hm; exact ih₁
  | @decomp A B u v i hl _ hu ih =>
    rcases mem_fLe_child i hl with ⟨A', u', hl', hAi, rfl⟩ | ⟨s, j, hj, hwi, hAi, rfl⟩ | ⟨q, hAi⟩
    · rcases mem_leF_child i hu with
        ⟨v', B', hu', rfl, hBi⟩ | ⟨s', j', hj', hwi', rfl, hBi⟩ | ⟨q, hBi⟩
      · rw [hAi, hBi]; exact inv_old_old (.decomp i hl' (ih.oo u' v' rfl rfl) hu')
      · subst hwi'; rw [hAi, hBi]
        exact inv_old_up hf (by omega) (lAt_succ hj' (ih.ou s' u' j' hj'.le rfl rfl) hl')
      · rw [hBi]; exact inv_topFiller hf q _
    · rcases mem_leF_child i hu with
        ⟨v', B', hu', rfl, hBi⟩ | ⟨s', j', hj', hwi', rfl, hBi⟩ | ⟨q, hBi⟩
      · subst hwi; rw [hAi, hBi]
        exact inv_low_old (by omega) (uAt_succ hj (ih.lo s j v' hj.le rfl rfl) hu')
      · rw [hAi, hBi]
        exact inv_low_up (by omega) (by omega)
          (bridge_succ hj hj' (hwi.trans hwi'.symm) (ih.lu s s' j j' hj.le hj'.le rfl rfl))
      · rw [hBi]; exact inv_topFiller hf q _
    · rw [hAi]; exact inv_botFiller q _

end Invariant

section Backward

variable {k : ℕ} {c : Fin n → Bool} {ϕ : ConstraintSystem n k} {X Y : Var (2 * k)}
  {w : List (Fin n)}

local notation "ψ" => signed c ϕ

theorem derives_lowerVar_of_uAt (s : Bool) : ∀ j, j ≤ w.length → ∀ v,
    UAt ψ (lowerRoot X Y s) w j v →
    Derives (fourSpineExtension c ϕ X Y w) (lowerVar c X Y w s j) (lift v)
  | 0, _, v, h => by rw [lowerVar_zero]; exact derives_lift (uAt_zero.mp h)
  | j + 1, hj, v, h => by
    unfold UAt at h
    rw [List.take_succ_eq_append_getElem (by omega)] at h
    obtain ⟨z, hz, hp⟩ := UpperAt.factor h
    cases hp with
    | @cons _ z' b _ _ _ hd hl hp =>
      have ih := derives_lowerVar_of_uAt s j (by omega) z hz
      have hstep := Derives.decomp (w[j]'(by omega)) (link_mem (ϕ := ϕ) s (by omega))
        (ih.trans (derives_lift hd)) (lift_mem hl)
      rw [linkChildren_self] at hstep
      exact hstep.trans (derives_lift (upperAt_nil_iff.mp hp))

theorem derives_upperVar_of_lAt (s : Bool) {j : ℕ} (hj : j ≤ w.length)
    {u : Var (2 * k)} (h : LAt ψ (flipV (lowerRoot X Y s)) w j u) :
    Derives (fourSpineExtension c ϕ X Y w) (lift u) (flipV (lowerVar c X Y w s j)) := by
  have hd := derives_flip (signed_flipClosed c (twoSpineExtension c ϕ X Y w))
    (derives_lowerVar_of_uAt s j hj _ ((lAt_flip_iff (signed_flipClosed c ϕ)).mp h))
  rwa [flipV_lift, flipV_flipV] at hd

/-- Descend a lower and an upper spine along a common factor. -/
private theorem derives_descend {s s' : Bool} {a b : ℕ} :
    ∀ d, a + d ≤ w.length → b + d ≤ w.length → (w.drop a).take d = (w.drop b).take d →
      Derives (fourSpineExtension c ϕ X Y w) (lowerVar c X Y w s a)
        (flipV (lowerVar c X Y w s' b)) →
      Derives (fourSpineExtension c ϕ X Y w) (lowerVar c X Y w s (a + d))
        (flipV (lowerVar c X Y w s' (b + d)))
  | 0, _, _, _, h => h
  | d + 1, ha, hb, hw, h => by
    have hw' : (w.drop a).take d = (w.drop b).take d := by
      have := congrArg (List.take d) hw
      simpa [List.take_take] using this
    have ih := derives_descend d (by omega) (by omega) hw' h
    have he : w[a + d]'(by omega) = w[b + d]'(by omega) :=
      getElem_of_take_drop_eq (by omega) ha hb hw
    have hstep := Derives.decomp (w[a + d]'(by omega)) (link_mem (ϕ := ϕ) s (by omega)) ih
      (flip_link_mem (ϕ := ϕ) s' (by omega : b + d < w.length))
    rw [linkChildren_self, Function.comp_apply, he, linkChildren_self] at hstep
    exact hstep

theorem derives_bridge {s s' : Bool} {j j' : ℕ} (hj : j ≤ w.length)
    (hj' : j' ≤ w.length) (h : Bridge ψ (lowerRoot X Y s) (flipV (lowerRoot X Y s')) w j j') :
    Derives (fourSpineExtension c ϕ X Y w) (lowerVar c X Y w s j)
      (flipV (lowerVar c X Y w s' j')) := by
  obtain ⟨a, b, d, rfl, rfl, hw, v, hu, hl⟩ := h
  exact derives_descend d hj hj' hw
    ((derives_lowerVar_of_uAt s a (by omega) v hu).trans
      (derives_upperVar_of_lAt s' (by omega) hl))

end Backward

end DeciNSSE.Spine
