import DeciNSSE.UpperBound.Decision

/-! # The path criterion for lower-bound constructions

The tiling and long-witness constructions describe their edges by upper and
lower literals. Convert the second signed row to lower bounds by sign duality.
Equal cuts reduce to readiness. Distinct cuts can also give self-conflicts.
-/

namespace DeciNSSE.LowerBound

open UpperBound SignDuality
open scoped List

variable {n K k : ℕ}

/-- Readiness along a path: an upper bound of `X` is bottom, a lower bound of `Y` is
top, or an upper bound of `X` is a lower bound of `Y`. -/
def ReadyAt (ψ : ConstraintSystem n K) (X Y : Var K) (π : List (Fin n)) : Prop :=
  (∃ v, UpperAt ψ π X v ∧ Lit.eqBot v ∈ ψ) ∨ (∃ v, LowerAt ψ π v Y ∧ Lit.eqTop v ∈ ψ) ∨
    ∃ v, UpperAt ψ π X v ∧ LowerAt ψ π v Y

/-- The letter-free child condition along a path: an upper bound of `X` carries an
upper constructor literal. -/
def ChildAt (ψ : ConstraintSystem n K) (X : Var K) (π : List (Fin n)) : Prop :=
  ∃ v, UpperAt ψ π X v ∧ ∃ b, Lit.leF v b ∈ ψ

/-- An event occurs along the word: readiness at a cut, the child condition at the end,
or a comparison `(s, e)` with a cross admission (a lower bound of `Y` at `s` is an upper
bound of `X` at `e`) or a self admission (an upper bound of `X` at `s` is the sign flip
of one at `e`). -/
def Occurs (ψ : ConstraintSystem n (2 * k)) (X Y : Var (2 * k)) (w : List (Fin n)) : Prop :=
  (∃ j ≤ w.length, ReadyAt ψ X Y (w.take j)) ∨ ChildAt ψ X w ∨
    ∃ s e, s < e ∧ e ≤ w.length ∧ w.drop e <+: w.drop s ∧
      ((∃ v, LowerAt ψ (w.take s) v Y ∧ UpperAt ψ (w.take e) X v) ∨
        ∃ v, UpperAt ψ (w.take s) X v ∧ UpperAt ψ (w.take e) X (flipV v))

variable {ψ : ConstraintSystem n (2 * k)} {X Y : Var (2 * k)}
variable {u w : Word n} {c : Fin n → Bool}

/-- The two rows already include closure consequences, so literal roots suffice. -/
private theorem clear_iff (hf : FlipClosed ψ) :
    Clear ψ X Y (UpperAt ψ u) ↔
      (∀ z, UpperAt ψ u X z → Lit.eqBot z ∉ ψ) ∧
      (∀ z, LowerAt ψ u z Y → Lit.eqTop z ∉ ψ) := by
  constructor
  · intro h
    constructor
    · exact fun z hz hb => h z (Or.inl hz) ⟨_, hf _ hb, .refl _⟩
    · intro z hz ht
      exact h _ (Or.inr (lowerAt_flip hf hz)) (by rw [flipV_flipV]; exact ⟨_, ht, .refl _⟩)
  · rintro ⟨bot, top⟩ z (hz | hz) ⟨a, ha, hd⟩
    · have h := derives_flip hf hd
      rw [flipV_flipV] at h
      exact bot _ (by simpa using hz.comp (UpperAt.nil h)) (hf _ ha)
    · have h := upperAt_flip hf hz
      rw [flipV_flipV] at h
      exact top a (by simpa using (LowerAt.nil hd).comp h) ha

private theorem final_iff :
    Final ψ X (UpperAt ψ w) ↔ ¬ ChildAt ψ X w := by
  constructor
  · rintro h ⟨z, hz, b, hb⟩
    exact h z hz ⟨z, b, hb, .refl _⟩
  · rintro h z hz ⟨v, b, hb, hd⟩
    exact h ⟨v, by simpa using hz.comp (UpperAt.nil hd), b, hb⟩

/-- A row at a single cut has just one polarity, so self-conflicts need distinct cuts. -/
private theorem same_cut (hc : SignCoherent c ψ) {z} (hz : UpperAt ψ u X z) :
    ¬ UpperAt ψ u X (flipV z) := by
  intro ho
  have h := (Signs.upperAt_sign hc ho).trans (Signs.upperAt_sign hc hz).symm
  simp at h

/-- Negating the three kinds of events recovers the path criterion. -/
theorem no_event_iff_checks (hf : FlipClosed ψ) (hc : SignCoherent c ψ) :
    (¬ Occurs ψ X Y w) ↔ Checks ψ X Y w := by
  rw [checks_iff_cuts, final_iff]
  simp only [Occurs, ReadyAt, not_or, not_exists, not_and, clear_iff hf]
  constructor
  · rintro ⟨ready, last, compare⟩
    refine ⟨fun i hi => ⟨(ready i hi).1, (ready i hi).2.1⟩, last, ?_⟩
    intro i hi j hj hp z hz conflict
    have hij : i ≤ j := by
      have := hp.length_le
      simp only [List.length_drop] at this
      omega
    rcases hij.eq_or_lt with rfl | lt
    · exact conflict.elim (same_cut hc hz)
        (fun h => (ready i hi).2.2 z hz ((lowerAt_flip_iff hf).mp h))
    · have h := compare i j lt hj hp
      exact conflict.elim
        (fun ho => h.2 _ ho (by simpa using hz))
        (fun hl => h.1 z ((lowerAt_flip_iff hf).mp hl) hz)
  · rintro ⟨clear, last, compare⟩
    refine ⟨fun i hi => ⟨(clear i hi).1, (clear i hi).2, ?_⟩, last, ?_⟩
    · intro z hz hl
      exact compare i hi i hi (List.prefix_refl _) z hz (Or.inr (lowerAt_flip hf hl))
    · intro i j lt hj hp
      have h := compare i (lt.le.trans hj) j hj hp
      exact ⟨fun z hl hz => h z hz (Or.inr (lowerAt_flip hf hl)),
        fun z hz ho => h _ ho (Or.inl (by simpa using hz))⟩

/-- On either side, the Boolean path test passes exactly in the absence of events. -/
theorem sideB_iff_no_event {ϕ : ConstraintSystem n k} {x y : Var k} {θ : Side} :
    sideB c ϕ x y θ w = true ↔
      ¬ Occurs (signed c ϕ) (sideQuery x y θ).1 (sideQuery x y θ).2 w :=
  checkPath_iff.trans
    (no_event_iff_checks (signed_flipClosed c ϕ) (signed_signCoherent c ϕ)).symm

end DeciNSSE.LowerBound
