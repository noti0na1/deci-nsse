import DeciNSSE.UpperBound.PathCriterion

/-! # Computing positive path facts by adding the prescribed suffixes as seeds

A seed at a word asks for top there and on all its extensions.
Forward closure is already built into the seeds. A single right-to-left
recursion adds all consequences of the opposite inequalities. -/

namespace DeciNSSE.UpperBound

open SignDuality
open scoped List

abbrev Facts (n k : ℕ) := Word n → Var (2 * k) → Prop

variable {n k : ℕ} {ψ : ConstraintSystem n (2 * k)} {X Y z t : Var (2 * k)}
  {i : Fin n} {u v w : Word n} {P : Facts n k}

/-- All prescribed constants and all suffix obligations that persist to the given word. -/
def seeds (ψ : ConstraintSystem n (2 * k)) (X : Var (2 * k)) (w : Word n) : Facts n k :=
  fun v z => LowerTop ψ z ∨ ∃ u s, u ++ s = w ∧ s <+: v ∧ UpperAt ψ u X z

/-- One disjointness test per cut. The executable version expands the union
of seeds into a constant test and a comparison with each matching suffix. -/
theorem checks_iff_seeds :
    Checks ψ X Y w ↔ Final ψ X (UpperAt ψ w) ∧
      ∀ ⦃u v⦄, u ++ v = w → ∀ ⦃z⦄, seeds ψ X w v z → ¬ targets X Y (UpperAt ψ u) (flipV z) := by
  constructor
  · refine fun h => ⟨h.final, ?_⟩
    rintro u v hu z (hf | ⟨a, s, ha, hs, hx⟩) ht
    · exact h.clear ⟨v, hu⟩ _ ht (by rwa [flipV_flipV])
    · exact h.compare hu ha hs z hx ht
  · rintro ⟨he, hd⟩
    refine ⟨?_, he, ?_⟩
    · rintro u ⟨v, hu⟩ z ht hf
      exact hd hu (Or.inl hf) (by rwa [flipV_flipV])
    · intro u v a s hu ha hs z hx
      exact hd hu (Or.inr ⟨a, s, ha, hs, hx⟩)

/-- Propagate top backwards along the opposite edge. -/
def close (ψ : ConstraintSystem n (2 * k)) (P : Facts n k) : Facts n k
  | [], z => P [] z
  | i :: v, z => P (i :: v) z ∨ ∃ t, UpperAt ψ [i] (flipV z) (flipV t) ∧ close ψ P v t

def solution (ψ : ConstraintSystem n (2 * k)) (X : Var (2 * k)) (w : Word n) :=
  close ψ (seeds ψ X w)

theorem cancellation (hf : FlipClosed ψ) (hz : UpperAt ψ [i] (flipV z) (flipV t))
    {y} (hy : UpperAt ψ [i] z y) : Derives ψ t y := by
  have hl : LowerAt ψ [i] t z := (lowerAt_flip_iff hf).mp hz
  exact upperAt_nil_iff.mp (hl.decompose_upper (π' := []) hy)

theorem close_base (h : P v z) : close ψ P v z := by
  cases v with
  | nil => exact h
  | cons => exact Or.inl h

theorem solution_up (hf : FlipClosed ψ) (hz : solution ψ X w v z) (ht : Derives ψ z t) :
    solution ψ X w v t := by
  by_cases h : seeds ψ X w v z
  · apply close_base
    rcases h with ⟨p, hp, hz⟩ | ⟨u, s, hu, hs, hz⟩
    · exact Or.inl ⟨p, hp, hz.trans ht⟩
    · exact Or.inr ⟨u, s, hu, hs, by simpa using hz.comp (UpperAt.nil ht)⟩
  · cases v with
    | nil => exact (h hz).elim
    | cons i v =>
      obtain ⟨p, hp, hz⟩ := Or.resolve_left hz h
      exact Or.inr ⟨p, UpperAt.trans_left (derives_flip hf ht) hp, hz⟩

theorem solution_persistent (h : solution ψ X w u z) (hp : u <+: v) :
    solution ψ X w v z := by
  have grow {u v} {z} (he : seeds ψ X w u z) (hp : u <+: v) : solution ψ X w v z := by
    apply close_base
    rcases he with he | ⟨a, b, hab, hb, h⟩
    · exact Or.inl he
    · exact Or.inr ⟨a, b, hab, hb.trans hp, h⟩
  induction u generalizing z v with
  | nil => exact grow h hp
  | cons i u ih =>
    rcases (show seeds ψ X w (i :: u) z ∨ _ from h) with he | ⟨t, ht, h'⟩
    · exact grow he hp
    · obtain ⟨r, rfl⟩ := hp
      exact Or.inr ⟨t, ht, ih h' (List.prefix_append ..)⟩

theorem solution_root (hd : ¬ LabelClash ψ) (h : Checks ψ X Y w)
    (hz : solution ψ X w [] z) : ¬ UpperF ψ z := by
  rcases (show seeds ψ X w [] z from hz) with hl | ⟨u, s, hu, hs, hz⟩
  · exact fun he => hd ⟨z, Or.inr (Or.inl ⟨hl, he⟩)⟩
  · rw [List.prefix_nil.mp hs, List.append_nil] at hu
    exact h.final z (hu ▸ hz)

/-- Consume a matching letter on both the word and the path of upper bounds. -/
def Forward (ψ : ConstraintSystem n (2 * k)) (P : Facts n k) : Prop :=
  ∀ ⦃i v z t⦄, P (i :: v) z → UpperAt ψ [i] z t → P v t

private theorem seeds_forward (hd : ¬ LabelClash ψ) (h : Checks ψ X Y w) :
    Forward ψ (seeds ψ X w) := by
  rintro i v z t (hl | ⟨u, s, hu, hs, htop⟩) ht
  · cases ht with
    | cons hd' hb _ => exact (hd ⟨z, Or.inr (Or.inl ⟨hl, _, _, hb, hd'⟩)⟩).elim
  · cases s with
    | nil =>
      rw [List.append_nil] at hu
      exact (h.final.empty (v := [i]) (by simp) t ((hu ▸ htop : UpperAt ψ w X z).comp ht)).elim
    | cons j s =>
      obtain ⟨rfl, hpre⟩ := List.cons_prefix_cons.mp hs
      exact Or.inr ⟨u++[j], s, by simpa using hu, hpre, htop.comp ht⟩

theorem solution_forward (hf : FlipClosed ψ) (hd : ¬ LabelClash ψ)
    (h : Checks ψ X Y w) : Forward ψ (solution ψ X w) := by
  intro i v z t hz ht
  rcases (show seeds ψ X w (i :: v) z ∨ _ from hz) with hs | ⟨p, hp, hprev⟩
  · exact close_base (seeds_forward hd h hs ht)
  · exact solution_up hf hprev (cancellation hf hp ht)

/-- Backward closure cannot create a conflict with a forward-closed table.
A conflict at a newly added fact would already occur one letter closer to the root. -/
theorem Forward.avoids {Q : Facts n k} (step : Forward ψ Q)
    (base : ∀ ⦃v z⦄, P v z → Q v (flipV z) → False)
    (hp : close ψ P v z) (hq : Q v (flipV z)) : False := by
  induction v generalizing z with
  | nil => exact base hp hq
  | cons i v ih =>
    rcases hp with hs | ⟨t, ht, hp⟩
    · exact base hs hq
    · exact ih hp (step hq ht)

private theorem seed_consistent (hf : FlipClosed ψ) (hd : ¬ LabelClash ψ)
    (h : Checks ψ X Y w) (hz : seeds ψ X w v z) (hb : seeds ψ X w v (flipV z)) : False := by
  have cut := (checks_iff_seeds.mp h).2
  rcases hz with hfz | ⟨u, r, hur, hr, hz⟩ <;> rcases hb with hfb | ⟨a, s, has, hs, hb⟩
  · obtain ⟨q, hq, hqb⟩ := hfb
    have he := derives_flip hf hqb
    rw [flipV_flipV] at he
    exact hd ⟨z, Or.inl ⟨hfz, flipV q, hf _ hq, he⟩⟩
  · exact cut has (Or.inl hfz) (Or.inl hb)
  · exact cut hur (Or.inl hfb) (by rw [flipV_flipV]; exact Or.inl hz)
  · rcases le_total r.length s.length with hl | hl
    · exact cut has (Or.inr ⟨u, r, hur, List.prefix_of_prefix_length_le hr hs hl, hz⟩) (Or.inl hb)
    · exact cut hur (Or.inr ⟨a, s, has, List.prefix_of_prefix_length_le hs hr hl, hb⟩)
        (by rw [flipV_flipV]; exact Or.inl hz)

theorem solution_consistent (hf : FlipClosed ψ) (hd : ¬ LabelClash ψ)
    (h : Checks ψ X Y w) (hz : solution ψ X w v z) : ¬ solution ψ X w v (flipV z) := by
  intro hb
  apply (solution_forward hf hd h).avoids _ hz hb
  intro u p hp ho
  exact (seeds_forward hd h).avoids (fun _ _ => seed_consistent hf hd h) ho (by simpa using hp)

theorem solution_x (ψ : ConstraintSystem n (2 * k)) (X : Var (2 * k)) (w : Word n) :
    solution ψ X w w X :=
  close_base (Or.inr ⟨[], w, rfl, List.prefix_refl _, UpperAt.nil (.refl _)⟩)

theorem solution_y (h : Checks ψ X Y w) : ¬ solution ψ X w w Y := by
  let Q : Facts n k := fun v z => ∃ u, u ++ v = w ∧ UpperAt ψ u (flipV Y) z
  have step : Forward ψ Q := by
    rintro i v z t ⟨u, hu, hz⟩ ht
    exact ⟨u ++ [i], by simpa using hu, hz.comp ht⟩
  intro hy
  refine step.avoids ?_ hy ⟨[], rfl, .nil (.refl _)⟩
  rintro v z hp ⟨u, hu, hz⟩
  exact (checks_iff_seeds.mp h).2 hu hp (Or.inr hz)

end DeciNSSE.UpperBound
