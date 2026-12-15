import DeciNSSE.UpperBound.Seeds
import DeciNSSE.Constraints.Safety
import DeciNSSE.Satisfiability.VarianceShape

/-! # From a table of signed facts to an actual tree solution

The table need not respect persistence outside the witnessing path. Trimming can
only remove comparisons below a leaf. This works for the finite completion too.
-/

namespace DeciNSSE.UpperBound

open SignDuality
open scoped List

variable {n k : ℕ} {ψ : ConstraintSystem n (2 * k)} {X Y z t : Var (2 * k)}
  {i : Fin n} {u v w : Word n} {T : Facts n k}
  {ϕ : ConstraintSystem n k} {c : Fin n → Bool}

/-- The local conditions needed before trimming a table at its first leaves. -/
structure Legal (ψ : ConstraintSystem n (2 * k)) (T : Facts n k) : Prop where
  consistent : ∀ ⦃v z⦄, T v z → ¬ T v (flipV z)
  constant : ∀ ⦃z⦄, Lit.eqTop z ∈ ψ → T [] z
  root : ∀ ⦃z⦄, T [] z → ¬ UpperF ψ z
  forward : Forward ψ T
  backward : ∀ ⦃i v z t⦄, T v t → UpperAt ψ [i] (flipV z) (flipV t) → T (i :: v) z

theorem Checks.legal (h : Checks ψ X Y w) (hf : FlipClosed ψ) (hd : ¬ LabelClash ψ) :
    Legal ψ (solution ψ X w) where
  consistent := fun _ _ => solution_consistent hf hd h
  constant := fun z hz => close_base (Or.inl ⟨z, hz, .refl _⟩)
  root := fun _ => solution_root hd h
  forward := solution_forward hf hd h
  backward := fun _ _ _ _ ht he => Or.inr ⟨_, he, ht⟩

open Classical in
noncomputable def value (T : Facts n k) (z : Var (2 * k)) (v : Word n) : Label :=
  if T v z then .top else if T v (flipV z) then .bot else .f

@[simp] theorem value_top : value T z v = .top ↔ T v z := by
  unfold value; split_ifs <;> simp_all

@[simp] theorem value_mid : value T z v = .f ↔ ¬ T v z ∧ ¬ T v (flipV z) := by
  unfold value; split_ifs <;> simp_all

theorem Legal.bot (h : Legal ψ T) : value T z v = .bot ↔ T v (flipV z) := by
  by_cases ht : T v z
  · simp [value, ht, h.consistent ht]
  · simp [value, ht]

theorem Legal.flip (h : Legal ψ T) (z : Var (2 * k)) (v : Word n) :
    value T (flipV z) v = Label.flip true (value T z v) := by
  by_cases ht : T v z
  · simp [value, ht, h.consistent ht, Label.flip]
  · by_cases hb : T v (flipV z) <;> simp [value, ht, hb, Label.flip]

theorem Legal.mono (h : Legal ψ T) (he : UpperAt ψ [i] z t) :
    value T z (i :: v) ≤ value T t v := by
  by_cases ht : T (i :: v) z
  · rw [value_top.mpr ht, value_top.mpr (h.forward ht he)]
  by_cases hb : T v (flipV t)
  · have hh : T (i :: v) (flipV z) := h.backward hb (by simpa using he)
    rw [h.bot.mpr hh]
    exact Label.bot_le _
  simp only [value, ht, hb, ite_false]
  split_ifs <;> decide

open Classical in
noncomputable def trim (f : Word n → Label) : Tree n where
  fn v := if Active f v then some (f v) else none
  wf := by
    constructor
    · simp
    · intro u i
      by_cases ha : Active f u <;> simp [active_append_singleton, ha]

open Classical in

theorem trim_fn (f : Word n → Label) (v) :
    (trim f).fn v = if Active f v then some (f v) else none := rfl

theorem trim_label {f : Word n → Label} {l} (hf : (trim f).fn v = some l) : l = f v := by
  rw [trim_fn] at hf
  split at hf
  · exact (Option.some.inj hf).symm
  · contradiction

noncomputable def tree (T : Facts n k) (z : Var (2 * k)) := trim (value T z)

theorem Legal.dual (h : Legal ψ T) (z : Var (2 * k)) : tree T (flipV z) = (tree T z).dual := by
  ext u
  have eq : Active (value T (flipV z)) u ↔ Active (value T z) u := by
    simp only [Active, h.flip, Label.flip_eq_f]
  simp [tree, trim_fn, eq, h.flip]

theorem Legal.upper (h : Legal ψ T) {b : Fin n → Var (2 * k)} (hu : Lit.leF z b ∈ ψ) :
    tree T z ≤ Tree.node (tree T ∘ b) := by
  intro v a d ha hd
  rw [trim_label ha]
  cases v with
  | nil =>
    have he : d = .f := (Option.some.inj hd).symm
    have ht : ¬ T [] z := fun ht => h.root ht ⟨z, b, hu, .refl _⟩
    rw [he]; unfold value; split_ifs <;> simp_all
  | cons i v =>
    rw [trim_label (show (trim (value T (b i))).fn v = some d from hd)]
    exact h.mono (.cons (.refl _) hu (.nil (.refl _)))

theorem Legal.sat (h : Legal ψ T) (hf : FlipClosed ψ) : Covariant.Sat (tree T) ψ := by
  intro l hl
  have top {z} (hz : Lit.eqTop z ∈ ψ) : tree T z = Tree.top := by
    apply (Tree.root_eq_top_iff _).mp
    simp [tree, trim_fn, h.constant hz]
  cases l with
  | leF => exact h.upper hl
  | fLe a x =>
    have hh : tree T (flipV x) ≤ Tree.node (tree T ∘ (flipV ∘ a)) :=
      h.upper (hf _ hl)
    simpa only [Covariant.holds, h.dual, Function.comp_def, ← dual_node, dual_le_iff] using hh
  | eqTop => exact top hl
  | eqBot x =>
    have hh : tree T (flipV x) = Tree.top := top (hf _ hl)
    simpa only [Covariant.holds, h.dual, dual_eq_top] using hh

noncomputable def decode (c : Fin n → Bool) (T : Facts n k) : Var k → Tree n :=
  fun x => Tree.normalize c false (tree T (sv x false))

theorem Legal.decode_eq (h : Legal ψ T) (c : Fin n → Bool) :
    normalized c (decode c T) = tree T := by
  funext z
  obtain ⟨x, s, rfl⟩ := sv_cases z
  cases s
  · simp [decode]
  · simpa [decode] using (h.dual (sv x false)).symm

theorem Legal.decoded (h : Legal (signed c ϕ) T) : Sat c (decode c T) ϕ := by
  rw [sat_iff_signed, h.decode_eq]
  exact h.sat (signed_flipClosed c ϕ)

end DeciNSSE.UpperBound
