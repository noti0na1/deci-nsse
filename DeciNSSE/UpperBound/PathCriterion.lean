import DeciNSSE.Constraints.Signs
import DeciNSSE.Shortening
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-! # The path criterion for signed variables

All products are relations on signed variables. The same product works at every
level of the word induction. No automaton is constructed. -/

namespace DeciNSSE.UpperBound

open SignDuality
open Shortening
open scoped List

abbrev Relations (k : ℕ) := Var (2 * k) → Var (2 * k) → Prop
abbrev Word (n : ℕ) := List (Fin n)

variable {n k : ℕ} {ψ : ConstraintSystem n (2 * k)} {X Y : Var (2 * k)}
  {u v r s w : Word n}

theorem card_relations (k : ℕ) : Fintype.card (Relations k) = 2 ^ ((2 * k) ^ 2) := by
  simp [Relations, Var, ← pow_mul, sq]

/-- The relational product used for a single step or for a period. -/
def compose (R S : Relations k) : Relations k := fun a b => ∃ c, R a c ∧ S c b

theorem upper_append (ψ : ConstraintSystem n (2 * k)) (u v : Word n) :
    UpperAt ψ (u ++ v) = compose (UpperAt ψ u) (UpperAt ψ v) := by
  funext a b
  exact propext ⟨UpperAt.factor, fun ⟨_, ha, hb⟩ => ha.comp hb⟩

theorem congruent (ψ : ConstraintSystem n (2 * k)) : Congruent (UpperAt ψ) := by
  intro s t u v h₁ h₂
  rw [upper_append, upper_append, h₁, h₂]

/-- Union of the two rows used to test constants and comparisons. -/
def targets (X Y : Var (2 * k)) (R : Relations k) (z : Var (2 * k)) : Prop :=
  R X z ∨ R (flipV Y) z

/-- The image of neither root can contain a forced bottom. -/
def Clear (ψ : ConstraintSystem n (2 * k)) (X Y : Var (2 * k)) (R : Relations k) : Prop :=
  ∀ z, targets X Y R z → ¬ LowerTop ψ (flipV z)

/-- A requirement of top at the root precludes a constructor upper bound. -/
def Final (ψ : ConstraintSystem n (2 * k)) (X : Var (2 * k)) (R : Relations k) : Prop :=
  ∀ z, R X z → ¬ UpperF ψ z

/-- When the second suffix is a prefix of the first, its positive facts persist there. -/
def Compatible (X Y : Var (2 * k)) (R S : Relations k) : Prop :=
  ∀ z, S X z → ¬ targets X Y R (flipV z)

/-- The three tests, including the reflexive case of suffix comparison. -/
structure Checks (ψ : ConstraintSystem n (2 * k)) (X Y : Var (2 * k)) (w : Word n) : Prop where
  clear : ∀ ⦃u⦄, u <+: w → Clear ψ X Y (UpperAt ψ u)
  final : Final ψ X (UpperAt ψ w)
  compare : ∀ ⦃u r v s⦄, u ++ r = w → v ++ s = w → s <+: r →
    Compatible X Y (UpperAt ψ u) (UpperAt ψ v)

/-- The same cuts, indexed by length for computation and truncation. -/
theorem checks_iff_cuts :
    Checks ψ X Y w ↔
      (∀ i ≤ w.length, Clear ψ X Y (UpperAt ψ (w.take i))) ∧ Final ψ X (UpperAt ψ w) ∧
      ∀ i ≤ w.length, ∀ j ≤ w.length, w.drop j <+: w.drop i →
        Compatible X Y (UpperAt ψ (w.take i)) (UpperAt ψ (w.take j)) := by
  constructor
  · intro h
    exact ⟨fun i _ => h.clear (List.take_prefix i w), h.final,
      fun i _ j _ hp => h.compare (List.take_append_drop i w) (List.take_append_drop j w) hp⟩
  · rintro ⟨hf, he, hc⟩
    refine ⟨?_, he, ?_⟩
    · intro u hu
      rw [List.prefix_iff_eq_take.mp hu]
      exact hf _ hu.length_le
    · intro u r v s hr hs hp
      have hu : u <+: w := ⟨r, hr⟩
      have hv : v <+: w := ⟨s, hs⟩
      rw [List.prefix_iff_eq_take.mp hu, List.prefix_iff_eq_take.mp hv]
      apply hc _ hu.length_le _ hv.length_le
      rwa [show w.drop v.length = s by rw [← hs, List.drop_left],
        show w.drop u.length = r by rw [← hr, List.drop_left]]

theorem Final.empty (h : Final ψ X (UpperAt ψ u)) (hne : v ≠ []) (z) :
    ¬ UpperAt ψ (u ++ v) X z := by
  intro h'
  obtain ⟨x, hx, hz⟩ := UpperAt.factor h'
  cases v with
  | nil => contradiction
  | cons a v =>
    cases hz with
    | cons hd hl _ => exact h _ hx ⟨_, _, hl, hd⟩

theorem Checks.keep {p : Plan (Fin n)} (h : Checks ψ X Y (original p))
    (hk : Keeps (UpperAt ψ) [] p) (hp : Reflects p) : Checks ψ X Y (letters p) := by
  have keep {q : Plan (Fin n)} (hq : q <+: p) : UpperAt ψ (original q) = UpperAt ψ (letters q) := by
    obtain ⟨_, rfl⟩ := hq
    exact (keeps_append.mp hk).1.whole (congruent ψ)
  constructor
  · intro u hu
    obtain ⟨q, hq, rfl⟩ := List.prefix_map_iff.mp hu
    change Clear ψ X Y (UpperAt ψ (letters q))
    rw [← keep hq]
    exact h.clear (hq.flatMap _)
  · rw [← hk.whole (congruent ψ)]
    exact h.final
  · intro u r v s hur hvs hsr
    obtain ⟨a, b, hab, rfl, rfl⟩ := List.map_eq_append_iff.mp hur.symm
    obtain ⟨e, f, hef, rfl, rfl⟩ := List.map_eq_append_iff.mp hvs.symm
    change Compatible X Y (UpperAt ψ (letters a)) (UpperAt ψ (letters e))
    rw [← keep ⟨b, hab.symm⟩, ← keep ⟨f, hef.symm⟩]
    exact h.compare (original_append a b ▸ congrArg original hab.symm)
      (original_append e f ▸ congrArg original hef.symm)
      (hp ⟨e, hef.symm⟩ ⟨a, hab.symm⟩ hsr)

theorem Checks.extend (h : Checks ψ X Y w) (hw : w <+: v)
    (hclear : ∀ ⦃u⦄, u <+: v → Clear ψ X Y (UpperAt ψ u)) : Checks ψ X Y v := by
  rw [checks_iff_cuts]
  refine ⟨fun i _ => hclear (List.take_prefix ..), ?_, ?_⟩
  · obtain ⟨t, rfl⟩ := hw
    by_cases he : t = []
    · simpa [he] using h.final
    · exact fun z hz => (h.final.empty he z hz).elim
  · intro i hi j hj hp
    have hij : i ≤ j := by
      have := hp.length_le
      simp only [List.length_drop] at this
      omega
    by_cases hl : j ≤ w.length
    · have hh := comparison_take hij hl hp
      rw [← List.prefix_iff_eq_take.mp hw] at hh
      have h' := (checks_iff_cuts.mp h).2.2 i (hij.trans hl) j hl hh
      rwa [List.prefix_iff_eq_take.mp hw, List.take_take, List.take_take,
        Nat.min_eq_left hl, Nat.min_eq_left (hij.trans hl)] at h'
    · obtain ⟨t, ht⟩ := List.prefix_of_prefix_length_le hw (List.take_prefix j v) (by simp; omega)
      rw [← ht]
      have hne : t ≠ [] := by
        rintro rfl
        have he := congrArg List.length ht
        simp [hj] at he
        omega
      exact fun z hz => (h.final.empty hne z hz).elim

/-- Every link in a suffix chain of a maximal witness consumes a distinct variable. -/
theorem Checks.height (h : Checks ψ X Y w)
    (maximal : ∀ a, ¬ Clear ψ X Y (UpperAt ψ (w ++ [a]))) : HeightLE w (2 * k) := by
  classical
  intro m s hs hstep
  choose u hu using (fun i (hi : i ≤ m) => hs i hi)
  have next (i : Fin m) : ∃ a, s i ++ [a] <+: s (i.val + 1) := by
    obtain ⟨⟨t, he⟩, hn⟩ := hstep i i.isLt
    cases t with
    | nil => simp at he; contradiction
    | cons a t => exact ⟨a, t, by simpa using he⟩
  let z (i : Fin m) := u i i.isLt.le
  have below (i j : Fin m) (hij : i < j) : s (i.val + 1) <+: s j := by
    have aux (t : ℕ) (hl : i.val + 1 ≤ t) (ht : t ≤ m) : s (i.val + 1) <+: s t := by
      induction t, hl using Nat.le_induction with
      | base => exact List.prefix_refl _
      | succ t _ ih => exact (ih (by omega)).trans (hstep t ht).1
    exact aux j hij j.isLt.le
  have exclusive (i : Fin m) : ∃ v, targets X Y (UpperAt ψ (z i)) v ∧
      ∀ j : Fin m, i < j → ¬ targets X Y (UpperAt ψ (z j)) v := by
    obtain ⟨a, ha⟩ := next i
    have bad := maximal a
    unfold Clear targets at bad
    push Not at bad
    obtain ⟨q, hq, htop⟩ := bad
    have hz : z i ++ s i = w := hu i i.isLt.le
    rw [← hz, List.append_assoc] at hq
    obtain ⟨v, hv, hsuf⟩ : ∃ v, targets X Y (UpperAt ψ (z i)) v ∧
        UpperAt ψ (s i ++ [a]) v q := by
      rcases hq with hq | hq
      · obtain ⟨v, hv, hs⟩ := hq.factor; exact ⟨v, Or.inl hv, hs⟩
      · obtain ⟨v, hv, hs⟩ := hq.factor; exact ⟨v, Or.inr hv, hs⟩
    refine ⟨v, hv, ?_⟩
    intro j hij hj
    obtain ⟨t, ht⟩ := ha.trans (below i j hij)
    have hp : z j ++ (s i ++ [a]) <+: w :=
      ⟨t, by rw [List.append_assoc, ht]; exact hu j j.isLt.le⟩
    exact h.clear hp q (hj.imp (·.comp hsuf) (·.comp hsuf)) htop
  choose f hf using exclusive
  have inj : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with hij | hij | hij
    · exact ((hf i).2 j hij (he.symm ▸ (hf j).1)).elim
    · exact hij
    · exact ((hf j).2 i hij (he ▸ (hf i).1)).elim
  simpa [Var] using Fintype.card_le_of_injective f inj

end DeciNSSE.UpperBound
