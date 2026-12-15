import DeciNSSE.UpperBound.Countermodel
import DeciNSSE.Semantics.Characterization
import Mathlib.Data.Set.Finite.List

/-! # The suffix construction gives a regular countermodel

The label information for `u ++ v` depends only on `u`, the top set at `v`,
and at most the first `w.length` letters of `v`. This gives finitely many
residual functions in `v`. -/

namespace DeciNSSE.UpperBound

open Characterization
open scoped List

variable {n k : ℕ} {ψ : ConstraintSystem n (2 * k)} {X Y : Var (2 * k)}
  {u v w r : Word n} {ϕ : ConstraintSystem n k} {c : Fin n → Bool}

private theorem seed_take (ψ : ConstraintSystem n (2 * k)) (X : Var (2 * k)) (u v w : Word n) :
    seeds ψ X w (u ++ v) = seeds ψ X w (u ++ v.take w.length) := by
  funext z
  apply propext
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨a, s, ha, hs, h⟩
    have le : s.length ≤ w.length := by rw [← ha, List.length_append]; omega
    have ht := hs.take s.length
    rw [List.take_length, List.take_append] at ht
    refine ⟨a, s, ha, ht.trans ?_, h⟩
    have hh := List.take_prefix s.length (u ++ v.take w.length)
    rwa [List.take_append, List.take_take, Nat.min_eq_left (by omega)] at hh
  · rintro ⟨a, s, ha, hs, h⟩
    exact ⟨a, s, ha, hs.trans (List.prefix_append_right_inj u |>.mpr (List.take_prefix _ _)), h⟩

private theorem summary_eq (hu : v.take w.length = r.take w.length)
    (ht : solution ψ X w v = solution ψ X w r) (a : Word n) :
    solution ψ X w (a ++ v) = solution ψ X w (a ++ r) := by
  induction a with
  | nil => exact ht
  | cons i a ih =>
    have h := seed_take ψ X (i :: a) v w
    rw [hu, ← seed_take] at h
    funext z
    exact propext (or_congr (congrFun h z ▸ Iff.rfl) (by
      change (∃ t, UpperAt ψ [i] _ _ ∧ solution ψ X w (a ++ v) t) ↔
        (∃ t, UpperAt ψ [i] _ _ ∧ solution ψ X w (a ++ r) t)
      rw [ih]))

private theorem trimmed_append {f : Word n → Label} (h : Active f u) (v : Word n) :
    (trim f).fn (u ++ v) = (trim (fun r => f (u ++ r))).fn v := by
  have ha : Active f (u ++ v) ↔ Active (fun r => f (u ++ r)) v := by
    induction v using List.reverseRecOn with
    | nil => simp [h]
    | append_singleton v i ih =>
      rw [← List.append_assoc, active_append_singleton, active_append_singleton, ih]
  rw [trim_fn, trim_fn]
  split_ifs <;> first | rfl | grind

private theorem pol_append (c : Fin n → Bool) (u v : Word n) :
    polarity c (u ++ v) = Bool.xor (polarity c u) (polarity c v) := by
  induction u with
  | nil => simp
  | cons a u ih => simp only [List.cons_append, polarity_cons, ih, Bool.xor_assoc]

theorem regular_solution (c : Fin n → Bool) (ψ : ConstraintSystem n (2 * k))
    (X : Var (2 * k)) (w : Word n) (x : Var k) :
    ∃ g : TreeGraph n, g.unfold = decode c (solution ψ X w) x := by
  classical
  let S := {v : Word n | v.length ≤ w.length}
  let _ : Fintype S := (List.finite_length_le (Fin n) w.length).fintype
  let D := S × (Var (2 * k) → Prop)
  let key : Word n → D := fun v => (⟨v.take w.length, by simp [S]⟩, solution ψ X w v)
  let out (u : Word n) (d : D) (z : Var (2 * k)) :=
    ∃ v, key v = d ∧ solution ψ X w (u ++ v) z
  have correct (u v : Word n) : out u (key v) = solution ψ X w (u ++ v) := by
    funext z
    apply propext
    refine ⟨?_, fun h => ⟨v, rfl, h⟩⟩
    rintro ⟨r, hr, hz⟩
    have h₁ : r.take w.length = v.take w.length := congrArg (fun d : D => d.1.val) hr
    have h₂ : solution ψ X w r = solution ψ X w v := congrArg Prod.snd hr
    rwa [← summary_eq h₁ h₂]
  let build (b : Bool × (D → Var (2 * k) → Prop)) :=
    Tree.normalize c b.1 (tree (fun v => b.2 (key v)) (sv x false))
  apply (unfold_range_iff _).mpr
  apply (Set.finite_range build).subset
  rintro t ⟨u, hu⟩
  refine ⟨(polarity c u, out u), ?_⟩
  have hdom := (Tree.subtree_isSome_iff ..).mp (by rw [hu]; rfl)
  rw [decode, normalize_domain, tree, trim_fn] at hdom
  split at hdom
  case isFalse => contradiction
  case isTrue ha =>
    apply Tree.ext
    funext v
    rw [Tree.subtree_fn hu]
    simp only [decode, build, normalize_fn, tree, correct, Bool.false_xor, pol_append,
      trimmed_append ha]
    rfl

theorem regular_countermodel (hs : Satisfiable c ϕ) (pass : Checks (signed c ϕ) X Y w) :
    ∃ σ : Var k → TreeGraph n, Sat c (TreeGraph.unfold ∘ σ) ϕ ∧
      Separates c (TreeGraph.unfold ∘ σ) X Y w := by
  have h := pass.legal (SignDuality.signed_flipClosed c ϕ) (signed_not_labelClash hs)
  choose σ hσ using regular_solution c (signed c ϕ) X w
  have he : TreeGraph.unfold ∘ σ = decode c (solution (signed c ϕ) X w) := funext hσ
  exact ⟨σ, by rw [he]; exact h.decoded, by rw [he]; exact h.separates (fun _ _ => rfl) pass⟩

end DeciNSSE.UpperBound
