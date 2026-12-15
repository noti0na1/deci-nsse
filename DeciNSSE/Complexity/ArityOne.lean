import DeciNSSE.UpperBound.Decision

/-! # The first possible endpoint suffices at arity one

Every pair of cuts in increasing order is a suffix comparison on a unary
word. Consequently a passing word still passes when truncated to the first
cut satisfying the final test. Only the upper row of X determines that
test. Its deterministic orbit has at most `2 ^ (2 * k)` elements, so we
can stop after that many steps and check at most one word per side.
-/

namespace DeciNSSE.Complexity.ArityOne

open UpperBound
open scoped List

variable {k : ℕ} {ψ : ConstraintSystem 1 (2 * k)} {X Y : Var (2 * k)}

private def unary (i : ℕ) : Word 1 := List.replicate i 0

private theorem unique_word (w : Word 1) : w = unary w.length :=
  List.ext_getElem (by simp [unary]) fun _ _ _ => Subsingleton.elim _ _

/-- Truncation removes cuts and introduces no comparisons on the unary alphabet. -/
private theorem truncate {w : Word 1} (hw : Checks ψ X Y w) {j : ℕ} (hj : j ≤ w.length)
    (last : Final ψ X (UpperAt ψ (unary j))) : Checks ψ X Y (unary j) := by
  have take (i) (hi : i ≤ j) : (unary j).take i = w.take i := by
    rw [unique_word w]
    simp [unary, List.take_replicate, min_eq_left hi, min_eq_left (hi.trans hj)]
  rw [checks_iff_cuts]
  have len : (unary j).length = j := List.length_replicate
  simp only [len]
  refine ⟨?_, last, ?_⟩
  · intro i hi
    rw [take i hi]
    exact hw.clear (List.take_prefix ..)
  · intro i hi l hl cmp
    have hle := cmp.length_le
    simp only [List.length_drop, len] at hle
    rw [take i hi, take l hl]
    apply (checks_iff_cuts.mp hw).2.2 i (hi.trans hj) l (hl.trans hj)
    rw [List.prefix_iff_eq_take]
    exact List.ext_getElem (by simp; omega) fun _ _ _ => Subsingleton.elim _ _

section Orbit

variable {Q : Type} (next : Q → Q) (stop : Q → Bool)

/-- Scan the orbit lazily without allocating a list of all possible lengths. -/
private def first : ℕ → Q → Option ℕ
  | 0, _ => none
  | fuel + 1, q => if stop q then some 0 else (first fuel (next q)).map Nat.succ

private theorem first_hit (q : ℕ → Q) (step : ∀ i, q (i + 1) = next (q i))
    (j fuel : ℕ) (small : j < fuel) (hit : stop (q j) = true)
    (minimal : ∀ i < j, stop (q i) ≠ true) : first next stop fuel (q 0) = some j := by
  induction j generalizing q fuel with
  | zero => cases fuel <;> simp_all [first]
  | succ j ih =>
    cases fuel with
    | zero => omega
    | succ fuel =>
      have h := ih (fun i => q (i + 1)) (fun i => step (i + 1)) fuel (by omega)
        hit (fun i hi => minimal (i + 1) (by omega))
      simp only [step 0] at h
      simp [first, minimal 0 (by omega), h]

/-- A first hit lies strictly before the first repeated element. -/
private theorem first_lt_card [Fintype Q] (q : ℕ → Q) (step : ∀ i, q (i + 1) = next (q i))
    (j : ℕ) (hit : stop (q j) = true) (minimal : ∀ i < j, stop (q i) ≠ true) :
    j < Fintype.card Q := by
  obtain ⟨a, p, hp, bound, per⟩ := trajectory_repeat next q step
  by_contra! big
  apply minimal (j - p) (by omega)
  rw [← per (j - p) (by omega), Nat.sub_add_cancel (by omega)]
  exact hit

end Orbit

private def stopAt (ψ : ConstraintSystem 1 (2 * k)) (A : Finset (Var (2 * k))) : Bool :=
  !(upperLits ψ).any fun p => decide (p.1 ∈ A)

private theorem stopAt_iff (w : Word 1) :
    stopAt ψ (row ψ X w) = true ↔ Final ψ X (UpperAt ψ w) := by
  simp only [stopAt, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, List.any_eq_true,
    decide_eq_true_eq, mem_row]
  constructor
  · rintro h z hz ⟨v, b, hb, hd⟩
    exact h ⟨(v, b), (mem_upperLits ..).mpr hb, by simpa using hz.comp (UpperAt.nil hd)⟩
  · rintro h ⟨⟨z, b⟩, hb, hz⟩
    exact h z hz ⟨z, b, (mem_upperLits ..).mp hb, .refl _⟩

/-- Find the first cut at which the upper row permits top. -/
def firstEndpoint (ψ : ConstraintSystem 1 (2 * k)) (X : Var (2 * k)) : Option ℕ :=
  first (upperStep ψ (derivedPairs ψ) 0) (stopAt ψ) (2 ^ (2 * k)) (row ψ X [])

/-- Every passing word has a passing prefix found by the scan. -/
theorem firstEndpoint_spec {w : Word 1} (hw : Checks ψ X Y w) :
    ∃ j < 2 ^ (2 * k), firstEndpoint ψ X = some j ∧ j ≤ w.length ∧
      Checks ψ X Y (List.replicate j 0) := by
  let q := fun i => row ψ X (unary i)
  let next := upperStep ψ (derivedPairs ψ) 0
  have step (i) : q (i + 1) = next (q i) := by
    simp [q, unary, List.replicate_succ', row, next]
  have endHit : stopAt ψ (q w.length) = true := by
    unfold q
    rw [← unique_word w, stopAt_iff]
    exact hw.final
  have ex : ∃ i, stopAt ψ (q i) = true := ⟨_, endHit⟩
  let j := Nat.find ex
  have hit : stopAt ψ (q j) = true := Nat.find_spec ex
  have minimal : ∀ i < j, stopAt ψ (q i) ≠ true := fun _ h => Nat.find_min ex h
  have small : j < 2 ^ (2 * k) := by
    simpa [Var] using first_lt_card next (stopAt ψ) q step j hit minimal
  have le : j ≤ w.length := Nat.find_min' ex endHit
  exact ⟨j, small, first_hit next (stopAt ψ) q step j _ small hit minimal, le,
    truncate hw le ((stopAt_iff _).mp hit)⟩

variable (c : Fin 1 → Bool) (ϕ : ConstraintSystem 1 k) (x y : Var k)

private def hasPath : Bool :=
  [Side.left, .right].any fun θ =>
    (firstEndpoint (signed c ϕ) (sideQuery x y θ).1).any fun j => sideB c ϕ x y θ (unary j)

private theorem hasPath_iff : hasPath c ϕ x y = true ↔ Certificate c ϕ x y := by
  simp only [hasPath, List.any_eq_true, Option.any_eq_true]
  constructor
  · rintro ⟨θ, _, j, _, pass⟩
    obtain ⟨w, hw, hl⟩ := (checkPath_iff.mp (show checkPath _ _ _ _ = true from pass)).short
    exact ⟨θ, w, checkPath_iff.mpr hw, hl⟩
  · rintro ⟨θ, w, pass, _⟩
    obtain ⟨j, _, found, _, hj⟩ :=
      firstEndpoint_spec (checkPath_iff.mp (show checkPath _ _ _ _ = true from pass))
    exact ⟨θ, by cases θ <;> simp, j, found, checkPath_iff.mpr hj⟩

/-- Decide entailment over arbitrary trees using the unary scan. -/
@[instance_reducible] def decideEntails : Decidable (Entails c ϕ x y) :=
  decidable_of_iff (¬ (satB c ϕ = true ∧ hasPath c ϕ x y = true))
    (by rw [hasPath_iff, ← not_entails_iff_bounded, not_not])

/-- Decide entailment over regular trees using the unary scan. -/
@[instance_reducible] def decideEntailsReg : Decidable (EntailsReg c ϕ x y) :=
  decidable_of_iff (¬ (satB c ϕ = true ∧ hasPath c ϕ x y = true))
    (by rw [hasPath_iff, ← not_entailsReg_iff_bounded, not_not])

/-- Decide entailment over finite trees using the unary scan. -/
@[instance_reducible] def decideEntailsFin : Decidable (EntailsFin c ϕ x y) :=
  decidable_of_iff (¬ (satFinB c ϕ = true ∧ hasPath c ϕ x y = true))
    (by rw [hasPath_iff, ← not_entailsFin_iff_bounded, not_not])

/-- The arity-one decision returns true exactly when unrestricted entailment holds. -/
theorem decideEntails_correct (c : Fin 1 → Bool) (ϕ : ConstraintSystem 1 k) (x y : Var k) :
    @decide _ (decideEntails c ϕ x y) = true ↔ Entails c ϕ x y :=
  @decide_eq_true_iff _ (decideEntails c ϕ x y)

/-- The arity-one decision returns true exactly when regular-tree entailment holds. -/
theorem decideEntailsReg_correct (c : Fin 1 → Bool) (ϕ : ConstraintSystem 1 k) (x y : Var k) :
    @decide _ (decideEntailsReg c ϕ x y) = true ↔ EntailsReg c ϕ x y :=
  @decide_eq_true_iff _ (decideEntailsReg c ϕ x y)

/-- The arity-one decision returns true exactly when finite-tree entailment holds. -/
theorem decideEntailsFin_correct (c : Fin 1 → Bool) (ϕ : ConstraintSystem 1 k) (x y : Var k) :
    @decide _ (decideEntailsFin c ϕ x y) = true ↔ EntailsFin c ϕ x y :=
  @decide_eq_true_iff _ (decideEntailsFin c ϕ x y)

end DeciNSSE.Complexity.ArityOne
