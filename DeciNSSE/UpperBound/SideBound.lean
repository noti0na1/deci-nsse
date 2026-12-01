import DeciNSSE.UpperBound.DeadEndDepth
import DeciNSSE.UpperBound.TransitionMonoid
import DeciNSSE.UpperBound.Descent
import DeciNSSE.Reader.Decision
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Singly exponential witness bound for subtype entailment

Combining the dead-end/omega-hole dichotomy, the dead-end canonical depth bound
`4 * k + 1`, the label-reader transition-monoid bound, and hierarchical block compression
yields a singly exponential length bound `sideBound k = 2 ^ (512 * (k + 1) ^ 4)` on
shortest counterexample words, uniformly in arity and variance.

## Main declarations

- `UpperBound.sideBound`: the singly exponential witness length bound.
- `UpperBound.sideHole_iff_bounded`: a side reader has a hole iff it has one of length at
  most `sideBound k`.
- `UpperBound.not_entails_iff_bounded` (and regular/finite variants): bounded witness
  characterization of non-entailment.
- `UpperBound.sideSearch`, `UpperBound.decideSideHoles`: computable bounded hole deciders.
-/

namespace DeciNSSE.UpperBound

open LabelReader Hierarchy

/-- Number of bit patterns for the two image relations and readiness flags. -/
def labelActions (b : ℕ) : ℕ := 2 ^ (3 * b ^ 2 + 2 * b)

/-- For a query on `k` variables, the allowance `2 ^ (512 * (k + 1) ^ 4)` covers both
dead-end holes and finite witnesses from periodic continuations. -/
def sideBound (k : ℕ) : ℕ := 2 ^ (512 * (k + 1) ^ 4)

/-- Every nonempty continuation of a reachable rejected state has empty upper image. -/
theorem upper_eq_empty_of_rejected {n m : ℕ} (ψ : ConstraintSystem n m) (X Y : Var m)
    {w v : List (Fin n)} (hw : (reader ψ X Y).eval w ∈ rejected ψ) (hv : v ≠ []) :
    ((reader ψ X Y).eval (w ++ v)).U = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro a ha
  exact (mem_rejected_iff w).mp hw (Or.inr (childAt_of_upper hv ha))

variable {n k : ℕ} (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) (θ : Side)

/-- Every nonempty word ending at a dead end of a side reader has canonical depth at most
`4 * k + 1`. -/
theorem depth_le_of_deadEnd {w : List (Fin n)} (hw : w ≠ [])
    (h : DeadEnd (side c ϕ x y θ) ((side c ϕ x y θ).dfa.eval w)) :
    depth w ≤ 4 * k + 1 := by
  have hd := reader_deadEnd_depth hw h
    (fun a => upper_eq_empty_of_rejected _ _ _ h.1 (v := [a]) (by simp))
  omega

/-- The signed side reader on `k` variables has at most `labelActions (2 * k)` distinct
word actions on its states. -/
theorem side_actionBound : ActionBound
    (TransitionReader.ofReader (side c ϕ x y θ)) (labelActions (2 * k)) :=
  reader_actionBound (signed c ϕ) (Spine.sideQuery x y θ).1 (Spine.sideQuery x y θ).2 _ _

private theorem actionBound_derived {Γ C : Type*} [Fintype C] (D : TransitionReader Γ C)
    (ℓ : Γ) {A : ℕ} (hA : ActionBound D A) :
    ActionBound (derived D ℓ) (A * (Fintype.card C + 1)) := by
  classical
  obtain ⟨F, hcard, hmem⟩ := hA
  let extend (p : (C → C) × Option C) (q : Option C) : Option C :=
    q.elim p.2 (fun c => some (p.1 c))
  refine ⟨(F ×ˢ (Finset.univ : Finset (Option C))).image extend, ?_, ?_⟩
  · apply Finset.card_image_le.trans
    simpa using Nat.mul_le_mul_right (Fintype.card C + 1) hcard
  · intro w
    let old (w : List (List Γ)) := w.flatMap (ℓ :: ·)
    have ordinary (c : C) :
        (derived D ℓ).dfa.evalFrom (some c) w = some (D.dfa.evalFrom c (old w)) := by
      induction w generalizing c with
      | nil => rfl
      | cons x w ih =>
        change (derived D ℓ).dfa.evalFrom (some (D.dfa.evalFrom c (ℓ :: x))) w =
          some (D.dfa.evalFrom c ((ℓ :: x) ++ old w))
        rw [DFA.evalFrom_of_append, ih]
    refine Finset.mem_image.mpr
      ⟨⟨fun c => D.dfa.evalFrom c (old w), (derived D ℓ).dfa.evalFrom none w⟩,
      Finset.mem_product.mpr ⟨hmem _, Finset.mem_univ _⟩, ?_⟩
    funext q
    cases q with
    | none => rfl
    | some c => exact (ordinary c).symm

/-- At level `j`, at most `A * (N + j) ^ j` word actions arise from a base transition
reader with `N` cores and at most `A` actions. -/
theorem derivedReader_actionBound {Γ C : Type*} [Fintype C] (D : TransitionReader Γ C)
    (ℓ : (i : ℕ) → BlockAlph Γ i) {A : ℕ} (hA : ActionBound D A) (j : ℕ) :
    ActionBound (derivedReader D ℓ j) (A * (Fintype.card C + j) ^ j) := by
  induction j with
  | zero => simpa [derivedReader] using hA
  | succ j ih =>
    obtain ⟨F, hF, hw⟩ := actionBound_derived (derivedReader D ℓ j) (ℓ j) ih
    refine ⟨F, hF.trans ?_, hw⟩
    rw [card_levelState, pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) (by omega)

private theorem card_signed (k : ℕ) : Fintype.card (State (2 * k)) = 2 ^ (4 * k + 1) := by
  rw [card_state, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, pow_succ]
  ring_nf

/-- The dead-end descent bound at depth `4 * k + 1` is at most `sideBound k`. -/
theorem deadEnd_descent_le (k : ℕ) :
    let N := 2 * 4 ^ (2 * k)
    let d := 4 * k + 1
    descentBound N d (labelActions (2 * k) * (N + d) ^ d) ≤ sideBound k := by
  dsimp only
  rw [← card_state, card_signed]
  let N := 2 ^ (4 * k + 1)
  let d := 4 * k + 1
  let e := 4 * k + 2
  let a := 3 * (2 * k) ^ 2 + 2 * (2 * k) + e * d
  have hdN : d ≤ N := Nat.lt_two_pow_self.le
  have hN : N + d ≤ 2 ^ e := by
    change N + d ≤ 2 ^ ((4 * k + 1) + 1)
    rw [pow_succ]; change N + d ≤ N * 2; omega
  have hK : labelActions (2 * k) * (N + d) ^ d ≤ 2 ^ a := by
    dsimp [a, labelActions]
    rw [pow_add 2 (3 * (2 * k) ^ 2 + 2 * (2 * k)), pow_mul 2 e]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hN _)
  have hbase : 1 + 2 * (labelActions (2 * k) * (N + d) ^ d) ≤ 2 ^ (a + 2) := by
    rw [pow_add 2 a]; have := Nat.one_le_pow a 2 (by decide); omega
  have ht : d * (d + 1) / 2 ≤ d * (d + 1) := Nat.div_le_self _ _
  calc
    descentBound N d _ ≤ 2 ^ e * (2 ^ (a + 2)) ^ (d * (d + 1)) :=
      Nat.mul_le_mul hN
        ((Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right (by positivity) ht))
    _ = 2 ^ (e + (a + 2) * (d * (d + 1))) := by rw [pow_add 2 e, pow_mul 2 (a + 2)]
    _ ≤ sideBound k := by
      apply Nat.pow_le_pow_right (by decide)
      dsimp [a, d, e]
      ring_nf; omega

/-- The quadratic lasso bound on label-reader states fits in the same allowance. -/
theorem omega_le_sideBound (k : ℕ) :
    (2 * 4 ^ (2 * k)) ^ 2 + 3 * (2 * 4 ^ (2 * k)) ≤ sideBound k := by
  rw [← card_state, card_signed]
  let N := 2 ^ (4 * k + 1)
  have pos : 0 < N := by dsimp [N]; positivity
  calc
    N ^ 2 + 3 * N ≤ N ^ 2 * 4 := by nlinarith [Nat.mul_le_mul_left N pos]
    _ = 2 ^ ((4 * k + 1) * 2 + 2) := by rw [pow_add, pow_mul]; rfl
    _ ≤ sideBound k := by
      apply Nat.pow_le_pow_right (by decide)
      ring_nf; omega

/-- Any side hole ending at a dead end yields a side hole of length at most `sideBound k`
that also ends at a dead end. -/
theorem short_deadEnd_sideHole {w : List (Fin n)} (hw : SideHole c ϕ x y θ w)
    (h : DeadEnd (side c ϕ x y θ) ((side c ϕ x y θ).dfa.eval w)) :
    ∃ v, SideHole c ϕ x y θ v ∧
      DeadEnd (side c ϕ x y θ) ((side c ϕ x y θ).dfa.eval v) ∧
      v.length ≤ sideBound k := by
  by_cases hn : w = []
  · exact ⟨w, hw, h, by simp [hn]⟩
  let R := side c ϕ x y θ
  let RE : Reader (Fin n) (State (2 * k)) := { R with rejected := {q | DeadEnd R q} }
  let D := TransitionReader.ofReader RE
  have refined (u : List (Fin n)) : RE.IsHole u ↔ SideHole c ϕ x y θ u ∧ DeadEnd R (R.dfa.eval u) := by
    rw [SideHole, Reader.isHole_iff, Reader.isHole_iff]
    exact ⟨fun ⟨he, ha⟩ => ⟨⟨he.1, ha⟩, he⟩, fun ⟨⟨_, ha⟩, he⟩ => ⟨he, ha⟩⟩
  have base : ActionBound D (labelActions (2 * k)) :=
    reader_actionBound (signed c ϕ) (Spine.sideQuery x y θ).1 (Spine.sideQuery x y θ).2 _ _
  let N := Fintype.card (State (2 * k))
  let d := 4 * k + 1
  have hdep : depth w ≤ d := depth_le_of_deadEnd c ϕ x y θ hn h
  have hpos : 0 < N := Fintype.card_pos_iff.mpr ⟨R.dfa.start⟩
  have hletter : D.IsHole w :=
    (TransitionReader.isHole_ofReader_iff RE hn).mpr ((refined w).mpr ⟨hw, h⟩)
  have actions (j : ℕ) (hj : j < depth w) :
      ActionBound (derivedReader D (marker hletter.ne_nil) j)
        (labelActions (2 * k) * (N + d) ^ d) := by
    apply (derivedReader_actionBound D (marker hletter.ne_nil) base j).mono
    refine Nat.mul_le_mul_left _ ?_
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  obtain ⟨u, hu, hl⟩ := exists_short_hole D hletter actions
  have ⟨hs, he⟩ := (refined u).mp ((TransitionReader.isHole_ofReader_iff RE hu.ne_nil).mp hu)
  refine ⟨u, hs, he, hl.trans ((descentBound_mono hdep le_rfl).trans ?_)⟩
  dsimp only [N, d]
  rw [card_state]
  exact deadEnd_descent_le k

/-- A side reader has a hole iff it has one of length at most `sideBound k`, uniformly in
arity and variance. -/
theorem sideHole_iff_bounded :
    (∃ w, SideHole c ϕ x y θ w) ↔
      ∃ w, SideHole c ϕ x y θ w ∧ w.length ≤ sideBound k := by
  constructor
  · intro hh
    rcases (hole_dichotomy (side c ϕ x y θ)).mp hh with ⟨W, _, _, hW, _⟩ | ⟨w, hw, hd⟩
    · obtain ⟨w, hw, hl⟩ := short_hole_of_omega (side c ϕ x y θ) hW
      refine ⟨w, hw, hl.trans ?_⟩
      rw [card_state]
      exact omega_le_sideBound k
    · obtain ⟨u, hu, _, hl⟩ := short_deadEnd_sideHole c ϕ x y θ hw hd
      exact ⟨u, hu, hl⟩
  · rintro ⟨w, hw, _⟩; exact ⟨w, hw⟩

/-- At arity zero the empty word is the entire search space. -/
theorem nullary_sideHole_iff (c : Fin 0 → Bool) (ϕ : ConstraintSystem 0 k) (x y : Var k)
    (θ : Side) : (∃ w, SideHole c ϕ x y θ w) ↔ SideHole c ϕ x y θ [] := by
  constructor
  · rintro ⟨w, hw⟩
    cases w with
    | nil => exact hw
    | cons a _ => exact Fin.elim0 a
  · exact fun h => ⟨[], h⟩

/-- The empty address is a hole precisely when the initial state is rejected. -/
theorem empty_sideHole_iff :
    SideHole c ϕ x y θ [] ↔ (side c ϕ x y θ).dfa.start ∈ (side c ϕ x y θ).rejected := by
  rw [SideHole, Reader.isHole_iff]
  simp; omega

/-- Some side of the query has a hole of length at most `sideBound k`. -/
def BoundedSideHole : Prop := ∃ θ w, SideHole c ϕ x y θ w ∧ w.length ≤ sideBound k

/-- A query fails over arbitrary trees iff its system is satisfiable and some side has a
bounded hole. -/
theorem not_entails_iff_bounded :
    ¬ Entails c ϕ x y ↔ Satisfiable c ϕ ∧ BoundedSideHole c ϕ x y := by
  classical
  rw [entails_iff_sideHoles, satB_eq_false_iff, not_or, not_not]
  apply and_congr_right
  intro _
  rw [not_and_or, not_not, not_not, sideHole_iff_bounded, sideHole_iff_bounded]
  exact ⟨fun h => h.elim (fun hw => ⟨.left, hw⟩) (fun hw => ⟨.right, hw⟩),
    fun ⟨θ, hw⟩ => by cases θ <;> [exact Or.inl hw; exact Or.inr hw]⟩

/-- A query fails over regular trees iff its system is satisfiable and some side has a
bounded hole. -/
theorem not_entailsReg_iff_bounded :
    ¬ EntailsReg c ϕ x y ↔ Satisfiable c ϕ ∧ BoundedSideHole c ϕ x y := by
  rw [entailsReg_iff_entails, not_entails_iff_bounded]

/-- A query fails over finite trees iff its system has a finite solution and some side has
a bounded hole. -/
theorem not_entailsFin_iff_bounded :
    ¬ EntailsFin c ϕ x y ↔ SatisfiableFin c ϕ ∧ BoundedSideHole c ϕ x y := by
  classical
  rw [entailsFin_iff, not_or, not_not, not_entails_iff_bounded]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun ⟨hs, hb⟩ =>
    ⟨hs, (by obtain ⟨σ, hσ⟩ := hs; exact ⟨FiniteTree.toTree ∘ σ, hσ⟩), hb⟩⟩

/-- Enumerating all direction words of length at most `sideBound k` suffices to detect a
hole on the given side. -/
theorem decideSideHoles_iff :
    (∃ w, SideHole c ϕ x y θ w) ↔
      ∃ w ∈ boundedLists (Finset.univ : Finset (Fin n)) (sideBound k),
        SideHole c ϕ x y θ w := by
  rw [sideHole_iff_bounded]
  simp [mem_boundedLists, and_comm]

/-- Boolean side search with immediate answers for the empty address and nullary arity. -/
def sideSearch : Bool :=
  if SideHole c ϕ x y θ [] then true else if n = 0 then false else
    decide (∃ w ∈ boundedLists (Finset.univ : Finset (Fin n)) (sideBound k),
      SideHole c ϕ x y θ w)

/-- The bounded Boolean search returns true iff the side reader has a hole. -/
theorem sideSearch_correct :
    sideSearch c ϕ x y θ = true ↔ ∃ w, SideHole c ϕ x y θ w := by
  unfold sideSearch
  split_ifs with he hn
  · exact ⟨fun _ => ⟨[], he⟩, fun _ => rfl⟩
  · subst n; simp [nullary_sideHole_iff, he]
  · exact decide_eq_true_iff.trans (decideSideHoles_iff ..).symm

/-- Bounded enumeration decider for a single side, including the empty address. -/
@[instance_reducible] def decideSideHoles : Decidable (∃ w, SideHole c ϕ x y θ w) :=
  decidable_of_iff (sideSearch c ϕ x y θ = true) (sideSearch_correct ..)

end DeciNSSE.UpperBound
