import DeciNSSE.UpperBound.Erasure
import DeciNSSE.Reader.LabelReader
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-! # Transition monoid bound for label readers

Each word `w` acts on label-reader states by two binary relations on `Var m` (the upper
and lower reachability graphs along `w`), two variable subsets (bottom and top readiness
along proper prefixes), and one binary relation (common-variable readiness along proper
prefixes). Counting these five components bounds the transition monoid by
`2 ^ (3 * m ^ 2 + 2 * m)`.

## Main declarations

- `UpperBound.reader_actionBound`: the transition monoid of a label reader on `m`
  variables has size at most `2 ^ (3 * m ^ 2 + 2 * m)`.
-/

namespace DeciNSSE.UpperBound

open LabelReader

variable {n m : ℕ}

private def walk {α β : Type*} (edge : α → β → β → Prop) : List α → β → β → Prop
  | [], x, y => x = y
  | a :: w, x, y => ∃ z, edge a x z ∧ walk edge w z y

private abbrev upper (ψ : ConstraintSystem n m) := walk fun i x y => UpperAt ψ [i] x y
private abbrev lower (ψ : ConstraintSystem n m) := walk fun i x y => LowerAt ψ [i] y x

private theorem images (ψ : ConstraintSystem n m) (X Y : Var m) (s : State m) (w : List (Fin n)) :
    (∀ y, y ∈ ((reader ψ X Y).evalFrom s w).U ↔ ∃ x ∈ s.U, upper ψ w x y) ∧
    (∀ y, y ∈ ((reader ψ X Y).evalFrom s w).L ↔ ∃ x ∈ s.L, lower ψ w x y) := by
  induction w generalizing s with
  | nil => simp [upper, lower, walk]
  | cons a w ih =>
    obtain ⟨hu, hl⟩ := ih ((reader ψ X Y).step s a)
    constructor
    · intro y
      rw [DFA.evalFrom_cons, hu, reader_step]
      simp only [mem_upperStep, upper, walk]
      exact ⟨fun ⟨z, ⟨x, hx, hxz⟩, hzy⟩ => ⟨x, hx, z, hxz, hzy⟩,
        fun ⟨x, hx, z, hxz, hzy⟩ => ⟨z, ⟨x, hx, hxz⟩, hzy⟩⟩
    · intro y
      rw [DFA.evalFrom_cons, hl, reader_step]
      simp only [mem_lowerStep, lower, walk]
      exact ⟨fun ⟨z, ⟨x, hx, hxz⟩, hzy⟩ => ⟨x, hx, z, hxz, hzy⟩,
        fun ⟨x, hx, z, hxz, hzy⟩ => ⟨z, ⟨x, hx, hxz⟩, hzy⟩⟩

private abbrev Signature (m : ℕ) :=
  Finset (Var m × Var m) × Finset (Var m × Var m) × Finset (Var m) × Finset (Var m) ×
    Finset (Var m × Var m)

private noncomputable def signature (ψ : ConstraintSystem n m) (w : List (Fin n)) : Signature m := by
  classical
  exact (Finset.univ.filter (fun (x, y) => upper ψ w x y),
    Finset.univ.filter (fun (x, y) => lower ψ w x y),
    Finset.univ.filter (fun x => ∃ i < w.length, ∃ y ∈ botVars ψ, upper ψ (w.take i) x y),
    Finset.univ.filter (fun x => ∃ i < w.length, ∃ y ∈ topVars ψ, lower ψ (w.take i) x y),
    Finset.univ.filter (fun (x, z) =>
      ∃ i < w.length, ∃ y, upper ψ (w.take i) x y ∧ lower ψ (w.take i) z y))

private def applySignature : Signature m → State m → State m
  | (u, l, b, t, r), s =>
    ⟨Finset.univ.filter (fun y => ∃ x ∈ s.U, (x, y) ∈ u),
     Finset.univ.filter (fun y => ∃ x ∈ s.L, (x, y) ∈ l),
     s.readyLatched || decide ((∃ x ∈ s.U, x ∈ b) ∨
       (∃ x ∈ s.L, x ∈ t) ∨ ∃ x ∈ s.U, ∃ y ∈ s.L, (x, y) ∈ r)⟩

private theorem signature_eval (ψ : ConstraintSystem n m) (X Y : Var m) (w : List (Fin n))
    (s : State m) :
    applySignature (signature ψ w) s = (reader ψ X Y).evalFrom s w := by
  classical
  have imgs := images ψ X Y s
  apply State.ext
  · ext y; simp [applySignature, signature, (imgs w).1]
  · ext y; simp [applySignature, signature, (imgs w).2]
  · apply Bool.eq_iff_iff.mpr
    rw [evalFrom_readyLatched_iff]
    simp only [applySignature, signature, Bool.or_eq_true, decide_eq_true_eq, Finset.mem_filter,
      Finset.mem_univ, true_and, Ready]
    simp_rw [(imgs _).1, (imgs _).2]
    apply or_congr Iff.rfl
    constructor
    · rintro (⟨x, hx, i, hi, y, hy, hw⟩ | ⟨x, hx, i, hi, y, hy, hw⟩ |
        ⟨x, hx, z, hz, i, hi, y, hu, hl⟩)
      · exact ⟨i, hi, Or.inl ⟨y, ⟨x, hx, hw⟩, hy⟩⟩
      · exact ⟨i, hi, Or.inr (Or.inl ⟨y, ⟨x, hx, hw⟩, hy⟩)⟩
      · exact ⟨i, hi, Or.inr (Or.inr ⟨y, ⟨x, hx, hu⟩, z, hz, hl⟩)⟩
    · rintro ⟨i, hi, h⟩
      rcases h with ⟨y, ⟨x, hx, hw⟩, hy⟩ | ⟨y, ⟨x, hx, hw⟩, hy⟩ |
        ⟨y, ⟨x, hx, hu⟩, z, hz, hl⟩
      · exact Or.inl ⟨x, hx, i, hi, y, hy, hw⟩
      · exact Or.inr (Or.inl ⟨x, hx, i, hi, y, hy, hw⟩)
      · exact Or.inr (Or.inr ⟨x, hx, z, hz, i, hi, y, hu, hl⟩)

/-- The label reader on `m` variables induces at most `2 ^ (3 * m ^ 2 + 2 * m)` word
actions on its states. -/
theorem reader_actionBound (ψ : ConstraintSystem n m) (X Y : Var m)
    (adm : State m → State m → Prop) (rej : Set (State m)) :
    ActionBound (TransitionReader.ofReader ⟨reader ψ X Y, adm, rej⟩) (2 ^ (3 * m ^ 2 + 2 * m)) := by
  classical
  refine ⟨(Finset.univ : Finset (Signature m)).image applySignature,
    Finset.card_image_le.trans ?_, ?_⟩
  · simp only [Signature, Finset.card_univ, Fintype.card_prod,
      Fintype.card_finset, Fintype.card_fin]
    simp only [← pow_add]
    exact le_of_eq (congrArg (2 ^ ·) (by ring))
  · intro w
    exact Finset.mem_image.mpr
      ⟨signature ψ w, Finset.mem_univ _, funext (signature_eval ψ X Y w)⟩

end DeciNSSE.UpperBound
