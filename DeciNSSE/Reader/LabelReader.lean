import DeciNSSE.Spine.Events
import DeciNSSE.Reader.RejectedPath
import DeciNSSE.Satisfiability.BoundSets
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Ring

/-! # The finite label reader

A state records upper labels, lower labels, and a latch for earlier readiness.
Acceptance also tests current readiness and the terminal child condition.
Cross and self admissions detect periodic comparisons. There are `2 * 4^m`
states for `m` variables, hence `2 * 4^(2*k)` after signed translation.
The label sets are the bound sets `upperSet ψ X` and `lowerSet ψ Y` along the
word read so far.

## Main declarations

- `LabelReader.State`, `LabelReader.card_state`: label states, `2 * 4^m` of them.
- `LabelReader.reader`: the label DFA of `ψ ⊨? X ≤ Y`, with `LabelReader.rejected`
  its rejected states and `LabelReader.Admitted` its admissions.
- `LabelReader.eval_U`, `LabelReader.eval_L`, `LabelReader.evalFrom_readyLatched_iff`,
  `LabelReader.accept_eval_iff`: run semantics of the label reader.
- `LabelReader.instRejectedPath`: the label reader has the rejected-path property.
-/

namespace DeciNSSE.LabelReader

open SignDuality Spine

/-- A label state: upper labels `U`, lower labels `L`, readiness latch `readyLatched`. -/
@[ext]
structure State (m : ℕ) where
  /-- The upper path bounds of the first root along the word read so far. -/
  U : Finset (Var m)
  /-- The lower path bounds of the second root along the word read so far. -/
  L : Finset (Var m)
  /-- Whether readiness occurred at a strictly earlier cut. -/
  readyLatched : Bool
  deriving DecidableEq

/-- Label states are triples. -/
def State.equiv (m : ℕ) : State m ≃ Finset (Var m) × Finset (Var m) × Bool where
  toFun S := (S.U, S.L, S.readyLatched)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Label states are finite. -/
instance instFintypeState (m : ℕ) : Fintype (State m) :=
  Fintype.ofEquiv _ (State.equiv m).symm

/-- The label reader has exactly two label sets and one Boolean latch. -/
theorem card_state (m : ℕ) : Fintype.card (State m) = 2 * 4 ^ m := by
  rw [Fintype.card_congr (State.equiv m)]
  simp only [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, Fintype.card_bool]
  rw [show (4 : ℕ) = 2 * 2 from rfl, mul_pow]
  ring

variable {n m k : ℕ}

/-- The label sets witness a bottom, top, or common-variable clash. -/
def Ready (ψ : ConstraintSystem n m) (U L : Finset (Var m)) : Prop :=
  (∃ u ∈ U, u ∈ botVars ψ) ∨ (∃ v ∈ L, v ∈ topVars ψ) ∨ (∃ u ∈ U, u ∈ L)

/-- Readiness of label sets is decidable. -/
instance instDecidableReady (ψ : ConstraintSystem n m) (U L : Finset (Var m)) :
    Decidable (Ready ψ U L) := by
  unfold Ready; infer_instance

/-- Acceptance of a label state: latch, readiness, or a child (an upper label
carrying an upper constructor literal). -/
def Accept (ψ : ConstraintSystem n m) (S : State m) : Prop :=
  S.readyLatched = true ∨ Ready ψ S.U S.L ∨ ∃ p ∈ upperLits ψ, p.1 ∈ S.U

/-- Acceptance of a label state is decidable. -/
instance instDecidableAccept (ψ : ConstraintSystem n m) (S : State m) :
    Decidable (Accept ψ S) := by
  unfold Accept; infer_instance

/-- The label DFA over a given closure `pairs`. -/
def readerOf (ψ : ConstraintSystem n m) (pairs : Finset (Var m × Var m)) (X Y : Var m) :
    DFA (Fin n) (State m) where
  step S i := ⟨upperStep ψ pairs i S.U, lowerStep ψ pairs i S.L,
    S.readyLatched || decide (Ready ψ S.U S.L)⟩
  start := ⟨Finset.univ.filter (fun v => (X, v) ∈ pairs),
    Finset.univ.filter (fun v => (v, Y) ∈ pairs), false⟩
  accept := {S | Accept ψ S}

/-- The label DFA of `ψ ⊨? X ≤ Y`. -/
def reader (ψ : ConstraintSystem n m) (X Y : Var m) : DFA (Fin n) (State m) :=
  readerOf ψ (derivedPairs ψ) X Y

/-- The rejected label states. -/
def rejected (ψ : ConstraintSystem n m) : Set (State m) := {S | ¬ Accept ψ S}

/-- Membership in `rejected` is decidable. -/
instance instDecidableMemRejected (ψ : ConstraintSystem n m) : DecidablePred (· ∈ rejected ψ) :=
  fun S => inferInstanceAs (Decidable (¬ Accept ψ S))

/-- The admission relation of the label reader over signed variables: cross admission
`L_s ∩ U_e ≠ ∅` or self admission `U_s ∩ flipV U_e ≠ ∅`. -/
def Admitted (S S' : State (2 * k)) : Prop :=
  (∃ v ∈ S.L, v ∈ S'.U) ∨ ∃ z ∈ S.U, flipV z ∈ S'.U

/-- Admission is decidable. -/
instance instDecidableRelAdmitted : DecidableRel (Admitted (k := k)) :=
  fun _ _ => by unfold Admitted; infer_instance

/-- Every admission needs an upper label at its second cut. -/
theorem admitted_upper {S S' : State (2 * k)} (h : Admitted S S') : ∃ v, v ∈ S'.U := by
  rcases h with ⟨v, -, hv⟩ | ⟨z, -, hz⟩
  exacts [⟨v, hv⟩, ⟨_, hz⟩]

section Semantics

variable {ψ : ConstraintSystem n m} {X Y : Var m}

/-- One transition extends both label sets and records readiness in the latch. -/
@[simp] theorem reader_step (S : State m) (i : Fin n) :
    (reader ψ X Y).step S i =
      ⟨upperStep ψ (derivedPairs ψ) i S.U, lowerStep ψ (derivedPairs ψ) i S.L,
        S.readyLatched || decide (Ready ψ S.U S.L)⟩ := rfl

/-- The start state holds the closure bounds of `X` and `Y`. -/
theorem reader_start :
    (reader ψ X Y).start = ⟨Finset.univ.filter (fun v => (X, v) ∈ derivedPairs ψ),
      Finset.univ.filter (fun v => (v, Y) ∈ derivedPairs ψ), false⟩ := rfl

/-- After reading `w`, `U` is the set of upper path bounds of `X` along `w`. -/
theorem eval_U (w : List (Fin n)) : ((reader ψ X Y).eval w).U = upperSet ψ X w := by
  induction w using List.reverseRecOn with
  | nil => ext v; simp [reader_start, mem_derivedPairs]
  | append_singleton w i ih => rw [DFA.eval_append_singleton, reader_step, ih, upperSet_append]

/-- After reading `w`, `L` is the set of lower path bounds of `Y` along `w`. -/
theorem eval_L (w : List (Fin n)) : ((reader ψ X Y).eval w).L = lowerSet ψ Y w := by
  induction w using List.reverseRecOn with
  | nil => ext v; simp [reader_start, mem_derivedPairs]
  | append_singleton w i ih => rw [DFA.eval_append_singleton, reader_step, ih, lowerSet_append]

@[simp] theorem mem_eval_U (w : List (Fin n)) (v : Var m) :
    v ∈ ((reader ψ X Y).eval w).U ↔ UpperAt ψ w X v := by
  rw [eval_U, mem_upperSet]

@[simp] theorem mem_eval_L (w : List (Fin n)) (v : Var m) :
    v ∈ ((reader ψ X Y).eval w).L ↔ LowerAt ψ w v Y := by
  rw [eval_L, mem_lowerSet]

/-- Acceptance along a path: readiness at some cut, or the child condition at the end. -/
def AcceptAt (ψ : ConstraintSystem n m) (X Y : Var m) (π : List (Fin n)) : Prop :=
  (∃ j ≤ π.length, ReadyAt ψ X Y (π.take j)) ∨ ChildAt ψ X π

/-- Readiness of the labels after `π` is readiness along `π`. -/
theorem ready_eval_iff (π : List (Fin n)) :
    Ready ψ ((reader ψ X Y).eval π).U ((reader ψ X Y).eval π).L ↔ ReadyAt ψ X Y π := by
  simp only [Ready, ReadyAt, mem_eval_U, mem_eval_L, mem_botVars, mem_topVars]

/-- The child condition of the labels after `π` is the child condition along `π`. -/
theorem child_eval_iff (π : List (Fin n)) :
    (∃ p ∈ upperLits ψ, p.1 ∈ ((reader ψ X Y).eval π).U) ↔ ChildAt ψ X π := by
  simp only [ChildAt, mem_eval_U, Prod.exists, mem_upperLits]
  exact ⟨fun ⟨z, b, hl, hz⟩ => ⟨z, hz, b, hl⟩, fun ⟨z, hz, b, hl⟩ => ⟨z, b, hl, hz⟩⟩

/-- From any state `s`, the latch after reading `w` is set iff it started set or readiness
occurred at a strictly earlier cut of `w`. -/
theorem evalFrom_readyLatched_iff (s : State m) (w : List (Fin n)) :
    ((reader ψ X Y).evalFrom s w).readyLatched = true ↔ s.readyLatched = true ∨
      ∃ j < w.length, Ready ψ ((reader ψ X Y).evalFrom s (w.take j)).U
        ((reader ψ X Y).evalFrom s (w.take j)).L := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [DFA.evalFrom_append_singleton, reader_step, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp only [List.length_append, List.length_singleton]
    constructor
    · rintro ((h | ⟨j, hj, h⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨j, by omega, by rwa [List.take_append_of_le_length hj.le]⟩
      · exact Or.inr ⟨w.length, by omega, by simpa⟩
    · rintro (h | ⟨j, hj, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases Nat.lt_or_ge j w.length with ht | ht
        · exact Or.inl (Or.inr ⟨j, ht, by rwa [List.take_append_of_le_length ht.le] at h⟩)
        · obtain rfl : j = w.length := by omega
          exact Or.inr (by simpa using h)

/-- From the start state, the latch records readiness at a strictly earlier cut. -/
theorem eval_readyLatched_iff (w : List (Fin n)) :
    ((reader ψ X Y).eval w).readyLatched = true ↔ ∃ j < w.length, ReadyAt ψ X Y (w.take j) := by
  have h := evalFrom_readyLatched_iff (ψ := ψ) (X := X) (Y := Y) (reader ψ X Y).start w
  change ((reader ψ X Y).eval w).readyLatched = true ↔
    (reader ψ X Y).start.readyLatched = true ∨
      ∃ j < w.length, Ready ψ ((reader ψ X Y).eval (w.take j)).U
        ((reader ψ X Y).eval (w.take j)).L at h
  simpa only [reader_start, Bool.false_eq_true, false_or, ready_eval_iff] using h

/-- Acceptance after reading `w` is acceptance along `w`. -/
theorem accept_eval_iff (w : List (Fin n)) :
    Accept ψ ((reader ψ X Y).eval w) ↔ AcceptAt ψ X Y w := by
  simp only [Accept, AcceptAt, eval_readyLatched_iff, ready_eval_iff, child_eval_iff, ← or_assoc]
  refine or_congr_left ⟨?_, ?_⟩
  · rintro (⟨j, hj, h⟩ | h)
    · exact ⟨j, hj.le, h⟩
    · exact ⟨w.length, le_rfl, by rwa [List.take_length]⟩
  · rintro ⟨j, hj, h⟩
    rcases hj.lt_or_eq with hlt | rfl
    · exact Or.inl ⟨j, hlt, h⟩
    · exact Or.inr (by rwa [List.take_length] at h)

/-- The reader ends in a rejected state exactly when `w` is not accepted along its path. -/
theorem mem_rejected_iff (w : List (Fin n)) :
    (reader ψ X Y).eval w ∈ rejected ψ ↔ ¬ AcceptAt ψ X Y w :=
  not_congr (accept_eval_iff w)

/-- An upper label strictly after the cut `π` needs a child at `π`. -/
theorem childAt_of_upper {π τ : List (Fin n)} {v : Var m} (hτ : τ ≠ [])
    (h : v ∈ ((reader ψ X Y).eval (π ++ τ)).U) : ChildAt ψ X π := by
  obtain ⟨a, ha, ht⟩ := UpperAt.factor ((mem_eval_U _ v).mp h)
  cases τ with
  | nil => exact (hτ rfl).elim
  | cons i τ =>
    cases ht with
    | cons hd hl _ =>
      exact ⟨_, by simpa using ha.comp (UpperAt.nil hd), _, hl⟩

/-- The latch is monotone along prefixes. -/
theorem eval_readyLatched_append {u τ : List (Fin n)}
    (h : ((reader ψ X Y).eval u).readyLatched = true) :
    ((reader ψ X Y).eval (u ++ τ)).readyLatched = true := by
  rw [DFA.eval, DFA.evalFrom_of_append]
  exact (evalFrom_readyLatched_iff _ τ).mpr (Or.inl h)

/-- Readiness at a cut sets the latch at every strictly later cut. -/
theorem eval_readyLatched_of_ready {u τ : List (Fin n)} (hτ : τ ≠ []) (h : ReadyAt ψ X Y u) :
    ((reader ψ X Y).eval (u ++ τ)).readyLatched = true := by
  rw [DFA.eval, DFA.evalFrom_of_append]
  refine (evalFrom_readyLatched_iff _ τ).mpr (Or.inr ⟨0, List.length_pos_iff.mpr hτ, ?_⟩)
  simp only [List.take_zero, DFA.evalFrom_nil]
  exact (ready_eval_iff u).mpr h

end Semantics

section Interface

variable {ψ : ConstraintSystem n (2 * k)} {X Y : Var (2 * k)}

/-- Bundle the label DFA, admission relation, and rejected states into a `Reader`. -/
def toReader (ψ : ConstraintSystem n (2 * k)) (X Y : Var (2 * k)) :
    Reader (Fin n) (State (2 * k)) where
  dfa := reader ψ X Y
  admitted := Admitted
  rejected := rejected ψ

instance instDecidableToReaderAdmitted (ψ : ConstraintSystem n (2 * k)) (X Y : Var (2 * k)) :
    DecidableRel (toReader ψ X Y).admitted :=
  instDecidableRelAdmitted

instance instDecidableToReaderRejected (ψ : ConstraintSystem n (2 * k)) (X Y : Var (2 * k)) :
    DecidablePred (· ∈ (toReader ψ X Y).rejected) :=
  instDecidableMemRejected ψ

/-- The label reader has the rejected-path property: a prefix between two rejected
prefixes is rejected, and on a rejected word every admitted comparison ends at or before
the first rejected prefix. -/
instance instRejectedPath : (toReader ψ X Y).RejectedPath where
  between := by
    intro v u w hvu huw hv hw
    change (reader ψ X Y).eval v ∈ rejected ψ at hv
    change (reader ψ X Y).eval w ∈ rejected ψ at hw
    change (reader ψ X Y).eval u ∈ rejected ψ
    rw [mem_rejected_iff] at hv hw ⊢
    obtain ⟨τ₂, rfl⟩ := huw
    intro hacc
    rcases (accept_eval_iff u).mpr hacc with hb | hr | ⟨p, -, hp⟩
    · exact hw ((accept_eval_iff _).mp (Or.inl (eval_readyLatched_append hb)))
    · by_cases hτ : τ₂ = []
      · subst τ₂; rw [List.append_nil] at hw; exact hw hacc
      · rw [ready_eval_iff] at hr
        exact hw ((accept_eval_iff _).mp (Or.inl (eval_readyLatched_of_ready hτ hr)))
    · obtain ⟨τ₁, rfl⟩ := hvu
      by_cases hτ : τ₁ = []
      · subst τ₁; rw [List.append_nil] at hacc; exact hv hacc
      · exact hv (Or.inr (childAt_of_upper hτ hp))
  earlyAdmission := by
    intro w J _ hJ s e hse he _ hr
    by_contra hlt
    rw [not_le] at hlt
    have hc : ¬ ChildAt ψ X (w.take J) := by
      have h : (reader ψ X Y).eval (w.take J) ∈ rejected ψ := hJ.2.1
      rw [mem_rejected_iff] at h
      exact fun hc => h (Or.inr hc)
    have hτ : (w.drop J).take (e - J) ≠ [] := by
      intro h
      rw [List.take_eq_nil_iff] at h
      rcases h with h | h
      · omega
      · rw [List.drop_eq_nil_iff] at h; omega
    have hcut : w.take e = w.take J ++ (w.drop J).take (e - J) := by
      rw [← List.take_add]; congr 1; omega
    obtain ⟨z, hz⟩ := admitted_upper hr
    rw [hcut] at hz
    exact hc (childAt_of_upper hτ hz)

end Interface

end DeciNSSE.LabelReader
