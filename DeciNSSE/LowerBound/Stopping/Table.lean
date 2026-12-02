import DeciNSSE.Reader.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Dedup

/-! # Finite stopping tables and state numbering

A `StoppingTable α` is a finite-state reader with an absorbing nontarget sink,
transitions stopping at target states, and an irreflexive admission relation.
`StoppingTable.ofStates` numbers a finite list of control states (placing the
start at `0` and the sink just past the listed states); `discover` enumerates
reachable states by bounded BFS; and `Numbering` transports runs, targets, and
admissions between control states and their numbered indices.

## Main declarations

- `StoppingTable`, `StoppingTable.dfa`, `StoppingTable.toReader`, `StoppingTable.Hole`
- `StoppingTable.ofStates`, `StoppingTable.decode`, `StoppingTable.ofStates_size`,
  `StoppingTable.decode_size`
- `discover`, `discover_spec`, `discover_closed`
- `Numbering`, `Numbering.read_step`, `Numbering.target_iff`, `Numbering.pair_iff`
-/

namespace DeciNSSE.LowerBound

variable {α β σ : Type*}

/-- Finite stopping tables with an absorbing nontarget sink and irreflexive admissions. -/
structure StoppingTable (α : Type*) where
  /-- The number of states in the table. -/
  size : ℕ
  /-- The initial state. -/
  start : Fin size
  /-- The absorbing state entered after a target. -/
  sink : Fin size
  /-- The transition on a state and an input letter. -/
  step : Fin size → α → Fin size
  /-- The states designated as rejected endpoints. -/
  target : Finset (Fin size)
  /-- The ordered state pairs whose suffix comparisons are admitted. -/
  pairs : Finset (Fin size × Fin size)
  /-- The start state is outside the target. -/
  start_clear : start ∉ target
  /-- The absorbing sink is outside the target. -/
  sink_clear : sink ∉ target
  /-- Every transition from the sink returns to the sink. -/
  absorb : ∀ a, step sink a = sink
  /-- Every transition from a target goes directly to the sink. -/
  stop : ∀ q ∈ target, ∀ a, step q a = sink
  /-- A state never admits a comparison with itself. -/
  irrefl : ∀ q, (q, q) ∉ pairs

namespace StoppingTable

/-- The table's deterministic reader uses its designated start and target set. -/
def dfa (M : StoppingTable α) : DFA α (Fin M.size) :=
  ⟨M.step, M.start, ↑M.target⟩

/-- Every word keeps the absorbing sink at the sink. -/
theorem evalFrom_sink (M : StoppingTable α) (w : List α) :
    M.dfa.evalFrom M.sink w = M.sink := by
  induction w with
  | nil => rfl
  | cons a w ih => simpa [DFA.evalFrom_cons, StoppingTable.dfa, M.absorb] using ih

/-- No nonempty continuation from a target state reaches a target state again. -/
theorem not_target_after_target (M : StoppingTable α) {q : Fin M.size}
    (hq : q ∈ M.target) {w : List α} (hw : w ≠ []) :
    M.dfa.evalFrom q w ∉ M.target := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a w =>
    change M.dfa.evalFrom (M.step q a) w ∉ M.target
    rw [M.stop q hq, M.evalFrom_sink]
    exact M.sink_clear

/-- View a stopping table as a `Reader`. -/
def toReader (M : StoppingTable α) : Reader α (Fin M.size) where
  dfa := M.dfa
  admitted q r := (q, r) ∈ M.pairs
  rejected := ↑M.target

instance instDecidableMemToReaderRejected (M : StoppingTable α) :
    DecidablePred (· ∈ M.toReader.rejected) :=
  fun q => inferInstanceAs (Decidable (q ∈ M.target))

instance instDecidableToReaderAdmitted (M : StoppingTable α) :
    DecidableRel M.toReader.admitted :=
  fun q r => inferInstanceAs (Decidable ((q, r) ∈ M.pairs))

/-- A table hole is a word reaching a target without an admitted comparison of suffixes. -/
def Hole (M : StoppingTable α) (w : List α) : Prop :=
  M.toReader.IsHole w

instance instDecidableHole [DecidableEq α] (M : StoppingTable α) (w : List α) :
    Decidable (M.Hole w) :=
  inferInstanceAs (Decidable (M.toReader.IsHole w))

/-- Number the start state first, placing the absorbing sink at the index just past the listed
states. Missing transitions, including transitions to unlisted states, go to the sink. -/
def ofStates [DecidableEq σ] (states : List σ) (initial : σ)
    (go : σ → α → Option σ) (final : σ → Bool) (rel : σ → σ → Bool)
    (hi : final initial = false) : StoppingTable α :=
  let xs := initial :: states.erase initial
  let read (q : Fin (xs.length + 1)) := xs[q.val]?
  let sink : Fin (xs.length + 1) := ⟨xs.length, by omega⟩
  let code (s : σ) : Fin (xs.length + 1) :=
    ⟨xs.idxOf s, Nat.lt_succ_of_le List.idxOf_le_length⟩
  let targets := Finset.univ.filter (fun q => (read q).any final)
  { size := xs.length + 1
    start := ⟨0, by omega⟩
    sink := sink
    target := targets
    pairs := Finset.univ.filter (fun p => p.1 ≠ p.2 ∧
      (read p.1).any (fun s => (read p.2).any (rel s)))
    step q a := if q ∈ targets then sink else ((read q).bind (fun s => go s a)).elim sink code
    start_clear := by simp [targets, read, xs, hi]
    sink_clear := by simp [targets, read, sink]
    absorb a := by simp [targets, read, sink]
    stop q h a := ite_eq_left h
    irrefl q := by simp }

/-- Decode one codeword at a time. Phase zero is a token boundary. A left
transition retains a partial code, and a right transition emits a letter and
resets the phase. Only boundary states carry targets or admissions. -/
def decode (M : StoppingTable α) (phases : ℕ)
    (parse : ℕ → β → Option (ℕ ⊕ α)) : StoppingTable β :=
  let states := (List.finRange M.size).flatMap fun q => (List.range phases).map (q, ·)
  let go (s : Fin M.size × ℕ) (a : β) := (parse s.2 a).map fun
    | .inl phase => (s.1, phase)
    | .inr letter => (M.step s.1 letter, 0)
  let final (s : Fin M.size × ℕ) := s.2 == 0 && s.1 ∈ M.target
  let rel (s r : Fin M.size × ℕ) := s.2 == 0 && r.2 == 0 && (s.1, r.1) ∈ M.pairs
  ofStates states (M.start, 0) go final rel (by simp [final, M.start_clear])

/-- Numbering a list that already contains the start adds exactly one index for the sink. -/
theorem ofStates_size [DecidableEq σ] (states : List σ) (initial : σ)
    (go : σ → α → Option σ) (final : σ → Bool)
    (rel : σ → σ → Bool) (hi : final initial = false)
    (hin : initial ∈ states) :
    (ofStates states initial go final rel hi).size = states.length + 1 := by
  change (initial :: states.erase initial).length + 1 = _
  rw [List.length_cons, List.length_erase_of_mem hin]
  have := List.length_pos_of_mem hin
  omega

/-- A decoder with a positive number of phases has one state per table-state and phase pair,
plus the sink. -/
theorem decode_size (M : StoppingTable α) (phases : ℕ) (hp : 0 < phases)
    (parse : ℕ → β → Option (ℕ ⊕ α)) :
    (M.decode phases parse).size = M.size * phases + 1 := by
  unfold decode
  rw [ofStates_size]
  · simp [List.length_flatMap, List.map_const', Nat.mul_comm]
  · exact List.mem_flatMap.mpr
      ⟨M.start, List.mem_finRange _, List.mem_map.mpr ⟨0, by simpa, rfl⟩⟩

end StoppingTable

/-- Breadth-first enumeration with a bound on the number of processed states.
A state enters the queue only on its first discovery. -/
def discover [DecidableEq σ] (alphabet : List α) (go : σ → α → Option σ)
    (fuel : ℕ) (initial : σ) : List σ :=
  let rec visit : ℕ → List σ → List σ → List σ
    | 0, _, seen => seen
    | _ + 1, [], seen => seen
    | i + 1, s :: todo, seen =>
      let fresh := ((alphabet.filterMap (go s)).dedup).filter (· ∉ seen)
      visit i (todo ++ fresh) (fresh ++ seen)
  visit fuel [initial] [initial]

private theorem visit_spec [DecidableEq σ] (alphabet : List α)
    (go : σ → α → Option σ) (P : σ → Prop)
    (step : ∀ s, P s → ∀ a ∈ alphabet, ∀ r, go s a = some r → P r) :
    ∀ (k : ℕ) (todo seen : List σ), todo ⊆ seen → seen.Nodup → (∀ s ∈ seen, P s) →
      let xs := discover.visit alphabet go k todo seen
      (seen ⊆ xs ∧ xs.Nodup ∧ ∀ s ∈ xs, P s) ∧
      ∀ fuel, (∀ ys : List σ, ys.Nodup → (∀ x ∈ ys, P x) → ys.length ≤ fuel) →
        seen.length + k = fuel + todo.length →
        (∀ q ∈ seen, q ∉ todo → ∀ a ∈ alphabet, ∀ r, go q a = some r → r ∈ seen) →
        ∀ q ∈ xs, ∀ a ∈ alphabet, ∀ r, go q a = some r → r ∈ xs
  | 0, todo, seen, _, hn, hP =>
      ⟨⟨List.Subset.refl _, hn, hP⟩, fun fuel bound len done => by
        have hl := bound seen hn hP
        have he : todo = [] := List.length_eq_zero_iff.mp (by omega)
        exact fun q hq => done q hq (by simp [he])⟩
  | _ + 1, [], seen, _, hn, hP =>
      ⟨⟨List.Subset.refl _, hn, hP⟩, fun _ _ _ done q hq => done q hq (by simp)⟩
  | k + 1, q :: qs, seen, hsub, hn, hP => by
      let fresh := ((alphabet.filterMap (go q)).dedup).filter (· ∉ seen)
      have hmem (r) : r ∈ fresh ↔ (∃ a ∈ alphabet, go q a = some r) ∧ r ∉ seen := by
        simp [fresh, List.mem_filterMap]
      have hsub' : qs ++ fresh ⊆ fresh ++ seen := fun r h =>
        (List.mem_append.mp h).elim
          (fun h => List.mem_append_right _ (hsub (List.mem_cons_of_mem q h)))
          (List.mem_append_left _)
      have hn' : (fresh ++ seen).Nodup := List.nodup_append.mpr
        ⟨(List.nodup_dedup _).filter _, hn, fun _ hx _ hy e => ((hmem _).mp hx).2 (e ▸ hy)⟩
      have hP' : ∀ r ∈ fresh ++ seen, P r := fun r hr =>
        (List.mem_append.mp hr).elim
          (fun h => let ⟨a, ha, he⟩ := ((hmem _).mp h).1
            step q (hP _ (hsub List.mem_cons_self)) a ha r he)
          (hP r)
      obtain ⟨⟨hinc, hnd, hinv⟩, hcl⟩ :=
        visit_spec alphabet go P step k (qs ++ fresh) (fresh ++ seen) hsub' hn' hP'
      refine ⟨⟨fun x hx => hinc (List.mem_append_right _ hx), hnd, hinv⟩,
        fun fuel bound len done => hcl fuel bound ?_ ?_⟩
      · simp only [List.length_append, List.length_cons] at len ⊢; omega
      · intro r hr notTodo a ha t hgo
        by_cases ht : t ∈ seen
        · exact List.mem_append_right _ ht
        by_cases eq : r = q
        · subst r; exact List.mem_append_left _ ((hmem _).mpr ⟨⟨a, ha, hgo⟩, ht⟩)
        · simp only [List.mem_append, not_or] at notTodo
          have hr' := (List.mem_append.mp hr).resolve_left notTodo.2
          exact List.mem_append_right _ (done r hr' (by simp [eq, notTodo.1]) a ha t hgo)

/-- The discovered list contains the start, has distinct entries, and preserves every invariant
closed under successful transitions. -/
theorem discover_spec [DecidableEq σ] (alphabet : List α)
    (go : σ → α → Option σ) (fuel : ℕ)
    (start : σ) (P : σ → Prop) (hi : P start)
    (step : ∀ s, P s → ∀ a ∈ alphabet, ∀ r, go s a = some r → P r) :
    let xs := discover alphabet go fuel start
    start ∈ xs ∧ xs.Nodup ∧ ∀ s ∈ xs, P s :=
  let ⟨hinc, hnd, hinv⟩ := (visit_spec alphabet go P step fuel [start] [start]
    (fun _ h => h) (by simp) (by simpa using hi)).1
  ⟨hinc List.mem_cons_self, hnd, hinv⟩

/-- Once the processing allowance covers all distinct invariant states, the discovered list is
closed under all transitions on `alphabet`. -/
theorem discover_closed [DecidableEq σ] (alphabet : List α)
    (go : σ → α → Option σ) (fuel : ℕ)
    (start : σ) (P : σ → Prop) (hi : P start)
    (step : ∀ q, P q → ∀ a ∈ alphabet, ∀ r, go q a = some r → P r)
    (bound : ∀ xs : List σ, xs.Nodup → (∀ x ∈ xs, P x) → xs.length ≤ fuel) :
    let xs := discover alphabet go fuel start
    ∀ q ∈ xs, ∀ a ∈ alphabet, ∀ r, go q a = some r → r ∈ xs :=
  (visit_spec alphabet go P step fuel [start] [start]
    (fun _ h => h) (by simp) (by simpa using hi)).2 fuel bound (by simp [Nat.add_comm]) (by simp)

/-- A finite list of control states, partial transitions, targets and admissions specifies a
numbered stopping table with an extra sink. -/
structure Numbering (α σ : Type*) where
  /-- The finite list of control states to number. -/
  states : List σ
  /-- The initial control state. -/
  start : σ
  /-- The partial transition on one input letter. -/
  go : σ → α → Option σ
  /-- The Boolean target test. -/
  final : σ → Bool
  /-- The Boolean admission test on an ordered pair of controls. -/
  rel : σ → σ → Bool
  /-- The start control is outside the target. -/
  initial : final start = false

namespace Numbering

variable [DecidableEq σ] (P : Numbering α σ)

/-- Compile the finite control into a stopping table by numbering its states. -/
abbrev table := StoppingTable.ofStates P.states P.start P.go P.final P.rel P.initial

/-- Number the start first and keep the other entries of the state list in their original order. -/
abbrev names := P.start :: P.states.erase P.start

/-- Look up the control state at an index, returning `none` at the sink. -/
def read (q : Fin P.table.size) : Option σ := P.names[q.val]?

/-- The numbered start reads back as the initial control state. -/
@[simp] theorem read_start : P.read P.table.start = some P.start := rfl

/-- The permanent sink has no associated control state. -/
@[simp] theorem read_sink : P.read P.table.sink = none :=
  List.getElem?_eq_none (le_refl P.names.length)

/-- An index is a target exactly when it names a control state satisfying the final test. -/
theorem target_iff (q : Fin P.table.size) :
    q ∈ P.table.target ↔ ∃ s, P.read q = some s ∧ P.final s = true := by
  change q ∈ Finset.univ.filter (fun q => (P.read q).any P.final) ↔ _
  rw [Finset.mem_filter]
  cases hs : P.read q <;> simp
  exact fun _ => Finset.mem_univ _

/-- For an irreflexive control relation, a numbered pair is admitted exactly when its two
control states are related. -/
theorem pair_iff (irr : ∀ s, P.rel s s = false) (q r : Fin P.table.size) :
    (q, r) ∈ P.table.pairs ↔
      ∃ s t, P.read q = some s ∧ P.read r = some t ∧ P.rel s t = true := by
  change (q, r) ∈ Finset.univ.filter (fun p => p.1 ≠ p.2 ∧
    (P.read p.1).any (fun s => (P.read p.2).any (P.rel s))) ↔ _
  cases hs : P.read q <;> cases ht : P.read r <;> simp [hs, ht]
  intro h he
  subst r
  grind

private theorem read_code (s : σ) :
    P.names[P.names.idxOf s]? = if s ∈ P.names then some s else none := by
  split <;> rename_i h
  · exact List.getElem?_idxOf h
  · rw [List.idxOf_eq_length h]; simp

/-- Every listed control state receives an index. -/
theorem mem_names {s : σ} (hs : s ∈ P.states) : s ∈ P.names := by
  by_cases h : s = P.start
  · simp [names, h]
  · exact List.mem_cons_of_mem _ ((List.mem_erase_of_ne h).mpr hs)

/-- If the enumeration includes the start, every numbered name belongs to the original list. -/
theorem mem_states_of_mem_names (hi : P.start ∈ P.states) {s : σ}
    (hs : s ∈ P.names) : s ∈ P.states := by
  rcases List.mem_cons.mp hs with h | h
  · exact h ▸ hi
  · exact List.mem_of_mem_erase h

/-- A transition reads back as `r` exactly when a named nonfinal control takes the specified
letter to the numbered state `r`. -/
theorem read_step (q : Fin P.table.size) (a : α) (r : σ) :
    P.read (P.table.step q a) = some r ↔
      ∃ s, P.read q = some s ∧ P.final s = false ∧ P.go s a = some r ∧ r ∈ P.names := by
  by_cases ht : q ∈ P.table.target
  · rw [P.table.stop _ ht, read_sink]
    obtain ⟨s, hs, hf⟩ := (P.target_iff q).mp ht
    simp [hs, hf]
  · have eq : P.table.step q a = ((P.read q).bind (fun s => P.go s a)).elim P.table.sink
        (fun s => ⟨P.names.idxOf s, Nat.lt_succ_of_le List.idxOf_le_length⟩) := ite_eq_right ht
    rw [eq]
    cases hs : P.read q with
    | none => simp
    | some s =>
      have hf : P.final s = false := Bool.eq_false_iff.mpr
        (fun h => ht ((P.target_iff q).mpr ⟨s, hs, h⟩))
      cases he : P.go s a with
      | none => simp [he]
      | some v =>
        simp only [Option.bind_some, he, Option.elim_some,
          Option.some.injEq, exists_eq_left', hf, true_and]
        change P.names[P.names.idxOf v]? = some r ↔ _
        rw [read_code]; split <;> grind

end Numbering

end DeciNSSE.LowerBound
