import DeciNSSE.Reader.Basic

/-! # Transition readers and unary pumping

A `TransitionReader` records both the incoming core state and the letter read at each
positive cut (`some (c, a)`), with `none` for cut `0`, separating interior and terminal
admissions. Every `Reader` embeds as a `TransitionReader` (`TransitionReader.ofReader`)
whose holes are its nonempty reader holes.

A unary word `x^m` is a hole of a finite-core transition reader iff some `x^k` with
`1 ≤ k ≤ |C|` is a hole (`exists_unary_hole_iff`).

## Main declarations

- `TransitionReader`, `TransitionReader.dfa`, `TransitionReader.core`,
  `TransitionReader.cutLabel`, `TransitionReader.IsHole`: transition readers and holes.
- `TransitionReader.ofReader`, `TransitionReader.isHole_ofReader_iff`: embedding a
  `Reader` as a `TransitionReader`.
- `IsUnary`, `iterate_small`, `exists_unary_hole_iff`: unary words and orbit pumping.
-/

namespace DeciNSSE

open scoped List

/-- A transition reader with core transitions, separate interior and terminal admissions on
cut labels (`Option (C × Γ)`), and a final rejection predicate on the last transition. -/
structure TransitionReader (Γ C : Type*) where
  /-- The initial core state. -/
  start : C
  /-- The core transition function. -/
  step : C → Γ → C
  /-- Admission for comparisons ending strictly before the terminal cut. -/
  admitted : Option (C × Γ) → Option (C × Γ) → Prop
  /-- Admission for comparisons ending at the terminal cut. -/
  terminalAdmitted : Option (C × Γ) → Option (C × Γ) → Prop
  /-- Rejection predicate on the final core and final letter. -/
  finalRejected : C → Γ → Prop

namespace TransitionReader

variable {Γ C : Type*} (D : TransitionReader Γ C)

/-- The core DFA of a transition reader. -/
def dfa : DFA Γ C where
  step := D.step
  start := D.start
  accept := ∅

@[simp] theorem dfa_start : D.dfa.start = D.start := rfl
@[simp] theorem dfa_step : D.dfa.step = D.step := rfl

/-- The core state at cut `x` of `v`. -/
def core (v : List Γ) (x : ℕ) : C := D.dfa.eval (v.take x)

/-- The label of cut `x`: `none` at cut `0`, `some (c_x, v_x)` at cut `x + 1`. -/
def cutLabel (v : List Γ) : ℕ → Option (C × Γ)
  | 0 => none
  | x + 1 => (v[x]?).map fun a => (D.core v x, a)

/-- The label of cut `x + 1` for `x < |v|`. -/
theorem cutLabel_succ (v : List Γ) {x : ℕ} (hx : x < v.length) :
    D.cutLabel v (x + 1) = some (D.core v x, v[x]) := by
  simp [cutLabel, List.getElem?_eq_getElem hx]

/-- The final label is rejected and no interior or terminal comparison is admitted. -/
def IsHole (v : List Γ) : Prop :=
  (∃ c a, D.cutLabel v v.length = some (c, a) ∧ D.finalRejected c a) ∧
    (∀ s, s < v.length → ¬ D.terminalAdmitted (D.cutLabel v s) (D.cutLabel v v.length)) ∧
    (∀ s e, IsComparison v s e → e < v.length → ¬ D.admitted (D.cutLabel v s) (D.cutLabel v e))

/-- Holes of a transition reader are nonempty. -/
theorem IsHole.ne_nil {D : TransitionReader Γ C} {v : List Γ} (h : D.IsHole v) : v ≠ [] := by
  rintro rfl
  obtain ⟨⟨c, a, hl, -⟩, -⟩ := h
  simp [cutLabel] at hl

/-- The state reached by a cut label of a DFA. -/
def stateOf {α Q : Type*} (M : DFA α Q) : Option (Q × α) → Q
  | none => M.start
  | some (c, a) => M.step c a

/-- Lift a state-pair admission relation to cut labels. -/
def readerAdmitted {α Q : Type*} (R : Reader α Q) : Option (Q × α) → Option (Q × α) → Prop
  | _, none => False
  | L, some p => R.admitted (stateOf R.dfa L) (stateOf R.dfa (some p))

/-- View a `Reader` as a `TransitionReader` over its states. -/
def ofReader {α Q : Type*} (R : Reader α Q) : TransitionReader α Q where
  start := R.dfa.start
  step := R.dfa.step
  admitted := readerAdmitted R
  terminalAdmitted := readerAdmitted R
  finalRejected c a := R.dfa.step c a ∈ R.rejected

@[simp] theorem ofReader_dfa {α Q : Type*} (R : Reader α Q) :
    (ofReader R).dfa.step = R.dfa.step ∧ (ofReader R).dfa.start = R.dfa.start := ⟨rfl, rfl⟩

/-- The core run of `ofReader R` is the run of `R`. -/
theorem core_ofReader {α Q : Type*} (R : Reader α Q) (w : List α) (x : ℕ) :
    (ofReader R).core w x = R.run w x := rfl

/-- The state of cut `x` of `ofReader R` is `R.run w x`. -/
theorem stateOf_cutLabel {α Q : Type*} (R : Reader α Q) (w : List α) :
    ∀ x ≤ w.length, stateOf R.dfa ((ofReader R).cutLabel w x) = R.run w x
  | 0, _ => rfl
  | x + 1, hx => by
      rw [cutLabel_succ _ _ (by omega), stateOf, core_ofReader, Reader.run, Reader.run,
        List.take_succ_eq_append_getElem (by omega), DFA.eval_append_singleton]

/-- A nonempty word is a hole of `ofReader R` iff it is a hole of `R`. -/
theorem isHole_ofReader_iff {α Q : Type*} (R : Reader α Q) {w : List α} (hw : w ≠ []) :
    (ofReader R).IsHole w ↔ R.IsHole w := by
  obtain ⟨j, hlen⟩ : ∃ j, w.length = j + 1 :=
    ⟨w.length - 1, by have := List.length_pos_iff.mpr hw; omega⟩
  have hst := stateOf_cutLabel R w
  have hlab : (ofReader R).cutLabel w w.length = some (R.run w j, w[j]) := by
    rw [← core_ofReader R]; simp only [hlen]; exact cutLabel_succ _ w (by omega)
  have hfin : R.dfa.step (R.run w j) w[j] = R.run w w.length := by
    have := hst _ le_rfl
    rw [hlab] at this
    exact this
  have hrel (s e : ℕ) (hs : s ≤ w.length) (he : 0 < e) (hen : e ≤ w.length) :
      readerAdmitted R ((ofReader R).cutLabel w s) ((ofReader R).cutLabel w e) ↔
        R.admitted (R.run w s) (R.run w e) := by
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    rw [cutLabel_succ _ _ (by omega)]
    change R.admitted (stateOf R.dfa ((ofReader R).cutLabel w s))
      (stateOf R.dfa (some ((ofReader R).core w e', w[e']))) ↔ _
    rw [← cutLabel_succ _ _ (by omega), hst s hs, hst _ hen]
  unfold IsHole Reader.IsHole
  refine and_congr ⟨fun ⟨_, _, h, hr⟩ => by
      rw [hlab] at h; cases h; change R.dfa.step _ _ ∈ _ at hr; rwa [hfin] at hr,
    fun hr => ⟨_, _, hlab, by change R.dfa.step _ _ ∈ _; rwa [hfin]⟩⟩ ?_
  constructor
  · rintro ⟨hE, hI⟩ s e hc hr
    have hR := (hrel s e (by have := hc.1; have := hc.2.1; omega)
      (by have := hc.1; omega) hc.2.1).mpr hr
    rcases lt_or_eq_of_le hc.2.1 with he | rfl
    · exact hI s e hc he hR
    · exact hE s hc.1 hR
  · intro h
    refine ⟨fun s hs hr => h s w.length ⟨hs, le_rfl, by simp⟩
        ((hrel s w.length hs.le (by rw [hlen]; omega) le_rfl).mp hr),
      fun s e hc _ hr => h s e hc ((hrel s e (by have := hc.1; have := hc.2.1; omega)
        (by have := hc.1; omega) hc.2.1).mp hr)⟩

end TransitionReader

section Unary

/-- A word whose letters are all equal. -/
def IsUnary {β : Type*} (u : List β) : Prop := ∀ a ∈ u, ∀ b ∈ u, a = b

/-- The core run of `x^m` is the orbit of `start` under `step · x`. -/
theorem core_replicate {Γ C : Type*} (D : TransitionReader Γ C) (x : Γ) (m : ℕ) :
    ∀ k ≤ m, D.core (List.replicate m x) k = (fun c => D.step c x)^[k] D.start := by
  intro k hk
  rw [TransitionReader.core, List.take_replicate, Nat.min_eq_left hk]
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ', DFA.eval_append_singleton, ih m (by omega),
      Function.iterate_succ_apply']
    rfl

/-- Every iterate `f^[n] c` in a finite set `C` equals `f^[t] c` for some `t ≤ n` with
`t < Fintype.card C`. -/
theorem iterate_small {C : Type*} [Fintype C] (f : C → C) (c : C) :
    ∀ n, ∃ t, t ≤ n ∧ t < Fintype.card C ∧ f^[t] c = f^[n] c := by
  intro n
  let A : DFA Unit C := ⟨fun q _ => f q, c, ∅⟩
  have heval (w : List Unit) (q : C) : A.evalFrom q w = f^[w.length] q := by
    induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
      simpa only [DFA.evalFrom_cons, List.length_cons, Function.iterate_succ_apply]
        using ih (f q)
  obtain ⟨w, hw, hcard, he⟩ := exists_short_evalFrom A c (List.replicate n ())
  exact ⟨w.length, by simpa using hw.length_le, hcard, by simpa only
    [heval, List.length_replicate] using he⟩

/-- A transition reader with finitely many cores has a unary hole `x^m` iff it has one
with `1 ≤ m ≤ |C|`. -/
theorem exists_unary_hole_iff {Γ C : Type*} [Fintype C] (D : TransitionReader Γ C) (x : Γ) :
    (∃ m, D.IsHole (List.replicate m x)) ↔
      ∃ m, 1 ≤ m ∧ m ≤ Fintype.card C ∧ D.IsHole (List.replicate m x) := by
  refine ⟨fun ⟨m, hm⟩ => ?_, fun ⟨m, _, _, hm⟩ => ⟨m, hm⟩⟩
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
    rcases m with _ | m'
    · exact absurd rfl hm.ne_nil
    · exact ⟨m', rfl⟩
  obtain ⟨t, ht, htC, hte⟩ := iterate_small (fun c => D.step c x) D.start m'
  refine ⟨t + 1, by omega, by omega, ?_⟩
  have hsplit : List.replicate (m' + 1) x =
      List.replicate (t + 1) x ++ List.replicate (m' + 1 - (t + 1)) x := by
    rw [← List.replicate_add]; congr 1; omega
  have hlab : ∀ k ≤ t + 1,
      D.cutLabel (List.replicate (t + 1) x) k = D.cutLabel (List.replicate (m' + 1) x) k := by
    intro k hk
    rcases k with _ | k
    · rfl
    · simp only [TransitionReader.cutLabel, TransitionReader.core, hsplit]
      rw [List.getElem?_append_left (by simp; omega),
        List.take_append_of_le_length (by simp; omega)]
  have hfin : D.cutLabel (List.replicate (t + 1) x) (t + 1) =
      D.cutLabel (List.replicate (m' + 1) x) (m' + 1) := by
    rw [D.cutLabel_succ _ (by simp), D.cutLabel_succ _ (by simp),
      core_replicate D x _ t (by omega), core_replicate D x _ m' (by omega), hte]
    simp
  obtain ⟨⟨c, a, hl, hT⟩, hE, hI⟩ := hm
  simp only [List.length_replicate] at hl hE hI
  refine ⟨⟨c, a, ?_, hT⟩, fun s hs => ?_, fun s e hc he => ?_⟩
  · rw [List.length_replicate, hfin, hl]
  · rw [List.length_replicate] at hs ⊢
    rw [hfin, hlab s hs.le]
    exact hE s (by omega)
  · rw [List.length_replicate] at he
    have he1 : e ≤ t + 1 := by simpa using hc.2.1
    have hc' : IsComparison (List.replicate (m' + 1) x) s e := by
      refine ⟨hc.1, by simp; omega, ?_⟩
      rw [List.drop_replicate, List.drop_replicate,
        show m' + 1 - s = (m' + 1 - e) + (e - s) by have := hc.1; omega, List.replicate_add]
      exact List.prefix_append _ _
    rw [hlab s (by have := hc.1; omega), hlab e he.le]
    exact hI s e hc' (by omega)

end Unary

end DeciNSSE
