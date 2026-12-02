import DeciNSSE.Reader.Basic
import DeciNSSE.Data.Words

/-! # Finite covering automata

Terminal comparisons and admitted periodic lassos give finite-state sufficient
conditions for a word not to be a reader hole. State witness words describe a
finite closed set of cover states.

## Main declarations

- `Certificates.Lasso`, `Certificates.LassoState`, `Certificates.CoverState`:
  lassos (`stem`, `period`) and states of the covering automaton.
- `Certificates.Cover`: a side cover certificate (`window`, `lassos`, `stateWitnesses`).
- `Certificates.checkCover`, `Certificates.checkCover_sound`: executable cover check
  and soundness against reader holes.
-/

namespace DeciNSSE.Certificates

open Words
open scoped List

/-- A lasso is specified by a stem word and a nonempty period. -/
structure Lasso (α : Type*) where
  /-- Word leading from the initial state to the start of the period. -/
  stem : List α
  /-- Nonempty periodic word witnessing an admitted comparison. -/
  period : List α
  deriving DecidableEq

/-- A position in a lasso records the unread suffix of the current period and whether
at least one full period has already been traversed. -/
structure LassoState (α : Type*) where
  /-- The underlying lasso. -/
  lasso : Lasso α
  /-- Remaining unread suffix of the current period repetition. -/
  rest : List α
  /-- Whether at least one full repetition of `lasso.period` has been completed. -/
  wrapped : Bool
  deriving DecidableEq

/-- The finite memory used to cover words. -/
structure CoverState (α Q : Type*) where
  /-- Current reader state. -/
  reader : Q
  /-- Bounded root prefixes of candidate comparisons. -/
  roots : Finset (Q × List α)
  /-- Pending suffix continuations from admitted comparisons. -/
  pendingSuffixes : Finset (List α)
  /-- Active lasso positions. -/
  active : Finset (LassoState α)
  deriving DecidableEq

/-- A side certificate supplies a terminal window, admitted lassos, and witness words
spanning a closed set of cover states. -/
structure Cover (α : Type*) where
  /-- Maximum window length for terminal comparisons. -/
  window : ℕ
  /-- Admitted periodic lassos. -/
  lassos : List (Lasso α)
  /-- Witness words whose cover states form a closed covering set. -/
  stateWitnesses : List (List α)

/-! ### Semantics and hole exclusion -/

section Semantics

variable {α Q : Type*} (R : Reader α Q)

/-- A lasso's period witnesses admission at its stem's target state. -/
def ValidLasso (r : Lasso α) : Prop :=
  r.period ≠ [] ∧ R.admitted (R.dfa.eval r.stem) (R.dfa.eval (r.stem ++ r.period))

/-- A comparison with a finite continuation still to be read. -/
def Pending (w t : List α) : Prop :=
  ∃ u v z, w = u ++ v ++ z ∧ v ≠ [] ∧
    R.admitted (R.dfa.eval u) (R.dfa.eval (u ++ v)) ∧ z ++ t <+: v ++ z ++ t

/-- The semantic meaning of an active lasso position. -/
def Tracks (w : List α) (p : LassoState α) : Prop :=
  ValidLasso R p.lasso ∧ ∃ u z j, w = u ++ z ∧ R.dfa.eval u = R.dfa.eval p.lasso.stem ∧
    z ++ p.rest = pow p.lasso.period (j + 1) ∧
    (p.wrapped = true → p.lasso.period.length ≤ z.length)

/-- Every stored item has a witness along the input word. -/
def Invariant (b : ℕ) (w : List α) (s : CoverState α Q) : Prop :=
  s.reader = R.dfa.eval w ∧
  (∀ p ∈ s.roots, ∃ u v, w = u ++ v ∧ v ≠ [] ∧ p.1 = R.dfa.eval u ∧ p.2 = v.take b) ∧
  (∀ t ∈ s.pendingSuffixes, Pending R w t) ∧
  (∀ p ∈ s.active, Tracks R w p)

/-- Acceptance, a pending suffix comparison, or a wrapped lasso covers the current word. -/
def Covered (s : CoverState α Q) : Prop :=
  s.reader ∉ R.rejected ∨ s.pendingSuffixes.Nonempty ∨ ∃ p ∈ s.active, p.wrapped = true

private theorem prefix_short {t v : List α} {b : ℕ} (ht : t.length ≤ b)
    (h : t <+: v.take b ++ t) : t <+: v ++ t := by
  by_cases hv : v.length ≤ b
  · simpa [List.take_of_length_le hv] using h
  · have ht' : t.length ≤ (v.take b).length := by simp; omega
    exact ((List.isPrefix_append_of_length ht').mp h).trans
      ((List.take_prefix b v).trans (List.prefix_append v t))

private theorem prefix_cancel_future {z v t : List α}
    (h : z ++ t <+: v ++ z ++ t) : z <+: v ++ z :=
  (List.isPrefix_append_of_length (by simp)).mp ((List.prefix_append z t).trans h)

private theorem take_extend (v : List α) (b : ℕ) (a : α) :
    (v.take b ++ [a]).take b = (v ++ [a]).take b := by
  by_cases h : v.length ≤ b
  · rw [List.take_of_length_le h]
  · rw [List.take_append_of_le_length (by simp; omega), List.take_take,
      min_self, List.take_append_of_le_length (by omega)]

/-- A pending comparison already prevents a hole before its continuation. -/
theorem pending_not_hole {w t : List α} (h : Pending R w t) : ¬ R.IsHole w := by
  obtain ⟨u, v, z, rfl, hv, hr, hp⟩ := h
  intro hh
  have hn := (R.isHole_iff _).mp hh |>.2
  apply hn u.length (u ++ v).length
  · have := List.length_pos_iff.mpr hv
    simp only [List.length_append]; omega
  · simp
  · rw [List.drop_left, List.append_assoc, List.drop_left]
    exact prefix_cancel_future hp
  · rw [List.take_left, List.append_assoc, List.take_left]
    exact hr

/-- A wrapped admitted lasso supplies a suffix comparison. -/
theorem tracks_not_hole {w : List α} {p : LassoState α}
    (h : Tracks R w p) (hm : p.wrapped = true) : ¬ R.IsHole w := by
  obtain ⟨⟨hv, hr⟩, u, z, j, rfl, hq, hz, hlen⟩ := h
  have hp : z <+: pow p.lasso.period (j + 1) := ⟨p.rest, hz⟩
  have hvz : p.lasso.period <+: z :=
    List.prefix_of_prefix_length_le (by simp only [Words.pow_succ]; exact List.prefix_append _ _)
      hp (hlen hm)
  obtain ⟨t, rfl⟩ := hvz
  have ht : t <+: pow p.lasso.period j := by
    simpa only [Words.pow_succ, List.prefix_append_right_inj] using hp
  apply pending_not_hole R (t := [])
  refine ⟨u, p.lasso.period, t, by simp [List.append_assoc], hv, ?_, ?_⟩
  · rw [DFA.eval, DFA.evalFrom_of_append] at hr ⊢
    change R.dfa.evalFrom R.dfa.start u = R.dfa.evalFrom R.dfa.start p.lasso.stem at hq
    rwa [hq]
  · simpa using prefix_append_of_prefix_pow j ht

end Semantics

/-! ### Covering automaton transitions -/

section Automaton

variable {α Q : Type*} [DecidableEq α] (R : Reader α Q)

/-- Consume one letter at a lasso position, cycling after a full period. -/
def advance (a : α) (p : LassoState α) : Finset (LassoState α) :=
  match p.rest with
  | [] => ∅
  | c :: t => if c = a then
      {⟨p.lasso, if t = [] then p.lasso.period else t, p.wrapped || decide (t = [])⟩}
    else ∅

private theorem advance_tracks {w : List α} {p p' : LassoState α} {a : α}
    (h : Tracks R w p) (hp : p' ∈ advance a p) : Tracks R (w ++ [a]) p' := by
  obtain ⟨hv, u, z, j, hw, hq, hz, hm⟩ := h
  cases ht : p.rest with
  | nil => simp [advance, ht] at hp
  | cons c t =>
    simp only [advance, ht] at hp
    split at hp <;> rename_i ha
    · subst c
      simp only [Finset.mem_singleton] at hp
      subst p'
      refine ⟨hv, u, z ++ [a], if t = [] then j + 1 else j, ?_, hq, ?_, ?_⟩
      · simp [hw, List.append_assoc]
      · by_cases he : t = []
        · subst t
          change (z ++ [a]) ++ p.lasso.period = pow p.lasso.period (j + 1 + 1)
          rw [← pow_append]
          congr 1
          simpa [ht] using hz
        · simpa [he, ht, List.append_assoc] using hz
      · simp only [Bool.or_eq_true, decide_eq_true_eq]
        rintro (hm' | he)
        · have := hm hm'; simp only [List.length_append, List.length_singleton]; omega
        · subst t
          have hl := congrArg List.length hz
          simp only [ht, List.length_append, List.length_cons, List.length_nil, length_pow] at hl
          have := Nat.le_mul_of_pos_left p.lasso.period.length (show 0 < j + 1 by omega)
          simp only [List.length_append, List.length_singleton]; omega
    · simp at hp

variable [DecidableEq Q]

/-- Lassos beginning at the current reader state. -/
def starts (lassos : List (Lasso α)) (q : Q) : Finset (LassoState α) :=
  (lassos.filter fun r => R.dfa.eval r.stem = q).toFinset.image fun r => ⟨r, r.period, false⟩

/-- Initial cover state. -/
def initial (lassos : List (Lasso α)) : CoverState α Q :=
  ⟨R.dfa.start, ∅, ∅, starts R lassos R.dfa.start⟩

/-- Extend pending roots, retaining at most the window length. -/
def nextRoots (b : ℕ) (s : CoverState α Q) (a : α) : Finset (Q × List α) :=
  insert (s.reader, [a].take b)
    (s.roots.image fun p => (p.1, (p.2 ++ [a]).take b))

private theorem starts_tracks (lassos : List (Lasso α)) (hv : ∀ r ∈ lassos, ValidLasso R r)
    (w : List α) (p : LassoState α) (hp : p ∈ starts R lassos (R.dfa.eval w)) : Tracks R w p := by
  simp only [starts, Finset.mem_image, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq] at hp
  obtain ⟨r, ⟨hr, hq⟩, rfl⟩ := hp
  exact ⟨hv r hr, w, [], 0, by simp, hq.symm, by simp, by simp⟩

private theorem roots_witness (b : ℕ) {w : List α} {s : CoverState α Q}
    (h : Invariant R b w s) (a : α) {p : Q × List α} (hp : p ∈ nextRoots b s a) :
    ∃ u v, w ++ [a] = u ++ v ∧ v ≠ [] ∧ p.1 = R.dfa.eval u ∧ p.2 = v.take b := by
  rcases Finset.mem_insert.mp hp with rfl | hp
  · exact ⟨w, [a], rfl, by simp, h.1, rfl⟩
  · obtain ⟨p₀, hp₀, he⟩ := Finset.mem_image.mp hp
    subst p
    obtain ⟨u, v, hw, hv, hq, ht⟩ := h.2.1 p₀ hp₀
    exact ⟨u, v ++ [a], by simp [hw, List.append_assoc], by simp,
      hq, by simp only [ht, take_extend]⟩

variable [DecidableRel R.admitted]

instance instDecidableValidLasso (r : Lasso α) : Decidable (ValidLasso R r) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Deterministic covering-automaton transition. -/
def step (b : ℕ) (lassos : List (Lasso α)) (s : CoverState α Q) (a : α) :
    CoverState α Q :=
  let q := R.dfa.step s.reader a
  let roots := nextRoots b s a
  let tails := s.pendingSuffixes.biUnion fun t => match t with
    | [] => ∅
    | c :: t => if c = a then {t} else ∅
  let fresh := (roots.filter fun p => R.admitted p.1 q).image fun p => (pow p.2 b).take b
  ⟨q, roots, tails ∪ fresh,
    s.active.biUnion (advance a) ∪ starts R lassos q⟩

/-- Cover state reached by a word. -/
def run (b : ℕ) (lassos : List (Lasso α)) (w : List α) : CoverState α Q :=
  w.foldl (step R b lassos) (initial R lassos)

@[simp] theorem run_nil (b : ℕ) (lassos : List (Lasso α)) :
    run R b lassos [] = initial R lassos := rfl

@[simp] theorem run_append (b : ℕ) (lassos : List (Lasso α)) (w : List α) (a : α) :
    run R b lassos (w ++ [a]) = step R b lassos (run R b lassos w) a := by
  simp [run, List.foldl_append]

/-- The semantic witnesses are preserved by each covering-automaton transition. -/
theorem invariant_step (b : ℕ) (lassos : List (Lasso α))
    (hv : ∀ r ∈ lassos, ValidLasso R r) {w : List α} {s : CoverState α Q}
    (h : Invariant R b w s) (a : α) :
    Invariant R b (w ++ [a]) (step R b lassos s a) := by
  refine ⟨by simpa only [step, DFA.eval_append_singleton] using congrArg (R.dfa.step · a) h.1,
    (fun _ hp => roots_witness R b h a hp), ?_, ?_⟩
  · intro t ht
    rcases Finset.mem_union.mp ht with ht | ht
    · obtain ⟨r, hr, ht⟩ := Finset.mem_biUnion.mp ht
      cases r with
      | nil => simp at ht
      | cons c r =>
        change t ∈ (if c = a then {r} else ∅) at ht
        split at ht <;> rename_i ha
        · subst c
          obtain rfl := Finset.mem_singleton.mp ht
          obtain ⟨u, v, z, hw, hn, hadm, hp⟩ := h.2.2.1 _ hr
          refine ⟨u, v, z ++ [a], by simp [hw, List.append_assoc], hn, hadm, ?_⟩
          simpa only [List.append_assoc, List.singleton_append] using hp
        · simp at ht
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hp, hadm⟩ := Finset.mem_filter.mp hp
      obtain ⟨u, v, hw, hn, hq, ht⟩ := roots_witness R b h a hp
      refine ⟨u, v, [], by simpa using hw, hn, ?_, ?_⟩
      · rw [hq, h.1, ← DFA.eval_append_singleton, hw] at hadm
        exact hadm
      · simp only [List.nil_append, List.append_nil]
        apply prefix_short (b := b) (by simp)
        rw [ht]
        exact prefix_append_of_prefix_pow b (List.take_prefix b _)
  · intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨p', hp', ha⟩ := Finset.mem_biUnion.mp hp
      exact advance_tracks R (h.2.2.2 p' hp') ha
    · rw [h.1, ← DFA.eval_append_singleton] at hp
      exact starts_tracks R lassos hv _ _ hp

/-- All reachable cover states carry valid comparison witnesses. -/
theorem run_invariant (b : ℕ) (lassos : List (Lasso α))
    (hv : ∀ r ∈ lassos, ValidLasso R r) (w : List α) :
    Invariant R b w (run R b lassos w) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, by simp [initial], by simp [initial], ?_⟩
    exact starts_tracks R lassos hv []
  | append_singleton w a ih =>
    rw [run_append]
    exact invariant_step R b lassos hv ih a

/-- Coverage of a reachable cover state rules out a reader hole. -/
theorem covered_not_hole (b : ℕ) (lassos : List (Lasso α))
    (hv : ∀ r ∈ lassos, ValidLasso R r) (w : List α)
    (hc : Covered R (run R b lassos w)) : ¬ R.IsHole w := by
  have h := run_invariant R b lassos hv w
  rcases hc with hc | ⟨t, ht⟩ | ⟨p, hp, hm⟩
  · intro hh
    exact hc (h.1 ▸ (R.isHole_iff w).mp hh |>.1)
  · exact pending_not_hole R (h.2.2.1 t ht)
  · exact tracks_not_hole R (h.2.2.2 p hp) hm

variable [DecidablePred (· ∈ R.rejected)]

instance instDecidableCovered (s : CoverState α Q) : Decidable (Covered R s) :=
  inferInstanceAs (Decidable (_ ∨ _ ∨ _))

variable [Fintype α]

/-- Check lasso admissions, initial membership, coverage, and closure under letters. -/
def checkCover (cert : Cover α) : Bool :=
  let states := (cert.stateWitnesses.map (run R cert.window cert.lassos)).toFinset
  decide ((∀ r ∈ cert.lassos, ValidLasso R r) ∧ initial R cert.lassos ∈ states ∧
    ∀ s ∈ states, Covered R s ∧ ∀ a, step R cert.window cert.lassos s a ∈ states)

/-- A closed cover contains the cover state of every word, hence rules out all holes. -/
theorem checkCover_sound (cert : Cover α) (hc : checkCover R cert = true) :
    ∀ w, ¬ R.IsHole w := by
  simp only [checkCover, decide_eq_true_eq] at hc
  obtain ⟨hr, hi, hs⟩ := hc
  have reach (w : List α) : run R cert.window cert.lassos w ∈
      (cert.stateWitnesses.map (run R cert.window cert.lassos)).toFinset := by
    induction w using List.reverseRecOn with
    | nil => exact hi
    | append_singleton w a ih =>
      rw [run_append]
      exact (hs _ ih).2 a
  intro w
  exact covered_not_hole R cert.window cert.lassos hr w (hs _ (reach w)).1

end Automaton

end DeciNSSE.Certificates
