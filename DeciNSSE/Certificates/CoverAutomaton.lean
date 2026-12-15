import DeciNSSE.Checker.Path

/-! # Finite covers of the path search

Each witness word represents a cut and a finite history of suffix tests.
A closed cover excludes every passing word. An impossible prefix needs no
successors, since constant and same-cut conflicts persist on every extension.

Search and verification use the same transition. The verifier recomputes
it from each certificate word and checks closure independently of search.
-/

namespace DeciNSSE.Certificates

open Words Checker
open scoped List

/-- A lasso is specified by a stem word and a nonempty period. -/
structure Lasso (α : Type*) where
  /-- Word leading from the initial state to the start of the period. -/
  stem : List α
  /-- Nonempty periodic word witnessing a conflict. -/
  period : List α
  deriving DecidableEq, Ord, Hashable

/-- A position in a lasso records the unread suffix of the current period and whether
at least one full period has already been traversed. -/
structure LassoState (α : Type*) where
  /-- The underlying lasso. -/
  lasso : Lasso α
  /-- Remaining unread suffix of the current period repetition. -/
  rest : List α
  /-- Whether at least one full repetition of `lasso.period` has been completed. -/
  wrapped : Bool
  deriving DecidableEq, Ord, Hashable

/-- A side certificate supplies a terminal window, validated lassos, and witness words
spanning a closed set of cover states. -/
structure Cover (α : Type*) where
  /-- Maximum window length for terminal comparisons. -/
  window : ℕ
  /-- Periodic lassos. -/
  lassos : List (Lasso α)
  /-- Witness words whose cover states form a closed covering set. -/
  stateWitnesses : List (List α)

/-- Canonical lists allow hashing search nodes without trusting a hash in the proof. -/
private def canonical {α : Type} [DecidableEq α] [Ord α] (xs : List α) :=
  xs.dedup.mergeSort fun a b => compare a b != .gt

@[simp] private theorem mem_canonical {α : Type} [DecidableEq α] [Ord α] {x : α} {xs} :
    x ∈ canonical xs ↔ x ∈ xs := by simp [canonical]

private local instance {α β : Type} [Ord α] [Ord β] : Ord (α × β) := lexOrd

/-- Memory of earlier cuts, their matching extensions, and periodic comparisons. -/
structure CoverState (n k : ℕ) where
  cut : Cut k
  roots : List (Cut k × List (Fin n))
  pendingSuffixes : List (List (Fin n))
  active : List (LassoState (Fin n))
  deriving DecidableEq, BEq, Hashable, Inhabited

variable {n k : ℕ} (P : PathIndex n k)

/-! ### Why a prefix is covered -/

/-- A lasso's period witnesses a conflict with the cut at its stem. -/
def ValidLasso (r : Lasso (Fin n)) : Prop :=
  r.period ≠ [] ∧ conflict (P.eval r.stem) (P.eval (r.stem ++ r.period)) = true

/-- A comparison with a finite continuation still to be read. -/
def Pending (w t : List (Fin n)) : Prop :=
  ∃ u v z, w = u ++ v ++ z ∧ v ≠ [] ∧
    conflict (P.eval u) (P.eval (u ++ v)) = true ∧ z ++ t <+: v ++ z ++ t

/-- The semantic meaning of an active lasso position. -/
def Tracks (w : List (Fin n)) (p : LassoState (Fin n)) : Prop :=
  ValidLasso P p.lasso ∧ ∃ u z j, w = u ++ z ∧ P.eval u = P.eval p.lasso.stem ∧
    z ++ p.rest = pow p.lasso.period (j + 1) ∧
    (p.wrapped = true → p.lasso.period.length ≤ z.length)

/-- Every stored item has a witness along the input word. -/
def Invariant (b : ℕ) (w : List (Fin n)) (s : CoverState n k) : Prop :=
  s.cut = P.eval w ∧
  (∀ p ∈ s.roots, ∃ u v, w = u ++ v ∧ v ≠ [] ∧ p.1 = P.eval u ∧ p.2 = v.take b) ∧
  (∀ t ∈ s.pendingSuffixes, Pending P w t) ∧
  (∀ p ∈ s.active, Tracks P w p)

/-- A local failure, a pending comparison or a wrapped lasso covers the word. -/
def Covered (s : CoverState n k) : Prop :=
  P.blocked s.cut = true ∨ P.hasChild s.cut = true ∨ s.pendingSuffixes ≠ [] ∨
    ∃ p ∈ s.active, p.wrapped = true

private theorem prefix_short {t v : List (Fin n)} {b : ℕ} (ht : t.length ≤ b)
    (h : t <+: v.take b ++ t) : t <+: v ++ t := by
  by_cases hv : v.length ≤ b
  · simpa [List.take_of_length_le hv] using h
  · have ht' : t.length ≤ (v.take b).length := by simp; omega
    exact ((List.isPrefix_append_of_length ht').mp h).trans
      ((List.take_prefix b v).trans (List.prefix_append v t))

private theorem prefix_cancel_future {z v t : List (Fin n)}
    (h : z ++ t <+: v ++ z ++ t) : z <+: v ++ z :=
  (List.isPrefix_append_of_length (by simp)).mp ((List.prefix_append z t).trans h)

private theorem take_extend (v : List (Fin n)) (b : ℕ) (a : Fin n) :
    (v.take b ++ [a]).take b = (v ++ [a]).take b := by
  by_cases h : v.length ≤ b
  · rw [List.take_of_length_le h]
  · rw [List.take_append_of_le_length (by simp; omega), List.take_take,
      min_self, List.take_append_of_le_length (by omega)]

/-- A pending comparison already conflicts at the current endpoint. -/
theorem pending_not_pass {w t : List (Fin n)} (h : Pending P w t) : ¬ P.Passes w := by
  obtain ⟨u, v, z, rfl, _, hr, hp⟩ := h
  intro hh
  have h := hh.2.2 u.length (by simp) (u ++ v).length (by simp)
  rw [List.drop_left, List.take_left, List.append_assoc, List.drop_left, List.take_left] at h
  exact Bool.noConfusion (hr.symm.trans (h (prefix_cancel_future hp)))

/-- A wrapped lasso supplies a suffix comparison. -/
theorem tracks_not_pass {w : List (Fin n)} {p : LassoState (Fin n)}
    (h : Tracks P w p) (hm : p.wrapped = true) : ¬ P.Passes w := by
  obtain ⟨⟨hv, hr⟩, u, z, j, rfl, hq, hz, hlen⟩ := h
  have hp : z <+: pow p.lasso.period (j + 1) := ⟨p.rest, hz⟩
  have hvz : p.lasso.period <+: z :=
    List.prefix_of_prefix_length_le (by simp only [Words.pow_succ]; exact List.prefix_append _ _)
      hp (hlen hm)
  obtain ⟨t, rfl⟩ := hvz
  have ht : t <+: pow p.lasso.period j := by
    simpa only [Words.pow_succ, List.prefix_append_right_inj] using hp
  apply pending_not_pass P (t := [])
  refine ⟨u, p.lasso.period, t, by simp [List.append_assoc], hv, ?_, ?_⟩
  · simp only [PathIndex.eval, List.foldl_append] at hq hr ⊢
    rwa [hq]
  · simpa using prefix_append_of_prefix_pow j ht

/-! ### Maintaining the cover -/

/-- Consume one letter at a lasso position, cycling after a full period. -/
def advance (a : Fin n) (p : LassoState (Fin n)) : List (LassoState (Fin n)) :=
  match p.rest with
  | [] => []
  | c :: t => if c = a then
      [⟨p.lasso, if t = [] then p.lasso.period else t, p.wrapped || decide (t = [])⟩]
    else []

private theorem advance_tracks {w : List (Fin n)} {p p' : LassoState (Fin n)} {a : Fin n}
    (h : Tracks P w p) (hp : p' ∈ advance a p) : Tracks P (w ++ [a]) p' := by
  obtain ⟨hv, u, z, j, hw, hq, hz, hm⟩ := h
  cases ht : p.rest with
  | nil => simp [advance, ht] at hp
  | cons c t =>
    simp only [advance, ht] at hp
    split at hp <;> rename_i ha
    · subst c
      simp only [List.mem_singleton] at hp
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

/-- Lassos beginning at the current cut. -/
def starts (lassos : List (Lasso (Fin n))) (q : Cut k) : List (LassoState (Fin n)) :=
  (lassos.filter fun r => P.eval r.stem = q).map fun r => ⟨r, r.period, false⟩

/-- Initial cover state. -/
def initial (lassos : List (Lasso (Fin n))) : CoverState n k :=
  ⟨P.start, [], [], starts P lassos P.start⟩

/-- Extend pending roots, retaining at most the window length. -/
def nextRoots (b : ℕ) (s : CoverState n k) (a : Fin n) : List (Cut k × List (Fin n)) :=
  canonical ((s.cut, [a].take b) ::
    s.roots.map (fun p => (p.1, (p.2 ++ [a]).take b)))

private theorem starts_tracks (lassos : List (Lasso (Fin n))) (hv : ∀ r ∈ lassos, ValidLasso P r)
    (w : List (Fin n)) (p : LassoState (Fin n)) (hp : p ∈ starts P lassos (P.eval w)) : Tracks P w p := by
  simp only [starts, List.mem_map, List.mem_filter,
    decide_eq_true_eq] at hp
  obtain ⟨r, ⟨hr, hq⟩, rfl⟩ := hp
  exact ⟨hv r hr, w, [], 0, by simp, hq.symm, by simp, by simp⟩

private theorem roots_witness (b : ℕ) {w : List (Fin n)} {s : CoverState n k}
    (h : Invariant P b w s) (a : Fin n) {p : Cut k × List (Fin n)} (hp : p ∈ nextRoots b s a) :
    ∃ u v, w ++ [a] = u ++ v ∧ v ≠ [] ∧ p.1 = P.eval u ∧ p.2 = v.take b := by
  rw [nextRoots, mem_canonical] at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact ⟨w, [a], rfl, by simp, h.1, rfl⟩
  · obtain ⟨p₀, hp₀, he⟩ := List.mem_map.mp hp
    subst p
    obtain ⟨u, v, hw, hv, hq, ht⟩ := h.2.1 p₀ hp₀
    exact ⟨u, v ++ [a], by simp [hw, List.append_assoc], by simp,
      hq, by simp only [ht, take_extend]⟩

instance instDecidableValidLasso (r : Lasso (Fin n)) : Decidable (ValidLasso P r) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Keep a blocked cut fixed. All its extensions are already ruled out. -/
def step (b : ℕ) (lassos : List (Lasso (Fin n))) (s : CoverState n k) (a : Fin n) :
    CoverState n k :=
  if P.blocked s.cut then s else
  let q := P.step s.cut a
  let roots := nextRoots b s a
  let tails := s.pendingSuffixes.flatMap fun t => match t with
    | [] => []
    | c :: t => if c = a then [t] else []
  let fresh := (roots.filter fun r => conflict r.1 q).map fun r => (pow r.2 b).take b
  ⟨q, roots, canonical (tails ++ fresh),
    canonical (s.active.flatMap (advance a) ++ starts P lassos q)⟩

/-- Cover state reached by a word. -/
def run (b : ℕ) (lassos : List (Lasso (Fin n))) (w : List (Fin n)) : CoverState n k :=
  w.foldl (step P b lassos) (initial P lassos)

@[simp] theorem run_nil (b : ℕ) (lassos : List (Lasso (Fin n))) :
    run P b lassos [] = initial P lassos := rfl

@[simp] theorem run_append (b : ℕ) (lassos : List (Lasso (Fin n))) (w : List (Fin n)) (a : Fin n) :
    run P b lassos (w ++ [a]) = step P b lassos (run P b lassos w) a := by
  simp [run, List.foldl_append]

/-- The semantic witnesses are preserved by each covering-automaton transition. -/
theorem invariant_step (b : ℕ) (lassos : List (Lasso (Fin n)))
    (hv : ∀ r ∈ lassos, ValidLasso P r) {w : List (Fin n)} {s : CoverState n k}
    (h : Invariant P b w s) (a : Fin n) (ok : P.blocked (P.eval w) = false) :
    Invariant P b (w ++ [a]) (step P b lassos s a) := by
  have live : P.blocked s.cut = false := h.1.symm ▸ ok
  rw [step, ite_eq_right (by simp [live])]
  refine ⟨by simp only [h.1, PathIndex.eval_snoc], (fun _ hp => roots_witness P b h a hp), ?_, ?_⟩
  · intro t ht
    rcases List.mem_append.mp (mem_canonical.mp ht) with ht | ht
    · obtain ⟨r, hr, ht⟩ := List.mem_flatMap.mp ht
      cases r with
      | nil => simp at ht
      | cons c r =>
        change t ∈ (if c = a then [r] else []) at ht
        split at ht <;> rename_i ha
        · subst c
          obtain rfl := List.mem_singleton.mp ht
          obtain ⟨u, v, z, hw, hn, hadm, hp⟩ := h.2.2.1 _ hr
          refine ⟨u, v, z ++ [a], by simp [hw, List.append_assoc], hn, hadm, ?_⟩
          simpa only [List.append_assoc, List.singleton_append] using hp
        · simp at ht
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
      obtain ⟨hp, hadm⟩ := List.mem_filter.mp hp
      obtain ⟨u, v, hw, hn, hq, ht⟩ := roots_witness P b h a hp
      refine ⟨u, v, [], by simpa using hw, hn, ?_, ?_⟩
      · rw [hq, h.1, ← PathIndex.eval_snoc, hw] at hadm
        exact hadm
      · simp only [List.nil_append, List.append_nil]
        apply prefix_short (b := b) (by simp)
        rw [ht]
        exact prefix_append_of_prefix_pow b (List.take_prefix b _)
  · intro p hp
    rcases List.mem_append.mp (mem_canonical.mp hp) with hp | hp
    · obtain ⟨p', hp', ha⟩ := List.mem_flatMap.mp hp
      exact advance_tracks P (h.2.2.2 p' hp') ha
    · rw [h.1, ← PathIndex.eval_snoc] at hp
      exact starts_tracks P lassos hv _ _ hp

/-- A run through live prefixes carries valid comparison witnesses. -/
theorem run_invariant (b : ℕ) (lassos : List (Lasso (Fin n)))
    (hv : ∀ r ∈ lassos, ValidLasso P r) (w : List (Fin n))
    (live : ∀ u, u <+: w → P.blocked (P.eval u) = false) :
    Invariant P b w (run P b lassos w) := by
  induction w using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, by simp [initial], by simp [initial], ?_⟩
    exact starts_tracks P lassos hv []
  | append_singleton w a ih =>
    rw [run_append]
    exact invariant_step P b lassos hv (ih fun u hu => live u (hu.trans (List.prefix_append ..)))
      a (live w (List.prefix_append ..))

instance instDecidableCovered (s : CoverState n k) : Decidable (Covered P s) := by
  unfold Covered
  infer_instance

/-- A live word with no conflicting suffixes cannot be covered. -/
theorem covered_not_pass (b : ℕ) (lassos : List (Lasso (Fin n)))
    (hv : ∀ r ∈ lassos, ValidLasso P r) (w : List (Fin n))
    (hc : Covered P (run P b lassos w)) : ¬ P.Passes w := by
  intro hw
  have h := run_invariant P b lassos hv w (fun _ hu => hw.live hu)
  rcases hc with blocked | child | pending | ⟨p, hp, hm⟩
  · rw [h.1, hw.live (List.prefix_refl _)] at blocked
    contradiction
  · rw [h.1, hw.2.1] at child
    contradiction
  · obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ pending
    exact pending_not_pass P (h.2.2.1 t ht) hw
  · exact tracks_not_pass P (h.2.2.2 p hp) hm hw

/-- Check lasso conflicts, initial membership, coverage, and closure under letters. -/
def checkCover (cert : Cover (Fin n)) : Bool :=
  let states := (cert.stateWitnesses.map (run P cert.window cert.lassos)).toFinset
  decide ((∀ r ∈ cert.lassos, ValidLasso P r) ∧ initial P cert.lassos ∈ states ∧
    ∀ s ∈ states, Covered P s ∧ ∀ a, step P cert.window cert.lassos s a ∈ states)

/-- A closed cover contains the cover state of every word, hence excludes every passing word. -/
theorem checkCover_sound (cert : Cover (Fin n)) (hc : checkCover P cert = true) :
    ∀ w, ¬ P.Passes w := by
  simp only [checkCover, decide_eq_true_eq] at hc
  obtain ⟨hr, hi, hs⟩ := hc
  have reach (w : List (Fin n)) : run P cert.window cert.lassos w ∈
      (cert.stateWitnesses.map (run P cert.window cert.lassos)).toFinset := by
    induction w using List.reverseRecOn with
    | nil => exact hi
    | append_singleton w a ih =>
      rw [run_append]
      exact (hs _ ih).2 a
  intro w
  exact covered_not_pass P cert.window cert.lassos hr w (hs _ (reach w)).1

end DeciNSSE.Certificates
