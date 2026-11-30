import DeciNSSE.Complexity.Tiling.Tables
import Mathlib.Data.Fintype.BigOperators

/-! # Counting numbered controller states

## Main declarations

- `StoppingTable.ofStates_size` and `StoppingTable.decode_size` count states including the absorbing sink.
- `discover_spec` and `discover_closed` give distinctness, invariant preservation, and transition closure under enumeration.
-/

namespace DeciNSSE.Complexity.Tiling
variable {α β σ : Type*}

/-- Numbering a list that already contains the start adds exactly one index for the sink. -/
theorem StoppingTable.ofStates_size [DecidableEq σ] (states : List σ) (initial : σ)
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
theorem StoppingTable.decode_size (M : StoppingTable α) (phases : ℕ) (hp : 0 < phases)
    (parse : ℕ → β → Option (ℕ ⊕ α)) :
    (M.decode phases parse).size = M.size * phases + 1 := by
  unfold decode
  rw [ofStates_size]
  · simp [List.length_flatMap, List.map_const', Nat.mul_comm]
  · exact List.mem_flatMap.mpr
      ⟨M.start, List.mem_finRange _, List.mem_map.mpr ⟨0, by simpa, rfl⟩⟩

private theorem nodup_eraseDups [DecidableEq σ] (l : List σ) : l.eraseDups.Nodup := by
  have go (l acc : List σ) (h : acc.Nodup) : (List.eraseDupsBy.loop (· == ·) l acc).Nodup := by
    induction l generalizing acc with
    | nil => simpa [List.eraseDupsBy.loop] using h
    | cons x l ih =>
      unfold List.eraseDupsBy.loop
      split
      · exact ih _ h
      · next hx =>
        apply ih
        simp_all [beq_iff_eq]; exact fun hm => hx _ hm rfl
  exact go l [] (by simp)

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
      let fresh := ((alphabet.filterMap (go q)).eraseDups).filter (· ∉ seen)
      have hmem (r) : r ∈ fresh ↔ (∃ a ∈ alphabet, go q a = some r) ∧ r ∉ seen := by
        simp [fresh, List.mem_filterMap]
      have hsub' : qs ++ fresh ⊆ fresh ++ seen := fun r h =>
        (List.mem_append.mp h).elim
          (fun h => List.mem_append_right _ (hsub (List.mem_cons_of_mem q h)))
          (List.mem_append_left _)
      have hn' : (fresh ++ seen).Nodup := List.nodup_append.mpr
        ⟨(nodup_eraseDups _).filter _, hn, fun _ hx _ hy e => ((hmem _).mp hx).2 (e ▸ hy)⟩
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

end DeciNSSE.Complexity.Tiling
