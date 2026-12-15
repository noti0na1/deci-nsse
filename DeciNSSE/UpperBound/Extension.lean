import DeciNSSE.UpperBound.PathCriterion
import DeciNSSE.Data.Periodic

/-! # Extending paths and choosing a periodic tail -/

namespace DeciNSSE.UpperBound

open scoped List

variable {n k : ℕ} {ψ : ConstraintSystem n (2 * k)} {X Y : Var (2 * k)}
  {w : Word n} {W : ℕ → Fin n}

theorem Checks.append (h : Checks ψ X Y w) {a : Fin n}
    (ha : Clear ψ X Y (UpperAt ψ (w ++ [a]))) : Checks ψ X Y (w ++ [a]) := by
  apply h.extend (List.prefix_append ..)
  intro u hu
  by_cases l : u.length ≤ w.length
  · exact h.clear (List.prefix_of_prefix_length_le hu (List.prefix_append ..) l)
  · have hl := hu.length_le
    rw [hu.eq_of_length (by simp at hl ⊢; omega)]
    exact ha

/-- The assertions which survive passage to an infinite continuation. -/
structure InfiniteChecks (ψ : ConstraintSystem n (2 * k)) (X Y : Var (2 * k))
    (W : ℕ → Fin n) : Prop where
  clear : ∀ i, Clear ψ X Y (UpperAt ψ (streamPrefix W i))
  agree : ∀ i j, i ≤ j → EqualSuffix W i j →
    Compatible X Y (UpperAt ψ (streamPrefix W i)) (UpperAt ψ (streamPrefix W j))
  vanishes : ∃ t, ∀ i ≥ t, ∀ z, ¬ UpperAt ψ (streamPrefix W i) X z

theorem inf_of_checks {m : ℕ} (h : ∀ l ≥ m, Checks ψ X Y (streamPrefix W l)) :
    InfiniteChecks ψ X Y W := by
  constructor
  · exact fun i => (h _ (le_max_left m i)).clear (streamPrefix_prefix W (le_max_right ..))
  · intro i j hij eq
    let t := max m j
    have hj : j ≤ t := le_max_right ..
    have hi := hij.trans hj
    have hp : (streamPrefix W t).drop j <+: (streamPrefix W t).drop i := by
      refine List.prefix_iff_eq_take.mpr (List.ext_getElem (by simp; omega) ?_)
      intro l hl _
      simp [streamPrefix, eq l]
    have hh := (h t (le_max_left ..)).compare (List.take_append_drop i _)
      (List.take_append_drop j _) hp
    rwa [streamPrefix_take W hi, streamPrefix_take W hj] at hh
  · refine ⟨m + 1, ?_⟩
    intro i hi
    obtain ⟨v, hv⟩ := streamPrefix_prefix W (show m ≤ i by omega)
    rw [← hv]
    exact (h m le_rfl).final.empty (by
      rintro rfl
      have := congrArg List.length hv
      simp at this
      omega)

/-- If no witness is maximal, repeat a continuation using just its prefix product. -/
theorem extend_forever (h : Checks ψ X Y w)
    (extend : ∀ v, Checks ψ X Y v → ∃ a, Clear ψ X Y (UpperAt ψ (v ++ [a]))) :
    ∃ W a p, InfiniteChecks ψ X Y W ∧ PeriodicFrom W a p ∧
      0 < p ∧ p ≤ Fintype.card (Relations k) := by
  classical
  have choose (R : Relations k) : ∃ a, ∀ v, Checks ψ X Y v → UpperAt ψ v = R →
      Checks ψ X Y (v ++ [a]) := by
    by_cases he : ∃ v, Checks ψ X Y v ∧ UpperAt ψ v = R
    · obtain ⟨v, hv, rfl⟩ := he
      obtain ⟨a, ha⟩ := extend v hv
      refine ⟨a, fun u hu he => hu.append ?_⟩
      rwa [(congruent ψ) he rfl]
    · exact ⟨(extend w h).choose, fun v hv heq => (he ⟨v, hv, heq⟩).elim⟩
  choose f hf using choose
  let next := fun R => compose R (UpperAt ψ [f R])
  let q := fun (i : ℕ) => next^[i] (UpperAt ψ w)
  have step (i) : q (i + 1) = next (q i) := Function.iterate_succ_apply' ..
  let W := spliceStream w (fun i => f (q i)) 0
  have run (i) : Checks ψ X Y (streamPrefix W (w.length + i)) ∧
      UpperAt ψ (streamPrefix W (w.length + i)) = q i := by
    induction i with
    | zero => simpa [q, W, spliceStream_prefix] using h
    | succ i ih =>
      have hh : W (w.length + i) = f (q i) := by simp [W]
      rw [← Nat.add_assoc, streamPrefix_succ, hh]
      refine ⟨hf _ _ ih.1 ih.2, ?_⟩
      rw [upper_append, ih.2, step]
  have inf : InfiniteChecks ψ X Y W := by
    apply inf_of_checks (m := w.length)
    intro i hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact (run j).1
  obtain ⟨a, p, hp, hn, he⟩ := trajectory_repeat next q step
  refine ⟨W, w.length + a, p, inf, ?_, hp, by omega⟩
  intro t ht
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ht
  simpa only [W, Nat.add_assoc, spliceStream_after, Nat.zero_add] using
    congrArg f (he (a + i) (by omega))

end DeciNSSE.UpperBound
