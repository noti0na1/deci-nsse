import DeciNSSE.UpperBound.Extension

/-! # Compressing a periodic continuation and truncating it -/

namespace DeciNSSE.UpperBound

open Shortening
open scoped List

variable {n k : ℕ} {ψ : ConstraintSystem n (2 * k)} {X Y : Var (2 * k)}
  {W : ℕ → Fin n} {a p : ℕ}

private theorem cut_kept {d : Plan (Fin n)} (h : Keeps (UpperAt ψ) [] d)
    (ho : original d = streamPrefix W a) (i : ℕ) :
    ∃ j, UpperAt ψ ((letters d).take i) = UpperAt ψ (streamPrefix W j) := by
  have hh : Keeps (UpperAt ψ) [] (d.take i) := by
    have : Keeps (UpperAt ψ) [] (d.take i ++ d.drop i) := by simpa using h
    exact (keeps_append.mp this).1
  have hp : original (d.take i) <+: streamPrefix W a :=
    ho ▸ (List.take_prefix i d).flatMap _
  have le := hp.length_le
  rw [streamPrefix_length] at le
  have he := List.prefix_iff_eq_take.mp hp
  rw [streamPrefix_take W le] at he
  refine ⟨(original (d.take i)).length, ?_⟩
  rw [← he, hh.whole (congruent ψ)]
  simp [letters]

theorem InfiniteChecks.compress (h : InfiniteChecks ψ X Y W)
    (period : PeriodicFrom W a p) (pos : 0 < p) :
    ∃ V b, InfiniteChecks ψ X Y V ∧ PeriodicFrom V b p ∧ b ≤ Fintype.card (Relations k) := by
  obtain ⟨A, _, per, _, mis⟩ := exists_leastPreperiod period
  obtain ⟨d, ho, hl, hk⟩ := short_segment (congruent ψ) (streamPrefix W A)
  let u := letters d
  let V := spliceStream u W A
  have hp : PeriodicFrom V u.length p := spliceStream_periodic per
  have start : UpperAt ψ u = UpperAt ψ (streamPrefix W A) := by
    rw [← ho]; exact (hk.whole (congruent ψ)).symm
  have same (i : ℕ) :
      UpperAt ψ (streamPrefix V (u.length + i)) = UpperAt ψ (streamPrefix W (A + i)) := by
    rw [streamPrefix_add, streamPrefix_add]
    simp only [V, spliceStream_prefix, spliceStream_after]
    exact congruent ψ start rfl
  have gap : u.length ≠ 0 → V (u.length - 1 + p) ≠ V (u.length - 1) := by
    intro hu he
    have ha : A ≠ 0 := by
      intro ha
      have le := (sublist d).length_le
      rw [ho, streamPrefix_length, ha] at le
      exact hu (Nat.eq_zero_of_le_zero le)
    have eq : u.getLast? = (streamPrefix W A).getLast? := by rw [← ho]; exact last_eq d
    rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?, streamPrefix_length,
        streamPrefix_get W (by omega)] at eq
    have hu' : V (u.length - 1) = W (A - 1) := by
      simpa [V, spliceStream, show u.length - 1 < u.length by omega] using eq
    apply mis ha
    rw [hu', show u.length - 1 + p = u.length + (p - 1) by omega] at he
    simpa only [V, spliceStream_after, show A + (p - 1) = A - 1 + p by omega] using he
  have each (i) : ∃ j, UpperAt ψ (streamPrefix V i) = UpperAt ψ (streamPrefix W j) := by
    rcases le_total i u.length with hi | hi
    · rw [← streamPrefix_take V hi, show streamPrefix V u.length = u from spliceStream_prefix ..]
      exact cut_kept hk ho i
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
      exact ⟨_, same t⟩
  refine ⟨V, u.length, ⟨?_, ?_, ?_⟩, hp, by simpa [u] using hl⟩
  · intro i; obtain ⟨j, hj⟩ := each i
    rw [hj]; exact h.clear j
  · intro i j hij eq
    rcases hij.eq_or_lt with rfl | lt
    · obtain ⟨j, hj⟩ := each i
      rw [hj]; exact h.agree j j le_rfl (fun _ => rfl)
    have hi := mismatch_excludes_equalSuffix hp gap lt eq
    have hj := hi.trans hij
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [same, same]
    apply h.agree _ _ (by omega)
    intro l
    simpa only [Nat.add_assoc, V, spliceStream_after] using eq l
  · obtain ⟨t, ht⟩ := h.vanishes
    refine ⟨u.length + t, fun i hi => ?_⟩
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show u.length ≤ i by omega)
    rw [same]; exact ht _ (by omega)

/-- Sample once per period. The first repeated product recurs arbitrarily late,
so its X-row is already empty. -/
theorem InfiniteChecks.early (h : InfiniteChecks ψ X Y W)
    (period : PeriodicFrom W a p) (pos : 0 < p) :
    ∃ b ≤ a + Fintype.card (Relations k) * p, ∀ i ≥ b, ∀ z, ¬ UpperAt ψ (streamPrefix W i) X z := by
  let q := fun i => UpperAt ψ (streamPrefix W (a + i * p))
  let b := streamPrefix (fun i => W (a + i)) p
  have step (i : ℕ) : q (i + 1) = compose (q i) (UpperAt ψ b) := by
    dsimp only [q, b]
    rw [Nat.succ_mul i p, ← Nat.add_assoc, streamPrefix_add, upper_append]
    have eq : (fun l => W (a + i * p + l)) = fun l => W (a + l) := by
      funext l
      rw [show a + i * p + l = a + l + i * p by omega, periodicFrom_mul period (by omega) i]
    rw [eq]
  obtain ⟨t, ht⟩ := h.vanishes
  obtain ⟨i, d, hd, hi, per⟩ := trajectory_repeat (fun R => compose R (UpperAt ψ b)) q step
  have empty : ∀ z, ¬ q i X z := by
    rw [← periodicFrom_mul per le_rfl t]
    exact ht _ (by
      have := Nat.mul_le_mul_left t hd
      have := Nat.mul_le_mul_left (i + t * d) pos
      omega)
  refine ⟨a + i * p, Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _, ?_⟩
  intro l hl z hz
  obtain ⟨v, hv⟩ := streamPrefix_prefix W hl
  rw [← hv] at hz
  obtain ⟨y, hy, _⟩ := hz.factor
  exact empty y hy

theorem InfiniteChecks.truncate (h : InfiniteChecks ψ X Y W)
    (period : PeriodicFrom W a p) (pos : 0 < p)
    {b : ℕ} (empty : ∀ i ≥ b, ∀ z, ¬ UpperAt ψ (streamPrefix W i) X z) :
    Checks ψ X Y (streamPrefix W (a + b + p)) := by
  rw [checks_iff_cuts]
  simp only [streamPrefix_length]
  refine ⟨?_, fun z hz => (empty _ (by omega) z hz).elim, ?_⟩
  · intro i hi
    rw [streamPrefix_take W hi]
    exact h.clear _
  · intro i hi j hj hp
    rw [streamPrefix_take W hi, streamPrefix_take W hj]
    by_cases hb : b ≤ j
    · exact fun z hz => (empty _ hb z hz).elim
    have hij : i ≤ j := by
      have := hp.length_le
      simp only [List.length_drop, streamPrefix_length] at this
      omega
    apply h.agree _ _ hij
    rcases hij.eq_or_lt with rfl | lt
    · exact fun _ => rfl
    apply (equalSuffix_iff W lt.le).mpr
    apply finite_comparison_extends W pos lt (by omega : j ≤ b) period
    intro l hl ht
    have he := comparison_letters lt hl (by simpa using ht) hp
    simpa only [streamPrefix_get W ht, streamPrefix_get W
      (show l - (j - i) < a + b + p by omega), Option.some.injEq] using he

end DeciNSSE.UpperBound
