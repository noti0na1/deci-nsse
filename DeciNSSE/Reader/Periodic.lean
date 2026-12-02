import DeciNSSE.Reader.RejectedPath
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith

/-! # Eventually periodic streams and prefix compression

An eventually periodic infinite word with no admitted pair of equal infinite suffixes
truncates to a finite hole, and its transient prefix before the least periodic onset
compresses to length at most `|Q|`.

## Main declarations

- `streamPrefix`, `PeriodicFrom`, `EqualSuffix`, `Reader.NoAdmittedEqualSuffix`:
  prefixes, eventual periodicity, and absence of admitted equal-suffix pairs.
- `exists_leastPreperiod`, `finite_comparison_extends`, `periodic_truncation`:
  minimal periodic onset and finite truncation of periodic streams.
- `extension_noAdmittedEqualSuffix`, `spliceStream`, `compress_periodic_prefix`,
  `trajectory_period`: transient prefix compression and deterministic orbit periodicity.
-/

namespace DeciNSSE

open scoped List

variable {α Q : Type*}

/-- The prefix of length `n` of an infinite word `W : ℕ → α`. -/
def streamPrefix (W : ℕ → α) (n : ℕ) : List α := List.ofFn (fun i : Fin n => W i)

@[simp] theorem streamPrefix_length (W : ℕ → α) (n : ℕ) :
    (streamPrefix W n).length = n := by simp [streamPrefix]

@[simp] theorem streamPrefix_get (W : ℕ → α) {n i : ℕ} (hi : i < n) :
    (streamPrefix W n)[i]? = some (W i) := by simp [streamPrefix, hi]

theorem streamPrefix_take (W : ℕ → α) {n k : ℕ} (hk : k ≤ n) :
    (streamPrefix W n).take k = streamPrefix W k := by
  apply List.ext_getElem
  · simp [hk]
  · intro i _ _; simp [streamPrefix]

@[simp] theorem streamPrefix_succ (W : ℕ → α) (n : ℕ) :
    streamPrefix W (n + 1) = streamPrefix W n ++ [W n] := by
  unfold streamPrefix
  rw [List.ofFn_succ_last]
  rfl

theorem streamPrefix_add (W : ℕ → α) (A k : ℕ) :
    streamPrefix W (A + k) = streamPrefix W A ++ streamPrefix (fun i => W (A + i)) k := by
  induction k with
  | zero => simp [streamPrefix]
  | succ k ih =>
    rw [show A + (k + 1) = A + k + 1 by omega, streamPrefix_succ, ih, streamPrefix_succ]
    simp [List.append_assoc]

theorem streamPrefix_prefix (W : ℕ → α) {k n : ℕ} (hk : k ≤ n) :
    streamPrefix W k <+: streamPrefix W n := by
  rw [← streamPrefix_take W hk]
  exact List.take_prefix _ _

/-- Periodicity of `W` with period `d` from cut `A` onwards. -/
def PeriodicFrom (W : ℕ → α) (A d : ℕ) : Prop :=
  ∀ k, A ≤ k → W (k + d) = W k

/-- Equality of the two infinite suffixes of `W` starting at `s` and `e`. -/
def EqualSuffix (W : ℕ → α) (s e : ℕ) : Prop :=
  ∀ k, W (s + k) = W (e + k)

theorem equalSuffix_iff (W : ℕ → α) {s e : ℕ} (h : s ≤ e) :
    EqualSuffix W s e ↔ ∀ k, e ≤ k → W (k - (e - s)) = W k := by
  constructor
  · intro he k hk
    have hh := he (k - e)
    convert hh using 1 <;> congr 1 <;> omega
  · intro he k
    have hh := he (e + k) (by omega)
    convert hh using 1; congr 1; omega

theorem periodicFrom_mul {W : ℕ → α} {A d : ℕ}
    (h : PeriodicFrom W A d) {k : ℕ} (hk : A ≤ k) (m : ℕ) :
    W (k + m * d) = W k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih]

/-- An equal-suffix pair propagates any eventual period backwards. -/
theorem equalSuffix_periodicFrom {W : ℕ → α} {n d s e : ℕ}
    (hper : PeriodicFrom W n d) (hse : s < e) (heq : EqualSuffix W s e) :
    PeriodicFrom W s d := by
  have hp : PeriodicFrom W s (e - s) := by
    intro k hk
    have hh := heq (k - s)
    convert hh.symm using 1 <;> congr 1 <;> omega
  intro k hk
  have hb : n ≤ k + (n + 1) * (e - s) := by
    have : 1 ≤ e - s := by omega
    nlinarith
  calc
    W (k + d) = W (k + d + (n + 1) * (e - s)) := (periodicFrom_mul hp (by omega) _).symm
    _ = W (k + (n + 1) * (e - s) + d) := by congr 1; omega
    _ = W (k + (n + 1) * (e - s)) := hper _ hb
    _ = W k := periodicFrom_mul hp hk _

/-- Every eventually `d`-periodic stream has a least preperiod `A ≤ n`, which precedes
every equal-suffix pair and mismatches at `A - 1` when `A ≠ 0`. -/
theorem exists_leastPreperiod {W : ℕ → α} {n d : ℕ}
    (h : PeriodicFrom W n d) :
    ∃ A, A ≤ n ∧ PeriodicFrom W A d ∧
      (∀ s e, s < e → EqualSuffix W s e → A ≤ s) ∧
      (A ≠ 0 → W (A - 1 + d) ≠ W (A - 1)) := by
  classical
  let hex : ∃ A, PeriodicFrom W A d := ⟨n, h⟩
  let A := Nat.find hex
  have hp : PeriodicFrom W A d := Nat.find_spec hex
  refine ⟨A, Nat.find_min' hex h, hp, ?_, ?_⟩
  · intro s e hse heq
    exact Nat.find_min' hex (equalSuffix_periodicFrom hp hse heq)
  · intro hA heq
    apply Nat.find_min hex (show A - 1 < A by omega)
    intro k hk
    by_cases hAk : A ≤ k
    · exact hp k hAk
    · have : k = A - 1 := by omega
      simpa only [this] using heq

/-- A preceding mismatch excludes earlier equal infinite suffixes. -/
theorem mismatch_excludes_equalSuffix {W : ℕ → α} {A d s e : ℕ}
    (hper : PeriodicFrom W A d) (hm : A ≠ 0 → W (A - 1 + d) ≠ W (A - 1))
    (hse : s < e) (heq : EqualSuffix W s e) : A ≤ s := by
  by_contra hn
  exact hm (by omega) (equalSuffix_periodicFrom hper hse heq (A - 1) (by omega))

/-- No admitted pair of cuts of `W` has identical infinite suffixes. -/
def Reader.NoAdmittedEqualSuffix (R : Reader α Q) (W : ℕ → α) : Prop :=
  ∀ s e, s < e → R.admitted (R.dfa.eval (streamPrefix W s)) (R.dfa.eval (streamPrefix W e)) →
    ¬ ∀ k, e ≤ k → W (k - (e - s)) = W k

/-- Extend a finite comparison on an eventually `d`-periodic stream (up to length `n + J + d`)
to equality of infinite suffixes by strong induction. -/
theorem finite_comparison_extends (W : ℕ → α) {n J d s e : ℕ}
    (hd : 0 < d) (hse : s < e) (he : e ≤ J)
    (hper : PeriodicFrom W n d)
    (hfin : ∀ k, e ≤ k → k < n + J + d → W (k - (e - s)) = W k) :
    ∀ k, e ≤ k → W (k - (e - s)) = W k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hek
    by_cases hk : k < n + J + d
    · exact hfin k hek hk
    · rw [show k - (e - s) = k - d - (e - s) + d by omega, hper _ (by omega)]
      conv_rhs => rw [show k = k - d + d by omega, hper _ (by omega)]
      exact ih (k - d) (by omega) (by omega)

/-- Truncation of an eventually periodic stream with no admitted equal-suffix pairs yields
a finite hole of length `n + J + d`. -/
theorem periodic_truncation (R : Reader α Q) (hc : R.EarlyAdmission) (W : ℕ → α) {n J d : ℕ}
    (hd : 0 < d) (hper : PeriodicFrom W n d) (hclear : R.NoAdmittedEqualSuffix W)
    (ht : R.dfa.eval (streamPrefix W (n + J + d)) ∈ R.rejected)
    (hJ : R.FirstRejectedCut (streamPrefix W (n + J + d)) J) :
    R.IsHole (streamPrefix W (n + J + d)) ∧
      (streamPrefix W (n + J + d)).length - J = n + d := by
  refine ⟨(R.isHole_iff _).mpr ⟨ht, ?_⟩, by simp; omega⟩
  intro s e hse he hp hr
  have heJ := hc _ J ht hJ s e hse he hp hr
  have heL : e ≤ n + J + d := by simpa using he
  have hsL : s ≤ n + J + d := by omega
  have hrel : R.admitted (R.dfa.eval (streamPrefix W s)) (R.dfa.eval (streamPrefix W e)) := by
    simpa only [streamPrefix_take W hsL, streamPrefix_take W heL] using hr
  apply hclear s e hse hrel
  apply finite_comparison_extends W hd hse heJ hper
  intro k hek hk
  have hh := comparison_letters hse hek (by simpa using hk) hp
  have hk' : k - (e - s) < n + J + d := by omega
  simpa only [streamPrefix_get W hk', streamPrefix_get W hk, Option.some.injEq] using hh

/-- A rejected infinite extension of a hole has no admitted equal-suffix pairs. -/
theorem extension_noAdmittedEqualSuffix (R : Reader α Q) [rp : R.RejectedPath] (W : ℕ → α)
    {v : List α} (hv : R.IsHole v) (hp : v = streamPrefix W v.length)
    (ht : ∀ n, v.length ≤ n → R.dfa.eval (streamPrefix W n) ∈ R.rejected) :
    R.NoAdmittedEqualSuffix W := by
  intro s e hse hr heq
  let n := max v.length e
  have hn : v.length ≤ n := le_max_left _ _
  have he : e ≤ n := le_max_right _ _
  have hvp : v <+: streamPrefix W n := by
    rw [hp, ← streamPrefix_take W hn]
    exact List.take_prefix _ _
  have hh := R.rejected_extension rp.earlyAdmission hv hvp (ht n hn)
  apply ((R.isHole_iff _).mp hh).2 s e hse (by simpa using he) ?_ ?_
  · refine List.prefix_iff_eq_take.mpr (List.ext_getElem (by simp; omega) fun i hi _ => ?_)
    have hletter := heq (e + i) (by omega)
    rw [show e + i - (e - s) = s + i by omega] at hletter
    simp [streamPrefix, hletter]
  · simpa only [streamPrefix_take W (show s ≤ n by omega), streamPrefix_take W he] using hr

/-- Replace the prefix of `W` before `A` with `u`, retaining the entire suffix from `A`. -/
def spliceStream (u : List α) (W : ℕ → α) (A : ℕ) (k : ℕ) : α :=
  if h : k < u.length then u[k] else W (A + (k - u.length))

@[simp] theorem spliceStream_after (u : List α) (W : ℕ → α) (A k : ℕ) :
    spliceStream u W A (u.length + k) = W (A + k) := by simp [spliceStream]

theorem spliceStream_prefix (u : List α) (W : ℕ → α) (A : ℕ) :
    streamPrefix (spliceStream u W A) u.length = u := by
  apply List.ext_getElem
  · simp
  · intro i _ _; simp [streamPrefix, spliceStream]

theorem spliceStream_eval (M : DFA α Q) {u : List α} {W : ℕ → α} {A : ℕ}
    (hu : M.eval u = M.eval (streamPrefix W A)) (k : ℕ) :
    M.eval (streamPrefix (spliceStream u W A) (u.length + k)) =
      M.eval (streamPrefix W (A + k)) := by
  rw [streamPrefix_add, streamPrefix_add, spliceStream_prefix]
  simp only [spliceStream_after, DFA.eval, DFA.evalFrom_of_append]
  change M.evalFrom (M.eval u) _ = M.evalFrom (M.eval (streamPrefix W A)) _
  rw [hu]

theorem spliceStream_periodic {u : List α} {W : ℕ → α} {A d : ℕ}
    (hp : PeriodicFrom W A d) : PeriodicFrom (spliceStream u W A) u.length d := by
  intro k hk
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_assoc, spliceStream_after, spliceStream_after]
  simpa only [Nat.add_assoc] using hp (A + i) (by omega)

/-- State preservation at the seam and its preceding mismatch preserve absence of admitted
equal-suffix pairs. -/
theorem spliceStream_noAdmittedEqualSuffix (R : Reader α Q) {u : List α} {W : ℕ → α} {A d : ℕ}
    (hp : PeriodicFrom W A d) (hc : R.NoAdmittedEqualSuffix W)
    (hu : R.dfa.eval u = R.dfa.eval (streamPrefix W A))
    (hm : u.length ≠ 0 →
      spliceStream u W A (u.length - 1 + d) ≠ spliceStream u W A (u.length - 1)) :
    R.NoAdmittedEqualSuffix (spliceStream u W A) := by
  intro s e hse hr heq
  have hsuf := (equalSuffix_iff _ hse.le).mpr heq
  have hs := mismatch_excludes_equalSuffix (spliceStream_periodic hp) hm hse hsuf
  have he : u.length ≤ e := by omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  have hA : A + i < A + j := by omega
  apply hc (A + i) (A + j) hA
  · simpa only [spliceStream_eval R.dfa hu] using hr
  · apply (equalSuffix_iff W hA.le).mp
    intro k
    have hh := hsuf k
    simpa only [Nat.add_assoc, spliceStream_after] using hh

/-- Shortest-prefix replacement compresses the preperiod to at most `|Q|` while preserving
periodicity and absence of admitted equal-suffix pairs. -/
theorem compress_periodic_prefix [Fintype Q] (R : Reader α Q) {W : ℕ → α} {A d : ℕ} (hd : 0 < d)
    (hp : PeriodicFrom W A d) (hc : R.NoAdmittedEqualSuffix W)
    (hm : A ≠ 0 → W (A - 1 + d) ≠ W (A - 1)) :
    ∃ u : List α, u.length ≤ Fintype.card Q ∧
      R.dfa.eval u = R.dfa.eval (streamPrefix W A) ∧
      PeriodicFrom (spliceStream u W A) u.length d ∧
      R.NoAdmittedEqualSuffix (spliceStream u W A) := by
  rcases A with _ | B
  · exact ⟨[], by simp, rfl, spliceStream_periodic hp,
      spliceStream_noAdmittedEqualSuffix R hp hc rfl (by simp)⟩
  · obtain ⟨v, _, hv, hve⟩ := exists_short_evalFrom R.dfa R.dfa.start (streamPrefix W B)
    let u := v ++ [W B]
    have he : R.dfa.eval u = R.dfa.eval (streamPrefix W (B + 1)) := by
      simp [u, streamPrefix_succ, DFA.eval, hve]
    have hmm : u.length ≠ 0 →
        spliceStream u W (B + 1) (u.length - 1 + d) ≠ spliceStream u W (B + 1) (u.length - 1) := by
      intro _
      have hlen : u.length = v.length + 1 := by simp [u]
      rw [show u.length - 1 + d = u.length + (d - 1) by omega, spliceStream_after]
      have hlast : spliceStream u W (B + 1) (u.length - 1) = W B := by
        simp [spliceStream, hlen, u]
      rw [hlast, show B + 1 + (d - 1) = B + d by omega]
      simpa using hm (Nat.succ_ne_zero B)
    exact ⟨u, by simp [u]; omega, he, spliceStream_periodic hp,
      spliceStream_noAdmittedEqualSuffix R hp hc he hmm⟩

private theorem trajectory_eq_future {S : Type*} (f : S → S) (q : ℕ → S)
    (hq : ∀ i, q (i + 1) = f (q i)) {i j : ℕ} (he : q i = q j) (k : ℕ) :
    q (i + k) = q (j + k) := by
  induction k with
  | zero => simpa using he
  | succ k ih => simpa only [← Nat.add_assoc, hq] using congrArg f ih

/-- Every deterministic orbit in a finite state space is eventually periodic with positive
period at most `|Q|`. -/
theorem trajectory_period [Fintype Q] (f : Q → Q) (q : ℕ → Q)
    (hq : ∀ i, q (i + 1) = f (q i)) :
    ∃ m d, 0 < d ∧ d ≤ Fintype.card Q ∧ ∀ k, q (m + k + d) = q (m + k) := by
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card Q + 1) => q i) (by simp)
  have hij : i.val ≠ j.val := fun hh => hne (Fin.ext hh)
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hne.symm he.symm (Ne.symm hij) (by omega)
  refine ⟨i.val, j.val - i.val, by omega, by omega, ?_⟩
  intro k
  have hh := trajectory_eq_future f q hq he k
  convert hh.symm using 1; congr 1; omega

end DeciNSSE
