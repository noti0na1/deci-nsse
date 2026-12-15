import Mathlib.Data.List.Infix
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith

/-! # Prefixes, comparisons, and periodicity of infinite words -/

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

theorem spliceStream_periodic {u : List α} {W : ℕ → α} {A d : ℕ}
    (hp : PeriodicFrom W A d) : PeriodicFrom (spliceStream u W A) u.length d := by
  intro k hk
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_assoc, spliceStream_after, spliceStream_after]
  simpa only [Nat.add_assoc] using hp (A + i) (by omega)

private theorem trajectory_eq_future {S : Type*} (f : S → S) (q : ℕ → S)
    (hq : ∀ i, q (i + 1) = f (q i)) {i j : ℕ} (he : q i = q j) (k : ℕ) :
    q (i + k) = q (j + k) := by
  induction k with
  | zero => simpa using he
  | succ k ih => simpa only [← Nat.add_assoc, hq] using congrArg f ih

/-- A deterministic orbit repeats within the first `|Q| + 1` cuts. -/
theorem trajectory_repeat [Fintype Q] (f : Q → Q) (q : ℕ → Q)
    (hq : ∀ i, q (i + 1) = f (q i)) :
    ∃ m d, 0 < d ∧ m + d ≤ Fintype.card Q ∧ PeriodicFrom q m d := by
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card Q + 1) => q i) (by simp)
  have hij : i.val ≠ j.val := fun hh => hne (Fin.ext hh)
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hne.symm he.symm (Ne.symm hij) (by omega)
  refine ⟨i.val, j.val - i.val, by omega, by omega, ?_⟩
  intro l hl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  have hh := trajectory_eq_future f q hq he k
  convert hh.symm using 1; congr 1; omega

end DeciNSSE
