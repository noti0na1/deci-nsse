import DeciNSSE.RejectedTail.Periodic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Convert
import Mathlib.Tactic.Linarith

/-! # Eventually periodic continuations

Shortening the transient prefix before the least periodic onset preserves
the absence of admitted equal-suffix pairs.

## Main declarations

- `PeriodicFrom`, `EqualSuffix`: eventually periodic streams and equal
  infinite suffixes.
- `rejected_extension`, `extension_noInfiniteAdmission`: rejected extensions
  preserve holehood.
- `spliceStream`, `compress_periodic_prefix`: replacing and shortening the
  transient part.
- `trajectory_period`: finite deterministic trajectories are eventually periodic.

The declarations are in the namespace `DeciNSSE.RejectedTail`.
-/

namespace DeciNSSE.RejectedTail
open Holes
variable {α Q : Type*}

/-- Periodicity from a specified cut. -/
def PeriodicFrom (W : ℕ → α) (A d : ℕ) : Prop :=
  ∀ k, A ≤ k → W (k + d) = W k

/-- Equality of two infinite suffixes. -/
def EqualSuffix (W : ℕ → α) (s e : ℕ) : Prop :=
  ∀ k, W (s + k) = W (e + k)

/-- Equal infinite suffixes, letter by letter. -/
theorem equalSuffix_iff (W : ℕ → α) {s e : ℕ} (h : s ≤ e) :
    EqualSuffix W s e ↔ ∀ k, e ≤ k → W (k - (e - s)) = W k := by
  constructor
  · intro he k hk
    have hh := he (k - e)
    convert hh using 1 <;> congr 1 <;> omega
  · intro he k
    have hh := he (e + k) (by omega)
    convert hh using 1; congr 1; omega

/-- A period from `A` repeats any number of times. -/
theorem periodicFrom_mul {W : ℕ → α} {A d : ℕ}
    (h : PeriodicFrom W A d) {k : ℕ} (hk : A ≤ k) (m : ℕ) :
    W (k + m * d) = W k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih]

/-- An equal suffix pair propagates any eventual period backwards. -/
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

/-- Every eventually `d`-periodic stream has a least period onset `A ≤ n`, which precedes
every equal-suffix pair and mismatches at `A - 1` when `A ≠ 0`. -/
theorem exists_periodicOnset {W : ℕ → α} {n d : ℕ}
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

/-- Restrict a comparison to a shorter prefix. -/
theorem comparison_take {w : List α} {s e n : ℕ}
    (hse : s ≤ e) (hen : e ≤ n) (_hn : n ≤ w.length)
    (hp : w.drop e <+: w.drop s) :
    (w.take n).drop e <+: (w.take n).drop s := by
  rw [List.drop_take, List.drop_take]
  exact (hp.take (n - e)).trans (List.take_prefix_take_left (by omega))

/-- Extension to another rejected endpoint preserves holehood. -/
theorem rejected_extension (M : DFA α Q) (R : Q → Q → Prop) (T : Set Q)
    [h : RejectedPath M R T] {v w : List α}
    (hv : IsReaderHole M R T v) (hvw : v <+: w) (hw : M.eval w ∈ T) :
    IsReaderHole M R T w := by
  obtain ⟨J, hJ⟩ := exists_firstRejectedPrefix M T hw
  have hvT := ((isReaderHole_iff M R T v).mp hv).1
  have hjv : J ≤ v.length := by
    by_contra hn
    apply hJ.2.2 v.length (by omega)
    simpa only [← List.prefix_iff_eq_take.mp hvw] using hvT
  apply (isReaderHole_iff M R T w).mpr
  refine ⟨hw, ?_⟩
  intro s e hse he hp hr
  have heJ := h.cone w J hw hJ s e hse he hp hr
  have hev : e ≤ v.length := heJ.trans hjv
  have htake : w.take v.length = v := (List.prefix_iff_eq_take.mp hvw).symm
  have hc := comparison_take hse.le hev hvw.length_le hp
  rw [htake] at hc
  apply ((isReaderHole_iff M R T v).mp hv).2 s e hse hev hc
  rw [← htake, List.take_take, List.take_take, min_eq_left (by omega), min_eq_left hev]
  exact hr

/-- A rejected infinite extension of a hole has no infinite admission. -/
theorem extension_noInfiniteAdmission (M : DFA α Q) (R : Q → Q → Prop) (T : Set Q)
    [RejectedPath M R T] (W : ℕ → α) {v : List α}
    (hv : IsReaderHole M R T v) (hp : v = streamPrefix W v.length)
    (ht : ∀ n, v.length ≤ n → M.eval (streamPrefix W n) ∈ T) :
    NoInfiniteAdmission M R W := by
  intro s e hse hr heq
  let n := max v.length e
  have hn : v.length ≤ n := le_max_left _ _
  have he : e ≤ n := le_max_right _ _
  have hvp : v <+: streamPrefix W n := by
    rw [hp, ← streamPrefix_take W hn]
    exact List.take_prefix _ _
  have hh := rejected_extension M R T hv hvp (ht n hn)
  apply ((isReaderHole_iff M R T _).mp hh).2 s e hse (by simpa using he) ?_ ?_
  · refine List.prefix_iff_eq_take.mpr (List.ext_getElem (by simp; omega) fun i hi _ => ?_)
    have hletter := heq (e + i) (by omega)
    rw [show e + i - (e - s) = s + i by omega] at hletter
    simp [streamPrefix, hletter]
  · simpa only [streamPrefix_take W (show s ≤ n by omega), streamPrefix_take W he] using hr

/-- Replace the prefix, retaining the entire infinite suffix. -/
def spliceStream (u : List α) (W : ℕ → α) (A : ℕ) (k : ℕ) : α :=
  if h : k < u.length then u[k] else W (A + (k - u.length))

/-- After the new prefix, the splice reads the old stream from `A`. -/
@[simp] theorem spliceStream_after (u : List α) (W : ℕ → α) (A k : ℕ) :
    spliceStream u W A (u.length + k) = W (A + k) := by simp [spliceStream]

/-- A prefix of length `n + 1` adds the letter `W n`. -/
@[simp] theorem streamPrefix_succ (W : ℕ → α) (n : ℕ) :
    streamPrefix W (n + 1) = streamPrefix W n ++ [W n] := by
  unfold streamPrefix
  rw [List.ofFn_succ_last]
  rfl

/-- A prefix of length `A + k` splits after `A`. -/
theorem streamPrefix_add (W : ℕ → α) (A k : ℕ) :
    streamPrefix W (A + k) = streamPrefix W A ++ streamPrefix (fun i => W (A + i)) k := by
  induction k with
  | zero => simp [streamPrefix]
  | succ k ih =>
    rw [show A + (k + 1) = A + k + 1 by omega, streamPrefix_succ, ih, streamPrefix_succ]
    simp [List.append_assoc]

/-- The splice begins with the new prefix. -/
theorem spliceStream_prefix (u : List α) (W : ℕ → α) (A : ℕ) :
    streamPrefix (spliceStream u W A) u.length = u := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [streamPrefix, spliceStream]

/-- A splice at a cut with the same state reaches the same states afterwards. -/
theorem spliceStream_eval (M : DFA α Q) {u : List α} {W : ℕ → α} {A : ℕ}
    (hu : M.eval u = M.eval (streamPrefix W A)) (k : ℕ) :
    M.eval (streamPrefix (spliceStream u W A) (u.length + k)) =
      M.eval (streamPrefix W (A + k)) := by
  rw [streamPrefix_add, streamPrefix_add, spliceStream_prefix]
  simp only [spliceStream_after, DFA.eval, DFA.evalFrom_of_append]
  change M.evalFrom (M.eval u) _ = M.evalFrom (M.eval (streamPrefix W A)) _
  rw [hu]

/-- A splice of a stream periodic from `A` is periodic from the end of the new prefix. -/
theorem spliceStream_periodic {u : List α} {W : ℕ → α} {A d : ℕ}
    (hp : PeriodicFrom W A d) : PeriodicFrom (spliceStream u W A) u.length d := by
  intro k hk
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_assoc, spliceStream_after, spliceStream_after]
  simpa only [Nat.add_assoc] using hp (A + i) (by omega)

/-- State preservation at the seam and its preceding mismatch are
sufficient to preserve absence of infinite admissions. -/
theorem spliceStream_noInfiniteAdmission (M : DFA α Q) (R : Q → Q → Prop)
    {u : List α} {W : ℕ → α} {A d : ℕ}
    (hp : PeriodicFrom W A d) (hc : NoInfiniteAdmission M R W)
    (hu : M.eval u = M.eval (streamPrefix W A))
    (hm : u.length ≠ 0 →
      spliceStream u W A (u.length - 1 + d) ≠ spliceStream u W A (u.length - 1)) :
    NoInfiniteAdmission M R (spliceStream u W A) := by
  intro s e hse hr heq
  have hsuf := (equalSuffix_iff _ hse.le).mpr heq
  have hs := mismatch_excludes_equalSuffix (spliceStream_periodic hp) hm hse hsuf
  have he : u.length ≤ e := by omega
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hs
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  have hA : A + i < A + j := by omega
  apply hc (A + i) (A + j) hA
  · simpa only [spliceStream_eval M hu] using hr
  · apply (equalSuffix_iff W hA.le).mp
    intro k
    have hh := hsuf k
    simpa only [Nat.add_assoc, spliceStream_after] using hh

/-- Shortest-prefix replacement keeps the onset mismatch and the
absence of infinite admissions, with prefix length at most the state count. -/
theorem compress_periodic_prefix [Fintype Q] (M : DFA α Q) (R : Q → Q → Prop)
    {W : ℕ → α} {A d : ℕ} (hd : 0 < d)
    (hp : PeriodicFrom W A d) (hc : NoInfiniteAdmission M R W)
    (hm : A ≠ 0 → W (A - 1 + d) ≠ W (A - 1)) :
    ∃ u : List α, u.length ≤ Fintype.card Q ∧
      M.eval u = M.eval (streamPrefix W A) ∧
      PeriodicFrom (spliceStream u W A) u.length d ∧
      NoInfiniteAdmission M R (spliceStream u W A) := by
  rcases A with _ | B
  · exact ⟨[], by simp, rfl, spliceStream_periodic hp,
      spliceStream_noInfiniteAdmission M R hp hc rfl (by simp)⟩
  · obtain ⟨v, _, hv, hve⟩ := Holes.exists_short_evalFrom M M.start (streamPrefix W B)
    let u := v ++ [W B]
    have he : M.eval u = M.eval (streamPrefix W (B + 1)) := by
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
      spliceStream_noInfiniteAdmission M R hp hc he hmm⟩

/-- Stream prefixes are ordered by length. -/
theorem streamPrefix_prefix (W : ℕ → α) {k n : ℕ} (hk : k ≤ n) :
    streamPrefix W k <+: streamPrefix W n := by
  rw [← streamPrefix_take W hk]
  exact List.take_prefix _ _

/-- Equal states on a deterministic trajectory have equal futures. -/
theorem trajectory_eq_future {S : Type*} (f : S → S) (q : ℕ → S)
    (hq : ∀ i, q (i + 1) = f (q i)) {i j : ℕ} (he : q i = q j) (k : ℕ) :
    q (i + k) = q (j + k) := by
  induction k with
  | zero => simpa using he
  | succ k ih => simpa only [← Nat.add_assoc, hq] using congrArg f ih

/-- A finite deterministic trajectory is eventually periodic with
positive period at most its state count. -/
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

end DeciNSSE.RejectedTail
