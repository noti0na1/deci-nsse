import DeciNSSE.Complexity.ExpLowerBound.BinNFA
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases

/-! # A small binary automaton for the words that do not extend a `k`-bit counter

Over the symbol alphabet `{0, 1, #, $}`, let `H = C₀ # C₁ # ⋯ # C_{2^k-1} $`, where
`Cⱼ` is the `k`-bit binary expansion of `j`, least significant bit first; it has
length `(k + 1) * 2^k`. An all-final NFA `symbolNFA k` with `3 * k + 9` states accepts
a word iff it does not begin with `H`.

Encoding each symbol by two bits (`0 ↦ 00`, `1 ↦ 01`, `# ↦ 10`, `$ ↦ 11`) gives
`word k` of length `2 * (k + 1) * 2^k`, and compiling the two-bit decoder via
`stateEquivFin` and `binStateEquivFin` produces `nfa k : BinNFA (9 * k + 27)` with
at most `36 * k + 108` transitions whose Mathlib `NFA` language is `{u | ¬ word k <+: u}`.

## Main declarations

- `Counter.Symbol`, `Counter.State`, `Counter.next`, `Counter.initial`, `Counter.recordWord`
- `Counter.encode`, `Counter.decode`, `Counter.word`, `Counter.nfa`
- `Counter.nfa_final`, `Counter.nfa_accepts_iff`, `Counter.length_word`,
  `Counter.word_ne_nil`, `Counter.length_trans_nfa_le`
-/

namespace DeciNSSE.Complexity.ExpLowerBound.Counter

/-- The symbols: a bit, the block separator `#`, and the end marker `$`. -/
inductive Symbol
  /-- A bit of a block. -/
  | bit (b : Bool)
  /-- The separator `#` between blocks. -/
  | sep
  /-- The end marker `$`. -/
  | stop
  deriving DecidableEq

open _root_.DeciNSSE.Complexity.ExpLowerBound.Counter.Symbol

variable {k : ℕ}

/-- The states of the counter automaton. -/
inductive State (k : ℕ)
  /-- `E`: a deviation was found. -/
  | done
  /-- `F p`: the format checker, `p` bits into the current block. -/
  | fmt (p : Fin (k + 1))
  /-- `I`: the first block is zero so far. -/
  | zero
  /-- `C c`: the increment checker, with the carry `c` into the next bit. -/
  | carry (c : Bool)
  /-- `W b j`: the bit `b` is due after `j` more symbols other than `$`. -/
  | wait (b : Bool) (j : Fin (k + 1))
  /-- `O o`: `o` records whether the current block is all ones so far. -/
  | ones (o : Bool)
  deriving DecidableEq

open State

/-- Decrement an index in `Fin (k + 1)`, saturating at zero. -/
def down (j : Fin (k + 1)) : Fin (k + 1) := ⟨(j : ℕ) - 1, by omega⟩

@[simp] theorem val_down (j : Fin (k + 1)) : (down j : ℕ) = j - 1 := rfl

/-- The transitions of the counter automaton; a missing transition kills the branch. -/
def next (k : ℕ) : State k → Symbol → List (State k)
  | done, _ => [done]
  | fmt p, bit _ => if h : p.val < k then [fmt ⟨p.val + 1, by omega⟩] else [done]
  | fmt p, sep => if p.val = k then [fmt 0] else [done]
  | fmt p, stop => if p.val < k then [done] else []
  | zero, bit b => if b then [done] else [zero]
  | zero, _ => []
  | carry c, bit b => [carry (c && b), wait (b ^^ c) (Fin.last k)]
  | carry _, sep => [carry true]
  | carry _, stop => []
  | wait b j, bit b' =>
    if (j : ℕ) = 0 then (if b' = b then [] else [done]) else [wait b (down j)]
  | wait b j, sep => if (j : ℕ) = 0 then [] else [wait b (down j)]
  | wait _ _, stop => []
  | ones o, bit b => [ones (o && b)]
  | ones o, sep => if o then [done] else [ones true]
  | ones o, stop => if o then [] else [done]

/-- The initial states `F 0`, `I`, `C 1`, and `O 1`. -/
def initial (k : ℕ) : List (State k) := [fmt 0, zero, carry true, ones true]

/-- The all-final Mathlib `NFA` of the symbol-level counter automaton. -/
abbrev symbolNFA (k : ℕ) : NFA Symbol (State k) := allFinalNFA (initial k) (next k)

/-! ### Blocks and the counter record -/

/-- The `k`-bit binary expansion of `j`, least significant bit first. -/
def toBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | k + 1, j => decide (j % 2 = 1) :: toBits k (j / 2)

/-- Adding the carry `c` to a block, least significant bit first; the final carry is dropped. -/
def addCarry : Bool → List Bool → List Bool
  | _, [] => []
  | c, b :: B => (b ^^ c) :: addCarry (c && b) B

/-- The record `B # B₁ # ⋯ # Bₘ $` of the blocks `B, B₁, …, Bₘ`. -/
def record (B : List Bool) (Bs : List (List Bool)) : List Symbol :=
  B.map bit ++ Bs.flatMap (fun B' => sep :: B'.map bit) ++ [stop]

/-- The record `H = C₀ # C₁ # ⋯ # C_{2^k-1} $` of a `k`-bit binary counter. -/
def recordWord (k : ℕ) : List Symbol :=
  record (toBits k 0) ((List.range' 1 (2 ^ k - 1)).map (toBits k))

@[simp] theorem length_toBits (k j : ℕ) : (toBits k j).length = k := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih => simp [toBits, ih]

@[simp] theorem addCarry_false (B : List Bool) : addCarry false B = B := by
  induction B with
  | nil => rfl
  | cons b B ih => simp [addCarry, ih]

theorem toBits_zero (k : ℕ) : toBits k 0 = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih => simp [toBits, ih, List.replicate_succ]

theorem addCarry_toBits {k j : ℕ} (hj : j + 1 < 2 ^ k) :
    addCarry true (toBits k j) = toBits k (j + 1) := by
  induction k generalizing j with
  | zero => simp at hj
  | succ k ih =>
    rw [Nat.pow_succ] at hj
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · have h1 : (j + 1) % 2 = 1 := by omega
      have h2 : (j + 1) / 2 = j / 2 := by omega
      simp [toBits, addCarry, h, h1, h2]
    · have h1 : (j + 1) % 2 = 0 := by omega
      have h2 : (j + 1) / 2 = j / 2 + 1 := by omega
      simp [toBits, addCarry, h, h1, h2, ih (j := j / 2) (by omega)]

theorem all_toBits {k j : ℕ} (hj : j < 2 ^ k) :
    (toBits k j).all id = true ↔ j = 2 ^ k - 1 := by
  induction k generalizing j with
  | zero => simp at hj; simp [toBits, hj]
  | succ k ih =>
    rw [Nat.pow_succ] at hj ⊢
    have := ih (j := j / 2) (by omega)
    simp only [toBits, List.all_cons, id, Bool.and_eq_true, decide_eq_true_eq] at this ⊢
    rw [this]
    omega

private theorem record_nil (B : List Bool) : record B [] = B.map bit ++ [stop] := by simp [record]

private theorem record_cons (B B' : List Bool) (Bs : List (List Bool)) :
    record B (B' :: Bs) = B.map bit ++ sep :: record B' Bs := by simp [record]

private theorem length_record {B : List Bool} {Bs : List (List Bool)} (hB : B.length = k)
    (hBs : ∀ B' ∈ Bs, B'.length = k) : (record B Bs).length = (Bs.length + 1) * (k + 1) := by
  induction Bs generalizing B with
  | nil => simp [record_nil, hB]
  | cons B' Bs ih =>
    rw [record_cons, List.length_append, List.length_cons,
      ih (hBs B' List.mem_cons_self) fun B'' h => hBs B'' (List.mem_cons_of_mem _ h)]
    simp only [List.length_map, hB, List.length_cons]
    rw [Nat.add_one_mul (Bs.length + 1)]
    omega

private theorem length_of_mem_map_toBits {l : List ℕ} {B : List Bool} (hB : B ∈ l.map (toBits k)) :
    B.length = k := by
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 hB
  exact length_toBits k j

/-- The counter record has `2 ^ k` blocks of `k + 1` symbols. -/
theorem length_recordWord (k : ℕ) : (recordWord k).length = (k + 1) * 2 ^ k := by
  rw [recordWord, length_record (length_toBits k 0) fun _ => length_of_mem_map_toBits]
  simp only [List.length_map, List.length_range']
  rw [Nat.sub_add_cancel Nat.one_le_two_pow, Nat.mul_comm]

/-! ### Component characterization of `symbolNFA` -/

private def Accepts (q : State k) (w : List Symbol) : Prop :=
  w ∈ (symbolNFA k).acceptsFrom {q}

@[simp] private theorem accepts_nil (q : State k) : Accepts q [] :=
  nil_mem_acceptsFrom_allFinalNFA ..

@[simp] private theorem accepts_cons (q : State k) (a : Symbol) (w : List Symbol) :
    Accepts q (a :: w) ↔ ∃ r ∈ next k q a, Accepts r w :=
  cons_mem_acceptsFrom_allFinalNFA ..

@[simp] private theorem accepts_done (w : List Symbol) : Accepts (k := k) done w := by
  induction w with
  | nil => simp
  | cons a w ih => exact (accepts_cons ..).mpr ⟨done, by simp [next], ih⟩

private theorem next_wait_of_ne {b : Bool} {j : Fin (k + 1)} (hj : (j : ℕ) ≠ 0) {a : Symbol}
    (ha : a ≠ stop) : next k (wait b j) a = [wait b (down j)] := by
  cases a with
  | bit => simp [next, hj]
  | sep => simp [next, hj]
  | stop => exact absurd rfl ha

private theorem accepts_wait_append {b : Bool} {u : List Symbol} (hu : stop ∉ u) {j : Fin (k + 1)}
    (hj : u.length ≤ j) (w : List Symbol) :
    Accepts (k := k) (wait b j) (u ++ w) ↔
      Accepts (k := k) (wait b ⟨j - u.length, by omega⟩) w := by
  induction u generalizing j with
  | nil => simp
  | cons a u ih =>
    simp only [List.length_cons, List.mem_cons, not_or] at hj hu
    rw [List.cons_append, accepts_cons, next_wait_of_ne (by omega) (Ne.symm hu.1)]
    simp only [List.mem_singleton, exists_eq_left]
    have h := ih hu.2 (j := down j) (by simp; omega)
    simpa [Nat.sub_sub, Nat.add_comm] using h

private theorem accepts_wait_iff {b : Bool} {u : List Symbol} (hu : stop ∉ u) {j : Fin (k + 1)}
    (hj : (j : ℕ) = u.length) (t : Symbol) (v : List Symbol) :
    Accepts (wait b j) (u ++ t :: v) ↔ t = bit (!b) := by
  rw [accepts_wait_append hu hj.ge]
  cases t with
  | bit b' => cases b <;> cases b' <;> simp [next, hj]
  | sep => simp [next, hj]
  | stop => simp [next]

private theorem not_accepts_wait_stop {b : Bool} {u : List Symbol} (hu : stop ∉ u) {j : Fin (k + 1)}
    (hj : u.length < j) (v : List Symbol) :
    ¬ Accepts (wait b j) (u ++ stop :: v) := by
  rw [accepts_wait_append hu hj.le]
  simp [next]

private theorem accepts_carry_block_iff {B Q R : List Bool} (c : Bool) (hk : B.length + Q.length = k)
    (hR : R.length = B.length) (u : List Symbol) :
    Accepts (k := k) (carry c) (B.map bit ++ sep :: (Q ++ R).map bit ++ u) ↔
      addCarry c B ≠ R ∨ Accepts (k := k) (carry true) ((Q ++ R).map bit ++ u) := by
  induction B generalizing c Q R with
  | nil =>
    rw [List.length_nil, List.length_eq_zero_iff] at hR
    subst hR
    simp [next, addCarry]
  | cons b B ih =>
    cases R with
    | nil => simp at hR
    | cons r R =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hR hk
      have hw := accepts_wait_iff (k := k) (b := b ^^ c)
        (u := B.map bit ++ sep :: Q.map bit) (by simp) (j := Fin.last k)
        (by simp; omega) (bit r) (R.map bit ++ u)
      have hb := ih (c && b) (Q := Q ++ [r]) (R := R) (by simp; omega) hR
      simp only [List.map_append, List.map_cons, List.append_assoc, List.cons_append,
        List.nil_append] at hw hb ⊢
      simp only [accepts_cons, next, List.mem_cons, exists_eq_or_imp,
        exists_eq_left, List.not_mem_nil, or_false, addCarry]
      rw [hb, hw]
      cases r <;> cases b <;> cases c <;> simp

private theorem not_accepts_carry_stop {B : List Bool} (c : Bool) (hB : B.length ≤ k) (v : List Symbol) :
    ¬ Accepts (k := k) (carry c) (B.map bit ++ stop :: v) := by
  induction B generalizing c with
  | nil => simp [next]
  | cons b B ih =>
    simp only [List.length_cons] at hB
    simp only [List.map_cons, List.cons_append, accepts_cons, next,
      List.mem_cons, exists_eq_or_imp, exists_eq_left, List.not_mem_nil, or_false, not_or]
    exact ⟨ih _ (by omega), not_accepts_wait_stop (by simp) (by simp; omega) v⟩

private theorem not_accepts_carry_record_nil {B : List Bool} (hB : B.length ≤ k) (v : List Symbol) :
    ¬ Accepts (k := k) (carry true) (record B [] ++ v) := by
  simpa [record_nil] using not_accepts_carry_stop true hB v

private theorem accepts_carry_record_cons {B B' : List Bool} (hB : B.length = k) (hB' : B'.length = k)
    (Bs : List (List Bool)) (v : List Symbol) :
    Accepts (k := k) (carry true) (record B (B' :: Bs) ++ v) ↔
      addCarry true B ≠ B' ∨ Accepts (k := k) (carry true) (record B' Bs ++ v) := by
  have h := accepts_carry_block_iff (k := k) (Q := []) (R := B') true (by simpa using hB)
    (by rw [hB, hB']) (Bs.flatMap (fun B'' => sep :: B''.map bit) ++ [stop] ++ v)
  simp only [List.nil_append] at h
  simpa [record, List.append_assoc] using h

private theorem accepts_ones_bits (o : Bool) (B : List Bool) (u : List Symbol) :
    Accepts (k := k) (ones o) (B.map bit ++ u) ↔ Accepts (k := k) (ones (o && B.all id)) u := by
  induction B generalizing o with
  | nil => simp
  | cons b B ih => simp [next, ih, Bool.and_assoc]

private theorem accepts_ones_record_nil (B : List Bool) (v : List Symbol) :
    Accepts (k := k) (ones true) (record B [] ++ v) ↔ B.all id = false := by
  rw [record_nil, List.append_assoc, accepts_ones_bits]
  cases B.all id <;> simp [next]

private theorem accepts_ones_record_cons (B B' : List Bool) (Bs : List (List Bool)) (v : List Symbol) :
    Accepts (k := k) (ones true) (record B (B' :: Bs) ++ v) ↔
      B.all id = true ∨ Accepts (k := k) (ones true) (record B' Bs ++ v) := by
  rw [record_cons, List.append_assoc, accepts_ones_bits]
  cases B.all id <;> simp [next]

private theorem accepts_zero_record_iff (B : List Bool) (Bs : List (List Bool)) (v : List Symbol) :
    Accepts (k := k) zero (record B Bs ++ v) ↔ true ∈ B := by
  have hgo (t : Symbol) (ht : t = sep ∨ t = stop) (w : List Symbol) :
      Accepts (k := k) zero (B.map bit ++ t :: w) ↔ true ∈ B := by
    induction B with
    | nil => rcases ht with rfl | rfl <;> simp [next]
    | cons b B ih => cases b <;> simp [next, ih]
  cases Bs with
  | nil => simpa [record_nil] using hgo stop (Or.inr rfl) v
  | cons B' Bs => simpa [record_cons] using hgo sep (Or.inl rfl) (record B' Bs ++ v)

private theorem accepts_fmt_bits {P : List Bool} {p : Fin (k + 1)} (hP : (p : ℕ) + P.length = k)
    (u : List Symbol) :
    Accepts (fmt p) (P.map bit ++ u) ↔ Accepts (fmt (Fin.last k)) u := by
  induction P generalizing p with
  | nil =>
    have : p = Fin.last k := Fin.ext (by simpa using hP)
    simp [this]
  | cons b P ih =>
    simp only [List.length_cons] at hP
    have hp : (p : ℕ) < k := by omega
    simp only [List.map_cons, List.cons_append, accepts_cons, next, hp,
      dite_true, List.mem_singleton, exists_eq_left]
    exact ih (by simp only; omega)

private theorem not_accepts_fmt_record {B : List Bool} {Bs : List (List Bool)} (hB : B.length = k)
    (hBs : ∀ B' ∈ Bs, B'.length = k) (v : List Symbol) :
    ¬ Accepts (k := k) (fmt 0) (record B Bs ++ v) := by
  induction Bs generalizing B with
  | nil =>
    rw [record_nil, List.append_assoc, accepts_fmt_bits (by simpa using hB)]
    simp [next]
  | cons B' Bs ih =>
    rw [record_cons, List.append_assoc, accepts_fmt_bits (by simpa using hB)]
    simpa [next] using ih (hBs B' List.mem_cons_self) fun B'' h =>
      hBs B'' (List.mem_cons_of_mem _ h)

private theorem not_accepts_fmt_cases {p : Fin (k + 1)} {w : List Symbol}
    (h : ¬ Accepts (k := k) (fmt p) w) :
    ∃ P : List Bool, (p : ℕ) + P.length = k ∧ ((∃ v, w = P.map bit ++ stop :: v) ∨
      ∃ w', w = P.map bit ++ sep :: w' ∧ ¬ Accepts (k := k) (fmt 0) w') := by
  induction w generalizing p with
  | nil => exact absurd (accepts_nil _) h
  | cons t w ih =>
    cases t with
    | bit b =>
      by_cases hp : (p : ℕ) < k
      · simp only [accepts_cons, next, hp, dite_true,
          List.mem_singleton, exists_eq_left] at h
        obtain ⟨P, hP, hw⟩ := ih h
        exact ⟨b :: P, by simp at hP ⊢; omega, by simpa using hw⟩
      · simp [next, hp] at h
    | sep =>
      by_cases hp : (p : ℕ) = k
      · simp only [accepts_cons, next, hp, ite_true,
          List.mem_singleton, exists_eq_left] at h
        exact ⟨[], by simpa using hp, Or.inr ⟨w, rfl, h⟩⟩
      · simp [next, hp] at h
    | stop =>
      by_cases hp : (p : ℕ) < k
      · simp [next, hp] at h
      · exact ⟨[], by simp; omega, Or.inl ⟨w, rfl⟩⟩

private theorem exists_record_of_not_accepts_fmt {w : List Symbol}
    (h : ¬ Accepts (k := k) (fmt 0) w) :
    ∃ B Bs v, B.length = k ∧ (∀ B' ∈ Bs, B'.length = k) ∧ w = record B Bs ++ v := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    obtain ⟨P, hP, ⟨v, rfl⟩ | ⟨w', rfl, hw'⟩⟩ := not_accepts_fmt_cases h
    · exact ⟨P, [], v, by simpa using hP, by simp, by simp [record_nil]⟩
    · obtain ⟨B, Bs, v, hB, hBs, rfl⟩ := ih _ (by subst hn; simp; omega) hw' rfl
      refine ⟨P, B :: Bs, v, by simpa using hP, ?_, by simp [record_cons]⟩
      simpa [hB] using hBs

private theorem not_accepts_carry_ones_iff {j : ℕ} (hj : j < 2 ^ k) {Bs : List (List Bool)}
    (hBs : ∀ B ∈ Bs, B.length = k) (v : List Symbol) :
    (¬ Accepts (k := k) (carry true) (record (toBits k j) Bs ++ v) ∧
        ¬ Accepts (k := k) (ones true) (record (toBits k j) Bs ++ v)) ↔
      Bs = (List.range' (j + 1) (2 ^ k - 1 - j)).map (toBits k) := by
  induction Bs generalizing j with
  | nil =>
    rw [accepts_ones_record_nil, Bool.not_eq_false, all_toBits hj]
    simp only [not_accepts_carry_record_nil (length_toBits k j).le, not_false_eq_true,
      true_and, List.nil_eq, List.map_eq_nil_iff, List.range'_eq_nil_iff]
    omega
  | cons B' Bs ih =>
    have hB' := hBs B' List.mem_cons_self
    have hBs' : ∀ B ∈ Bs, B.length = k := fun B h => hBs B (List.mem_cons_of_mem _ h)
    rw [accepts_carry_record_cons (length_toBits k j) hB', accepts_ones_record_cons]
    by_cases htop : j = 2 ^ k - 1
    · have : 2 ^ k - 1 - j = 0 := by omega
      simp [this, (all_toBits hj).2 htop]
    · have hj' : j + 1 < 2 ^ k := by omega
      have hall : (toBits k j).all id = false := by
        rw [← Bool.not_eq_true, all_toBits hj]; exact htop
      have hsplit : 2 ^ k - 1 - j = (2 ^ k - 1 - (j + 1)) + 1 := by omega
      rw [addCarry_toBits hj', hall, hsplit, List.range'_succ, List.map_cons,
        List.cons.injEq, ← ih hj' hBs']
      simp only [ne_eq, not_or, not_not, Bool.false_eq_true, false_or, and_assoc]
      constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩

/-- The symbol-level counter NFA accepts `w` iff `w` does not begin with `recordWord k`. -/
theorem mem_accepts_symbolNFA_iff (w : List Symbol) :
    w ∈ (symbolNFA k).accepts ↔ ¬ recordWord k <+: w := by
  rw [mem_accepts_allFinalNFA, ← not_iff_not, not_not]
  change (¬ ∃ p ∈ initial k, Accepts p w) ↔ _
  simp only [initial, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
    exists_eq_left, not_or]
  constructor
  · rintro ⟨hF, hI, hC, hO⟩
    obtain ⟨B, Bs, v, hB, hBs, rfl⟩ := exists_record_of_not_accepts_fmt hF
    rw [accepts_zero_record_iff] at hI
    have hB0 : B = toBits k 0 := by
      rw [toBits_zero, List.eq_replicate_iff]
      exact ⟨hB, fun b hb => by cases b <;> simp_all⟩
    subst hB0
    have hcount := (not_accepts_carry_ones_iff (Nat.two_pow_pos k) hBs v).1 ⟨hC, hO⟩
    rw [Nat.sub_zero, Nat.zero_add] at hcount
    exact ⟨v, by rw [recordWord, hcount]⟩
  · rintro ⟨v, rfl⟩
    have hBs : ∀ B ∈ (List.range' 1 (2 ^ k - 1)).map (toBits k), B.length = k :=
      fun _ => length_of_mem_map_toBits
    have hcount := (not_accepts_carry_ones_iff (j := 0) (Nat.two_pow_pos k) hBs v).2 (by simp)
    refine ⟨not_accepts_fmt_record (length_toBits k 0) hBs v, ?_, hcount⟩
    rw [recordWord, accepts_zero_record_iff, toBits_zero]
    simp

/-! ### Two-bit binary encoding and compiled `BinNFA` -/

/-- The two-bit encoding `0 ↦ 00`, `1 ↦ 01`, `# ↦ 10`, `$ ↦ 11` of a symbol. -/
def bits : Symbol → List (Fin 2)
  | bit false => [0, 0]
  | bit true => [0, 1]
  | sep => [1, 0]
  | stop => [1, 1]

/-- The symbol encoded by the two-bit pair `a b`. -/
def symbolOfBits (a b : Fin 2) : Symbol :=
  if a = 0 then bit (b = 1) else if b = 0 then sep else stop

/-- The two-bit encoding of a symbol word. -/
def encode (w : List Symbol) : List (Fin 2) := w.flatMap bits

/-- The symbol word decoded from the longest even-length prefix of a binary word. -/
def decode : List (Fin 2) → List Symbol
  | a :: b :: u => symbolOfBits a b :: decode u
  | _ => []

private theorem bits_symbolOfBits (a b : Fin 2) : bits (symbolOfBits a b) = [a, b] := by
  fin_cases a <;> fin_cases b <;> rfl

@[simp] private theorem length_bits (t : Symbol) : (bits t).length = 2 := by
  rcases t with (_ | _) | _ | _ <;> rfl

@[simp] theorem length_encode (w : List Symbol) : (encode w).length = 2 * w.length := by
  simp [encode, List.length_flatMap, List.map_const', Nat.mul_comm]

private theorem decode_encode_append (w : List Symbol) (r : List (Fin 2)) :
    decode (encode w ++ r) = w ++ decode r := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    rw [encode, List.flatMap_cons, List.append_assoc, ← encode]
    rcases t with (_ | _) | _ | _ <;> simp [bits, decode, symbolOfBits, ih]

private theorem encode_decode_prefix : ∀ u : List (Fin 2), encode (decode u) <+: u
  | [] => List.prefix_rfl
  | [_] => List.nil_prefix
  | a :: b :: u => by
    rw [decode, encode, List.flatMap_cons, ← encode, bits_symbolOfBits]
    simpa [List.cons_prefix_cons] using encode_decode_prefix u

theorem encode_prefix_iff (w : List Symbol) (u : List (Fin 2)) :
    encode w <+: u ↔ w <+: decode u := by
  constructor
  · rintro ⟨r, rfl⟩
    exact ⟨decode r, (decode_encode_append w r).symm⟩
  · rintro ⟨r, hr⟩
    refine List.IsPrefix.trans ⟨encode r, ?_⟩ (encode_decode_prefix u)
    rw [← hr, encode, encode, encode, List.flatMap_append]

/-- The states of the binary automaton: `(q, none)` is `q`, and `(q, some a)` is `q`
after the first bit `a` of a code. -/
abbrev BinState (k : ℕ) := State k × Option (Fin 2)

/-- The binary step function. -/
def binNext (k : ℕ) : BinState k → Fin 2 → List (BinState k)
  | (q, none), a => [(q, some a)]
  | (q, some a), b => (next k q (symbolOfBits a b)).map fun r => (r, none)

private abbrev binNFA (k : ℕ) : NFA (Fin 2) (BinState k) :=
  allFinalNFA ((initial k).map fun q => (q, none)) (binNext k)

private def BinAccepts (q : BinState k) (u : List (Fin 2)) : Prop :=
  u ∈ (binNFA k).acceptsFrom {q}

@[simp] private theorem binAccepts_nil (q : BinState k) : BinAccepts q [] :=
  nil_mem_acceptsFrom_allFinalNFA ..

@[simp] private theorem binAccepts_cons (q : BinState k) (a : Fin 2) (u : List (Fin 2)) :
    BinAccepts q (a :: u) ↔ ∃ r ∈ binNext k q a, BinAccepts r u :=
  cons_mem_acceptsFrom_allFinalNFA ..

private theorem binAccepts_iff (q : State k) :
    ∀ u : List (Fin 2), BinAccepts (q, none) u ↔ Accepts q (decode u)
  | [] => by simp [decode]
  | [a] => by simp [binNext, decode]
  | a :: b :: u => by
    simp only [binAccepts_cons, binNext, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_left, List.mem_map, decode, accepts_cons]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, hrun⟩
      exact ⟨r, hr, (binAccepts_iff r u).mp hrun⟩
    · rintro ⟨r, hr, hrun⟩
      exact ⟨(r, none), ⟨r, hr, rfl⟩, (binAccepts_iff r u).mpr hrun⟩

/-- Canonical bijection numbering the `3 * k + 9` symbol-level states. -/
def stateEquivFin (k : ℕ) : State k ≃ Fin (3 * k + 9) where
  toFun
    | done => ⟨0, by omega⟩
    | zero => ⟨1, by omega⟩
    | carry c => ⟨2 + c.toNat, by cases c <;> simp⟩
    | ones o => ⟨4 + o.toNat, by cases o <;> simp⟩
    | fmt p => ⟨6 + p.val, by omega⟩
    | wait b j => ⟨k + 7 + 2 * j.val + b.toNat, by cases b <;> simp <;> omega⟩
  invFun i :=
    if i.val = 0 then done
    else if i.val = 1 then zero
    else if i.val = 2 then carry false
    else if i.val = 3 then carry true
    else if i.val = 4 then ones false
    else if i.val = 5 then ones true
    else if h1 : i.val < k + 7 then fmt ⟨i.val - 6, by omega⟩
    else wait ((i.val - (k + 7)) % 2 == 1) ⟨(i.val - (k + 7)) / 2, by omega⟩
  left_inv q := by
    rcases q with _ | p | _ | (_ | _) | ⟨(_ | _), j⟩ | (_ | _)
    · rfl
    · have hp := p.isLt
      dsimp only
      split_ifs <;> try omega
      congr 1; apply Fin.ext; dsimp only; omega
    · rfl
    · rfl
    · rfl
    · have hj := j.isLt
      dsimp only [Bool.toNat_false]
      split_ifs <;> try omega
      have hm : ((k + 7 + 2 * j.val + 0 - (k + 7)) % 2 == 1) = false := by
        rw [beq_eq_false_iff_ne]; omega
      rw [hm]; congr 1; apply Fin.ext; dsimp only; omega
    · have hj := j.isLt
      dsimp only [Bool.toNat_true]
      split_ifs <;> try omega
      have hm : ((k + 7 + 2 * j.val + 1 - (k + 7)) % 2 == 1) = true := by
        rw [beq_iff_eq]; omega
      rw [hm]; congr 1; apply Fin.ext; dsimp only; omega
    · rfl
    · rfl
  right_inv i := by
    rcases i with ⟨v, hv⟩
    dsimp only
    split_ifs with h0 h1 h2 h3 h4 h5 h6
    all_goals try (apply Fin.ext; dsimp only [Bool.toNat_false, Bool.toNat_true]; omega)
    generalize hb : ((v - (k + 7)) % 2 == 1) = b
    cases b
    · simp only [beq_eq_false_iff_ne] at hb
      apply Fin.ext; dsimp only [Bool.toNat_false]; omega
    · simp only [beq_iff_eq] at hb
      apply Fin.ext; dsimp only [Bool.toNat_true]; omega

private def optionFin2Equiv : Option (Fin 2) ≃ Fin 3 where
  toFun
    | none => 0
    | some 0 => 1
    | some 1 => 2
  invFun
    | 0 => none
    | 1 => some 0
    | 2 => some 1
  left_inv o := by
    cases o with
    | none => rfl
    | some a => fin_cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Canonical bijection numbering the `9 * k + 27` binary states. -/
def binStateEquivFin (k : ℕ) : BinState k ≃ Fin (9 * k + 27) :=
  (((stateEquivFin k).prodCongr optionFin2Equiv).trans finProdFinEquiv).trans (finCongr (by omega))

/-- All states of the binary automaton, listed via `binStateEquivFin`. -/
def binStates (k : ℕ) : List (BinState k) :=
  (List.finRange (9 * k + 27)).map (binStateEquivFin k).symm

private theorem mem_binStates (q : BinState k) : q ∈ binStates k :=
  List.mem_map.mpr ⟨binStateEquivFin k q, List.mem_finRange _, Equiv.symm_apply_apply _ _⟩

/-- The binary counter automaton, with `9 * k + 27` states, all final. -/
def nfa (k : ℕ) : BinNFA (9 * k + 27) :=
  BinNFA.ofStep (binStates k) ((initial k).map fun q => (q, none)) (binNext k) (binStateEquivFin k)

/-- The binary encoding `W` of the counter record `H`. -/
def word (k : ℕ) : List (Fin 2) := encode (recordWord k)

/-- Every state of the counter automaton is final. -/
theorem nfa_final (q : Fin (9 * k + 27)) : (nfa k).final q = true := rfl

/-- **The binary counter automaton** accepts exactly the words that do not begin with `word k`. -/
theorem nfa_accepts_iff (u : List (Fin 2)) :
    u ∈ (nfa k).toNFA.accepts ↔ ¬ word k <+: u := by
  rw [nfa, BinNFA.toNFA_accepts_ofStep (binStateEquivFin k).injective mem_binStates,
    mem_accepts_allFinalNFA, word, encode_prefix_iff, ← mem_accepts_symbolNFA_iff,
    mem_accepts_allFinalNFA]
  simp only [List.mem_map]
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, hrun⟩
    exact ⟨q, hq, (binAccepts_iff q u).mp hrun⟩
  · rintro ⟨q, hq, hrun⟩
    exact ⟨(q, none), ⟨q, hq, rfl⟩, (binAccepts_iff q u).mpr hrun⟩

/-- The word `W` has length `2 * (k + 1) * 2 ^ k`. -/
theorem length_word : (word k).length = 2 * (k + 1) * 2 ^ k := by
  rw [word, length_encode, length_recordWord, Nat.mul_assoc]

variable (k) in
/-- The counter word is nonempty. -/
theorem word_ne_nil : word k ≠ [] := by
  intro h
  have hlen := length_word (k := k)
  rw [h, List.length_nil] at hlen
  have := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) (Nat.add_one_pos k)) (Nat.two_pow_pos k)
  omega

private theorem length_next_le (q : State k) (t : Symbol) : (next k q t).length ≤ 2 := by
  cases q <;> cases t <;> simp only [next] <;> (try split_ifs) <;> simp

private theorem length_binNext_le (p : BinState k) (a : Fin 2) : (binNext k p a).length ≤ 2 := by
  obtain ⟨q, _ | b⟩ := p
  · simp [binNext]
  · simpa [binNext] using length_next_le q (symbolOfBits b a)

variable (k) in
/-- The counter automaton has at most `36 * k + 108` transitions. -/
theorem length_trans_nfa_le : (nfa k).trans.length ≤ 36 * k + 108 := by
  refine (BinNFA.length_trans_ofStep_le (c := 2) length_binNext_le).trans ?_
  simp only [binStates, List.length_map, List.length_finRange]
  omega

end DeciNSSE.Complexity.ExpLowerBound.Counter
