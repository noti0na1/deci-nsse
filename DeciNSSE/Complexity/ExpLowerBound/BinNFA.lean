import Mathlib.Computability.NFA
import DeciNSSE.Data.Words

/-! # Binary automata bridged to Mathlib's `NFA`

A `BinNFA m` is a finite explicit representation of a nondeterministic automaton
over `Fin 2` with state set `Fin m` and a transition list `trans` (so literal counts
of the complement system are bounded in `trans.length`). Its semantics are given
directly by Mathlib's `NFA` via `BinNFA.toNFA`.

Structured all-final step functions `next : S → α → List S` are similarly packaged as
`allFinalNFA starts next : NFA α S` and compiled into `BinNFA m` by `BinNFA.ofStep`.

## Main declarations

- `BinNFA`, `BinNFA.toNFA`: explicit binary NFA and its Mathlib `NFA` semantics.
- `allFinalNFA`: Mathlib `NFA` of an all-final step function.
- `BinNFA.ofStep`, `BinNFA.toNFA_accepts_ofStep`, `BinNFA.length_trans_ofStep_le`:
  compiling a step function into a `BinNFA` with language preservation and transition
  count bound.
-/

namespace DeciNSSE.Complexity.ExpLowerBound

/-- A nondeterministic finite automaton over `Fin 2` with state set `Fin m` and an explicit
list of transitions. -/
structure BinNFA (m : ℕ) where
  /-- The initial states. -/
  init : Fin m → Bool
  /-- The final states. -/
  final : Fin m → Bool
  /-- The transitions `(p, a, q)`, read as `p` goes to `q` on the letter `a`. -/
  trans : List (Fin m × Fin 2 × Fin m)

/-- View an explicit `BinNFA m` as a Mathlib `NFA (Fin 2) (Fin m)`. -/
def BinNFA.toNFA {m : ℕ} (M : BinNFA m) : NFA (Fin 2) (Fin m) where
  step p a := {q | (p, a, q) ∈ M.trans}
  start := {p | M.init p = true}
  accept := {p | M.final p = true}

theorem BinNFA.mem_toNFA_step {m : ℕ} (M : BinNFA m) {p q : Fin m} {a : Fin 2} :
    q ∈ M.toNFA.step p a ↔ (p, a, q) ∈ M.trans := Iff.rfl

theorem BinNFA.mem_toNFA_evalFrom_cons {m : ℕ} (M : BinNFA m) {p q : Fin m} {a : Fin 2}
    {w : List (Fin 2)} :
    q ∈ M.toNFA.evalFrom {p} (a :: w) ↔ ∃ p', (p, a, p') ∈ M.trans ∧ q ∈ M.toNFA.evalFrom {p'} w := by
  rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
  rfl

theorem BinNFA.mem_toNFA_accepts {m : ℕ} (M : BinNFA m) {w : List (Fin 2)} :
    w ∈ M.toNFA.accepts ↔ ∃ p, M.init p = true ∧ ∃ q, M.final q = true ∧
      q ∈ M.toNFA.evalFrom {p} w := by
  rw [NFA.mem_accepts]
  constructor
  · rintro ⟨q, hq, hev⟩
    obtain ⟨p, hp, he⟩ := NFA.mem_evalFrom_iff_exists.mp hev
    exact ⟨p, hp, q, hq, he⟩
  · rintro ⟨p, hp, q, hq, he⟩
    exact ⟨q, hq, NFA.mem_evalFrom_iff_exists.mpr ⟨p, hp, he⟩⟩

/-- The all-final Mathlib `NFA` determined by a list of starting states and a step function. -/
def allFinalNFA {S α : Type*} (starts : List S) (next : S → α → List S) : NFA α S where
  step p a := {q | q ∈ next p a}
  start := {p | p ∈ starts}
  accept := Set.univ

section AllFinal

variable {S α : Type*} (starts : List S) (next : S → α → List S)

@[simp] theorem nil_mem_acceptsFrom_allFinalNFA (p : S) :
    [] ∈ (allFinalNFA starts next).acceptsFrom {p} := by
  simp [allFinalNFA]

@[simp] theorem cons_mem_acceptsFrom_allFinalNFA (p : S) (a : α) (w : List α) :
    (a :: w) ∈ (allFinalNFA starts next).acceptsFrom {p} ↔
      ∃ q ∈ next p a, w ∈ (allFinalNFA starts next).acceptsFrom {q} := by
  rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton, NFA.mem_acceptsFrom]
  constructor
  · rintro ⟨r, hr, hev⟩
    obtain ⟨q, hq, he⟩ := NFA.mem_evalFrom_iff_exists.mp hev
    exact ⟨q, hq, r, hr, he⟩
  · rintro ⟨q, hq, r, hr, he⟩
    exact ⟨r, hr, NFA.mem_evalFrom_iff_exists.mpr ⟨q, hq, he⟩⟩

theorem mem_accepts_allFinalNFA (w : List α) :
    w ∈ (allFinalNFA starts next).accepts ↔
      ∃ p ∈ starts, w ∈ (allFinalNFA starts next).acceptsFrom {p} := by
  rw [NFA.mem_accepts]
  constructor
  · rintro ⟨r, hr, hev⟩
    obtain ⟨p, hp, he⟩ := NFA.mem_evalFrom_iff_exists.mp hev
    exact ⟨p, hp, r, hr, he⟩
  · rintro ⟨p, hp, r, hr, he⟩
    exact ⟨r, hr, NFA.mem_evalFrom_iff_exists.mpr ⟨p, hp, he⟩⟩

end AllFinal

namespace BinNFA

variable {S : Type*} {m : ℕ}

/-- Compile a step function `next` on listed states into an all-final `BinNFA m` using initial
states `starts` and state encoding `idx`. -/
def ofStep (states starts : List S) (next : S → Fin 2 → List S) (idx : S → Fin m) :
    BinNFA m where
  init i := starts.any fun p => idx p == i
  final _ := true
  trans := states.flatMap fun p =>
    (List.finRange 2).flatMap fun a => (next p a).map fun q => (idx p, a, idx q)

variable {states starts : List S} {next : S → Fin 2 → List S} {idx : S → Fin m}

/-- When `idx` is injective, the transitions out of `idx p` are precisely the images of
`next p`. -/
theorem mem_trans_ofStep (hidx : Function.Injective idx) (hall : ∀ p, p ∈ states) (p : S)
    (a : Fin 2) (j : Fin m) :
    (idx p, a, j) ∈ (ofStep states starts next idx).trans ↔ ∃ q ∈ next p a, idx q = j := by
  simp only [ofStep, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨s, -, b, q, hq, hs, rfl, rfl⟩
    obtain rfl := hidx hs
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨p, hall p, a, q, hq, rfl, rfl, rfl⟩

/-- When `idx` is injective, nonempty evaluation from `idx p` matches acceptance of
`allFinalNFA` from `p`. -/
theorem exists_evalFrom_ofStep (hidx : Function.Injective idx) (hall : ∀ p, p ∈ states)
    (p : S) (u : List (Fin 2)) :
    (∃ j, j ∈ (ofStep states starts next idx).toNFA.evalFrom {idx p} u) ↔
      u ∈ (allFinalNFA starts next).acceptsFrom {p} := by
  induction u generalizing p with
  | nil => simp [allFinalNFA]
  | cons a u ih =>
    simp only [mem_toNFA_evalFrom_cons, mem_trans_ofStep hidx hall,
      cons_mem_acceptsFrom_allFinalNFA]
    constructor
    · rintro ⟨j, _, ⟨q, hq, rfl⟩, hpath⟩
      exact ⟨q, hq, (ih q).mp ⟨j, hpath⟩⟩
    · rintro ⟨q, hq, hrun⟩
      obtain ⟨j, hpath⟩ := (ih q).mpr hrun
      exact ⟨j, idx q, ⟨q, hq, rfl⟩, hpath⟩

/-- When `idx` is injective, the compiled automaton accepts the exact same language as
`allFinalNFA starts next`. -/
theorem toNFA_accepts_ofStep (hidx : Function.Injective idx) (hall : ∀ p, p ∈ states) :
    (ofStep states starts next idx).toNFA.accepts = (allFinalNFA starts next).accepts := by
  ext u
  rw [mem_toNFA_accepts, mem_accepts_allFinalNFA]
  constructor
  · rintro ⟨i, hi, j, -, hpath⟩
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ starts, idx p = i := by simpa [ofStep] using hi
    exact ⟨p, hp, (exists_evalFrom_ofStep hidx hall p u).mp ⟨j, hpath⟩⟩
  · rintro ⟨p, hp, hrun⟩
    obtain ⟨j, hpath⟩ := (exists_evalFrom_ofStep hidx hall p u).mpr hrun
    exact ⟨idx p, by simpa [ofStep] using ⟨p, hp, rfl⟩, j, rfl, hpath⟩

/-- With at most `c` successors for each state and letter, the automaton has at most `2 * c`
transitions per listed state. -/
theorem length_trans_ofStep_le {c : ℕ} (h : ∀ p a, (next p a).length ≤ c) :
    (ofStep states starts next idx).trans.length ≤ states.length * (2 * c) := by
  unfold ofStep
  refine Words.length_flatMap_le states _ (c := 2 * c) fun p _ => ?_
  have hle := Words.length_flatMap_le (List.finRange 2)
    (fun a => (next p a).map fun q => (idx p, a, idx q)) (c := c)
    (fun a _ => by simpa using h p a)
  simpa using hle

end BinNFA

end DeciNSSE.Complexity.ExpLowerBound
