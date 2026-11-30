import Mathlib.Data.List.FinRange

/-! # Binary automata

The hardness reduction starts from universality of nondeterministic automata
over the alphabet `Fin 2`. A `BinNFA m` has state set `Fin m`, Boolean
predicates for initial and final states, and a list of transitions; `Accepts`
is its language.

Automata with structured states are specified by step functions. `Runs next p w`
holds when some run of `next` from `p` reads `w`, with all states final. Given
an injective encoding into `Fin m`, a step function on finitely many listed
states compiles to a `BinNFA` (`BinNFA.ofStep`) with the same language
(`BinNFA.accepts_ofStep`).

## Main declarations
- `BinNFA`, `BinNFA.Path`, `BinNFA.AcceptsFrom`, `BinNFA.Accepts`
- `Runs`, the runs of a step function
- `BinNFA.ofStep`, `BinNFA.exists_path_ofStep`, `BinNFA.accepts_ofStep`,
  `BinNFA.length_trans_ofStep_le`
-/

namespace DeciNSSE.Complexity

/-- A nondeterministic finite automaton over `Fin 2` with state set `Fin m`. -/
structure BinNFA (m : ℕ) where
  /-- The initial states. -/
  init : Fin m → Bool
  /-- The final states. -/
  final : Fin m → Bool
  /-- The transitions `(p, a, q)`, read as `p` goes to `q` on the letter `a`. -/
  trans : List (Fin m × Fin 2 × Fin m)

namespace BinNFA

variable {m : ℕ} (M : BinNFA m)

/-- Some run of the automaton reads the word from the first state to the second. -/
def Path : Fin m → List (Fin 2) → Fin m → Prop
  | p, [], q => p = q
  | p, a :: w, q => ∃ p', (p, a, p') ∈ M.trans ∧ Path p' w q

/-- The word is accepted from the given state. -/
def AcceptsFrom (p : Fin m) (w : List (Fin 2)) : Prop :=
  ∃ q, M.final q = true ∧ M.Path p w q

/-- The word is accepted from some initial state. -/
def Accepts (w : List (Fin 2)) : Prop :=
  ∃ p, M.init p = true ∧ M.AcceptsFrom p w

@[simp] theorem path_nil (p q : Fin m) : M.Path p [] q ↔ p = q := Iff.rfl

@[simp] theorem path_cons (p q : Fin m) (a : Fin 2) (w : List (Fin 2)) :
    M.Path p (a :: w) q ↔ ∃ p', (p, a, p') ∈ M.trans ∧ M.Path p' w q := Iff.rfl

/-- Runs split at every factorization of the word. -/
theorem path_append (p q : Fin m) (u v : List (Fin 2)) :
    M.Path p (u ++ v) q ↔ ∃ s, M.Path p u s ∧ M.Path s v q := by
  induction u generalizing p with
  | nil => simp
  | cons a u ih =>
    simp only [List.cons_append, path_cons, ih]
    constructor
    · rintro ⟨p', hp', s, hs, hv⟩; exact ⟨s, ⟨p', hp', hs⟩, hv⟩
    · rintro ⟨s, ⟨p', hp', hs⟩, hv⟩; exact ⟨p', hp', s, hs, hv⟩

@[simp] theorem acceptsFrom_nil (p : Fin m) : M.AcceptsFrom p [] ↔ M.final p = true := by
  simp [AcceptsFrom]

/-- A transition followed by a word accepted from its target is accepted. -/
theorem acceptsFrom_cons {p q : Fin m} {a : Fin 2} {w : List (Fin 2)}
    (ht : (p, a, q) ∈ M.trans) (hw : M.AcceptsFrom q w) : M.AcceptsFrom p (a :: w) := by
  obtain ⟨r, hr, hpath⟩ := hw
  exact ⟨r, hr, q, ht, hpath⟩

end BinNFA

/-! ### Step functions -/

/-- Some run of the step function `next` from the given state reads the whole word.
All states are final, so the run may end anywhere. -/
def Runs {S α : Type*} (next : S → α → List S) : S → List α → Prop
  | _, [] => True
  | p, a :: w => ∃ q ∈ next p a, Runs next q w

section Runs

variable {S α : Type*} (next : S → α → List S)

@[simp] theorem runs_nil (p : S) : Runs next p [] := trivial

@[simp] theorem runs_cons (p : S) (a : α) (w : List α) :
    Runs next p (a :: w) ↔ ∃ q ∈ next p a, Runs next q w := Iff.rfl

end Runs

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
  simp only [ofStep, List.mem_flatMap, List.mem_finRange, true_and, List.mem_map,
    Prod.mk.injEq]
  constructor
  · rintro ⟨s, -, b, q, hq, hs, rfl, rfl⟩
    obtain rfl := hidx hs
    exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨p, hall p, a, q, hq, rfl, rfl, rfl⟩

/-- When `idx` is injective, paths from `idx p` correspond to runs of `next` from `p`. -/
theorem exists_path_ofStep (hidx : Function.Injective idx) (hall : ∀ p, p ∈ states)
    (p : S) (u : List (Fin 2)) :
    (∃ j, (ofStep states starts next idx).Path (idx p) u j) ↔ Runs next p u := by
  induction u generalizing p with
  | nil => simp
  | cons a u ih =>
    simp only [path_cons, mem_trans_ofStep hidx hall, runs_cons]
    constructor
    · rintro ⟨j, _, ⟨q, hq, rfl⟩, hpath⟩
      exact ⟨q, hq, (ih q).1 ⟨j, hpath⟩⟩
    · rintro ⟨q, hq, hrun⟩
      obtain ⟨j, hpath⟩ := (ih q).2 hrun
      exact ⟨j, idx q, ⟨q, hq, rfl⟩, hpath⟩

/-- When `idx` is injective, the compiled automaton accepts `u` iff some initial state has a run
on `u`. -/
theorem accepts_ofStep (hidx : Function.Injective idx) (hall : ∀ p, p ∈ states)
    (u : List (Fin 2)) :
    (ofStep states starts next idx).Accepts u ↔ ∃ p ∈ starts, Runs next p u := by
  simp only [Accepts, AcceptsFrom]
  constructor
  · rintro ⟨i, hi, j, -, hpath⟩
    obtain ⟨p, hp, rfl⟩ : ∃ p ∈ starts, idx p = i := by simpa [ofStep] using hi
    exact ⟨p, hp, (exists_path_ofStep hidx hall p u).1 ⟨j, hpath⟩⟩
  · rintro ⟨p, hp, hrun⟩
    obtain ⟨j, hpath⟩ := (exists_path_ofStep hidx hall p u).2 hrun
    exact ⟨idx p, by simpa [ofStep] using ⟨p, hp, rfl⟩, j, rfl, hpath⟩

/-- With at most `c` successors for each state and letter, the automaton has at most `2 c`
transitions per listed state. -/
theorem length_trans_ofStep_le {c : ℕ} (h : ∀ p a, (next p a).length ≤ c) :
    (ofStep states starts next idx).trans.length ≤ states.length * (2 * c) := by
  change (states.flatMap fun p =>
    (List.finRange 2).flatMap fun a => (next p a).map fun q => (idx p, a, idx q)).length ≤ _
  have h2 : List.finRange 2 = [0, 1] := by decide
  induction states with
  | nil => simp
  | cons p states ih =>
    have h0 := h p 0
    have h1 := h p 1
    simp only [List.flatMap_cons, h2, List.flatMap_nil, List.append_nil,
      List.length_append, List.length_map, List.length_cons, Nat.succ_mul] at ih ⊢
    omega

end BinNFA

end DeciNSSE.Complexity
