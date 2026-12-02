import DeciNSSE.Complexity.ExpLowerBound.Rejection
import DeciNSSE.Complexity.ExpLowerBound.Counter
import DeciNSSE.Countermodels
import DeciNSSE.Solver
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

/-! # Exponentially long counterexample witnesses

The counter automaton `Counter.nfa k` has `9 * k + 27` states, all final, and
accepts exactly the binary words without the prefix `Counter.word k`, of length
`2 * (k + 1) * 2 ^ k`. Its complement system `counterSystem n k`, for a covariant
constructor of arity `n ≥ 2`, has `9 * k + 31` variables and at most `81 * k + 247`
literals, and has finite solutions.

Its holes and unsafe words are exactly the binary words extending `Counter.word k`,
all on the right side. Hence entailment fails over finite, regular, and arbitrary
trees, and every counterexample word—whether a side-reader hole, a word passing
`refutesB`, or the word of a refutation accepted by the packed checker—has length at
least `2 * (k + 1) * 2 ^ k`, attained by `Counter.word k`. With `K = 9 * k + 31`
variables, the shortest witnesses have length at least `2 ^ ((K - 22) / 9)`.

## Main declarations

- `counterSystem`, `counterSystem_length_le`, `satisfiableFin_counterSystem`,
  `two_pow_le_length_word`
- `counterSystem_hole_iff`, `counterSystem_unsafe_iff`
- `counterSystem_hole_length`, `counterSystem_shortest_hole`, `counterSystem_shortest_refutesB`
- `counterSystem_checkRefutationPacked_length`, `counterSystem_result`
- `not_entails_counterSystem`, `not_entailsReg_counterSystem`, `not_entailsFin_counterSystem`
-/

namespace DeciNSSE.Complexity.ExpLowerBound

open Rejection Counter

/-- The complement constraint system of the `k`-bit counter automaton, with `9 * k + 31`
variables. -/
def counterSystem (n k : ℕ) : ConstraintSystem n (9 * k + 31) :=
  complementSystem n (nfa k)

variable {n : ℕ} (hn : 2 ≤ n) (k : ℕ)

/-- The system has at most `81 * k + 247` literals. -/
theorem counterSystem_length_le : (counterSystem n k).length ≤ 81 * k + 247 := by
  have := complementSystem_length_le n (nfa k)
  have := length_trans_nfa_le k
  simp only [counterSystem]
  omega

/-- The length `2 * (k + 1) * 2 ^ k` of the counter word is exponential in the number
`K = 9 * k + 31` of variables: it is at least `2 ^ ((K - 22) / 9)`. -/
theorem two_pow_le_length_word :
    2 ^ ((9 * k + 31 - 22) / 9) ≤ (word k).length := by
  rw [length_word, show (9 * k + 31 - 22) / 9 = k + 1 by omega, pow_succ]
  calc 2 ^ k * 2 = 2 * 1 * 2 ^ k := by ring
    _ ≤ 2 * (k + 1) * 2 ^ k := by gcongr; omega

/-- The system has a finite solution. -/
theorem satisfiableFin_counterSystem : SatisfiableFin (fun _ => false) (counterSystem n k) :=
  satisfiableFin _

/-- The left side has no hole, and the holes of the right side are exactly the binary
words that extend `Counter.word k`. -/
theorem counterSystem_hole_iff (θ : Side) (w : List (Fin n)) :
    LabelReader.SideHole (fun _ => false) (counterSystem n k) xVar yVar θ w ↔
      θ = .right ∧ ∃ v, w = (word k ++ v).map (Fin.castLE hn) :=
  sideHole_iff hn nfa_final (word_ne_nil k) nfa_accepts_iff θ w

/-- The unsafe words are exactly the binary words that extend `Counter.word k`, all on the
right side. -/
theorem counterSystem_unsafe_iff (θ : Side) (w : List (Fin n)) :
    Unsafe (fun _ => false) (counterSystem n k) xVar yVar θ w ↔
      θ = .right ∧ ∃ v, w = (word k ++ v).map (Fin.castLE hn) :=
  unsafe_iff hn nfa_final (word_ne_nil k) nfa_accepts_iff θ w

include hn in
/-- Every hole of a side reader has length at least `2 * (k + 1) * 2 ^ k`. -/
theorem counterSystem_hole_length {θ : Side} {w : List (Fin n)}
    (hw : LabelReader.SideHole (fun _ => false) (counterSystem n k) xVar yVar θ w) :
    2 * (k + 1) * 2 ^ k ≤ w.length := by
  obtain ⟨-, v, rfl⟩ := (counterSystem_hole_iff hn k θ w).mp hw
  simp [length_word]

include hn in
/-- The shortest holes of the side readers have length `2 * (k + 1) * 2 ^ k`. -/
theorem counterSystem_shortest_hole :
    IsLeast {ℓ | ∃ θ w,
      LabelReader.SideHole (fun _ => false) (counterSystem n k) xVar yVar θ w ∧
        w.length = ℓ} (2 * (k + 1) * 2 ^ k) := by
  refine ⟨⟨.right, (word k).map (Fin.castLE hn),
    (counterSystem_hole_iff hn k _ _).mpr ⟨rfl, [], by simp⟩, by simp [length_word]⟩, ?_⟩
  rintro ℓ ⟨θ, w, hw, rfl⟩
  exact counterSystem_hole_length hn k hw

include hn in
/-- The shortest words passing the Boolean certificate check have length `2 * (k + 1) * 2 ^ k`. -/
theorem counterSystem_shortest_refutesB :
    IsLeast {ℓ | ∃ θ w, refutesB (fun _ => false) (counterSystem n k) xVar yVar θ w = true ∧
      w.length = ℓ} (2 * (k + 1) * 2 ^ k) := by
  have hiff (θ : Side) (w : List (Fin n)) :
      refutesB (fun _ => false) (counterSystem n k) xVar yVar θ w = true ↔
        θ = .right ∧ ∃ v, w = (word k ++ v).map (Fin.castLE hn) :=
    (refutesB_iff_unsafe ..).trans (counterSystem_unsafe_iff hn k θ w)
  refine ⟨⟨.right, (word k).map (Fin.castLE hn), (hiff _ _).mpr ⟨rfl, [], by simp⟩,
    by simp [length_word]⟩, ?_⟩
  rintro ℓ ⟨θ, w, hw, rfl⟩
  obtain ⟨-, v, rfl⟩ := (hiff θ w).mp hw
  simp [length_word]

include hn in
/-- The word of every refutation accepted by the solver's packed checker has length at
least `2 * (k + 1) * 2 ^ k`. -/
theorem counterSystem_checkRefutationPacked_length {cert : Certificates.Refutation n}
    (h : Solver.Checked.checkRefutationPacked (fun _ => false) (counterSystem n k) xVar yVar cert =
      true) :
    2 * (k + 1) * 2 ^ k ≤ cert.word.length := by
  have href : refutesB (fun _ => false) (counterSystem n k) xVar yVar cert.side cert.word = true :=
    (Solver.Checked.checkRefutationPacked_eq_refutesB _ _ _ _ cert).symm.trans h
  obtain ⟨-, v, hw⟩ := (counterSystem_unsafe_iff hn k cert.side cert.word).mp
    ((refutesB_iff_unsafe ..).mp href)
  rw [hw]; simp [length_word]

include hn in
/-- Entailment fails over finite trees. -/
theorem not_entailsFin_counterSystem : ¬ EntailsFin (fun _ => false) (counterSystem n k) xVar yVar :=
  not_entailsFin hn nfa_final (word_ne_nil k) nfa_accepts_iff

include hn in
/-- Entailment fails over regular trees. -/
theorem not_entailsReg_counterSystem : ¬ EntailsReg (fun _ => false) (counterSystem n k) xVar yVar :=
  not_entailsReg hn nfa_final (word_ne_nil k) nfa_accepts_iff

include hn in
/-- Entailment fails over arbitrary trees. -/
theorem not_entails_counterSystem : ¬ Entails (fun _ => false) (counterSystem n k) xVar yVar :=
  not_entails hn nfa_final (word_ne_nil k) nfa_accepts_iff

include hn in
/-- Every result of the solver, for any search budget, is a refutation, and its word has
length at least `2 * (k + 1) * 2 ^ k`. -/
theorem counterSystem_result (r : Result (fun _ => false) (counterSystem n k) xVar yVar) :
    ∃ cert h model, r.evidence = .refuted cert h model ∧
      2 * (k + 1) * 2 ^ k ≤ cert.word.length := by
  rcases r with ⟨e, fallback⟩
  cases e with
  | entailed cert h =>
    exact absurd (Solver.Checked.checkEntailmentPacked_sound _ _ _ _ cert h)
      (not_entails_counterSystem hn k)
  | complete h =>
    exact absurd h (not_entails_counterSystem hn k)
  | refuted cert h model =>
    exact ⟨cert, h, model, rfl, counterSystem_checkRefutationPacked_length hn k h⟩

end DeciNSSE.Complexity.ExpLowerBound
