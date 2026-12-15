import DeciNSSE.Constraints.Signed
import Mathlib.Tactic.ByContra

/-! # Semantic unsafety

An order failure of `x ≤ y` in a valuation is witnessed by a finite word on one of two
sides: on the left (top-prefix) side `x` reaches top along the word and `y` does not;
on the right (bottom-prefix) side `y` reaches bottom and `x` does not.

## Main declarations

- `Side`: the left (`Side.left`) and right (`Side.right`) sides of an order failure.
- `Unsafe`: unsafety of a word on a side.
- `sideQuery`, `Separates`, `unsafe_iff_separates`: the same test on signed trees.
- `entails_iff_not_sideUnsafe`: entailment is the absence of unsafe words.
-/

namespace DeciNSSE

variable {n k : ℕ}

/-- The top-prefix (`left`) and bottom-prefix (`right`) sides of an order failure of `x ≤ y`. -/
inductive Side
  /-- The top-prefix side: along the word, `x` reaches top and `y` does not. -/
  | left
  /-- The bottom-prefix side: along the word, `y` reaches bottom and `x` does not. -/
  | right
  deriving DecidableEq, Repr

/-- Unsafety of a word on a side, for solutions of variance `c` and the query `x ≤ y`. -/
def Unsafe (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) :
    Side → List (Fin n) → Prop
  | .left, w => ∃ ρ, Sat c ρ ϕ ∧ prefTop c w (ρ x) ∧ ¬ prefTop c w (ρ y)
  | .right, w => ∃ ρ, Sat c ρ ϕ ∧ prefBot c w (ρ y) ∧ ¬ prefBot c w (ρ x)

/-- An unsatisfiable system has no unsafe word. -/
theorem not_unsafe_of_unsat {c : Fin n → Bool} {ϕ : ConstraintSystem n k} {x y : Var k} {θ : Side}
    (h : ¬ Satisfiable c ϕ) (w : List (Fin n)) : ¬ Unsafe c ϕ x y θ w := by
  cases θ <;> exact fun ⟨ρ, hs, _⟩ => h ⟨ρ, hs⟩

/-- Entailment holds iff no word is unsafe on either side. -/
theorem entails_iff_not_sideUnsafe (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) :
    Entails c ϕ x y ↔ ∀ θ w, ¬ Unsafe c ϕ x y θ w := by
  rw [entails_iff_safe]
  constructor
  · intro h θ w
    cases θ
    · rintro ⟨ρ, hs, ht, hn⟩; exact hn ((h w ρ hs).1 ht)
    · rintro ⟨ρ, hs, hb, hn⟩; exact hn ((h w ρ hs).2 hb)
  · intro h w ρ hs
    refine ⟨fun ht => ?_, fun hb => ?_⟩
    · by_contra hn; exact h .left w ⟨ρ, hs, ht, hn⟩
    · by_contra hn; exact h .right w ⟨ρ, hs, hb, hn⟩

/-- Both sides ask for top at the first signed root but not at the second. -/
def sideQuery (x y : Var k) : Side → Var (2 * k) × Var (2 * k)
  | .left => (sv x false, sv y false)
  | .right => (sv y true, sv x true)

variable {c : Fin n → Bool} {ϕ : ConstraintSystem n k} {x y : Var k} {w : List (Fin n)}
  {ρ : Var k → Tree n} {θ : Side}

/-- A fixed assignment separates the two signed roots along the given word. -/
def Separates (c : Fin n → Bool) (ρ : Var k → Tree n) (X Y : Var (2 * k)) (w : List (Fin n)) :=
  covPrefTop w (normalized c ρ X) ∧ ¬ covPrefTop w (normalized c ρ Y)

theorem unsafe_iff_separates (θ : Side) :
    Unsafe c ϕ x y θ w ↔ ∃ ρ, Sat c ρ ϕ ∧
      Separates c ρ (sideQuery x y θ).1 (sideQuery x y θ).2 w := by
  cases θ <;> simp only [Unsafe, sideQuery, Separates, normalized_sv, normalize_true,
    prefTop_iff_normalize, prefBot_iff_normalize, covPrefTop_dual]

theorem Separates.not_safeAt
    (h : Separates c ρ (sideQuery x y θ).1 (sideQuery x y θ).2 w) :
    ¬ ((prefTop c w (ρ x) → prefTop c w (ρ y)) ∧ (prefBot c w (ρ y) → prefBot c w (ρ x))) := by
  intro he
  cases θ <;> simp only [Separates, sideQuery, normalized_sv, normalize_true,
    prefTop_iff_normalize, prefBot_iff_normalize, covPrefTop_dual] at h he
  · exact h.2 (he.1 h.1)
  · exact h.2 (he.2 h.1)

theorem Separates.not_le (h : Separates c ρ (sideQuery x y θ).1 (sideQuery x y θ).2 w) :
    ¬ Tree.Le c (ρ x) (ρ y) :=
  fun hle => h.not_safeAt ((treeLe_iff_safe c _ _).mp hle w)

end DeciNSSE
