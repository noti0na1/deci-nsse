import DeciNSSE.Constraints.Safety
import DeciNSSE.Satisfiability.VarianceShape

/-! # Readiness and periodic admission events

The events of a covariant query `ψ ⊨? X ≤ Y` along a word are stated on the upper
path bounds of `X` and the lower path bounds of `Y` at the cuts of the word.
Readiness is tested at every cut, including zero and the terminal cut. The
child test is letter-free and remains meaningful at the terminal cut and at
arity zero. Self-admission allows both orientations of sign-flipped labels;
sign coherence relates these events to the spine clash formulas.

Both sides of a variance query read the signed translation: `(x⁺, y⁺)` on the
left (top-prefix) side and `(y⁻, x⁻)` on the right (bottom-prefix) side.

## Main declarations

- `Spine.ReadyAt`, `Spine.ChildAt`: readiness and the child condition along a path.
- `Spine.Occurs`: a readiness, terminal child, cross or self event along a word.
- `Spine.sideQuery`, `Spine.SideOccurs`: the signed query of a side and its events.
-/

namespace DeciNSSE.Spine

open SignDuality

variable {n K k : ℕ}

/-- Readiness along a path: an upper bound of `X` is bottom, a lower bound of `Y` is
top, or an upper bound of `X` is a lower bound of `Y`. -/
def ReadyAt (ψ : ConstraintSystem n K) (X Y : Var K) (π : List (Fin n)) : Prop :=
  (∃ v, UpperAt ψ π X v ∧ Lit.eqBot v ∈ ψ) ∨ (∃ v, LowerAt ψ π v Y ∧ Lit.eqTop v ∈ ψ) ∨
    ∃ v, UpperAt ψ π X v ∧ LowerAt ψ π v Y

/-- The letter-free child condition along a path: an upper bound of `X` carries an
upper constructor literal. -/
def ChildAt (ψ : ConstraintSystem n K) (X : Var K) (π : List (Fin n)) : Prop :=
  ∃ v, UpperAt ψ π X v ∧ ∃ b, Lit.leF v b ∈ ψ

/-- An event occurs along the word: readiness at a cut, the child condition at the end,
or a comparison `(s, e)` with a cross admission (a lower bound of `Y` at `s` is an upper
bound of `X` at `e`) or a self admission (an upper bound of `X` at `s` is the sign flip
of one at `e`). -/
def Occurs (ψ : ConstraintSystem n (2 * k)) (X Y : Var (2 * k)) (w : List (Fin n)) : Prop :=
  (∃ j ≤ w.length, ReadyAt ψ X Y (w.take j)) ∨ ChildAt ψ X w ∨
    ∃ s e, s < e ∧ e ≤ w.length ∧ w.drop e <+: w.drop s ∧
      ((∃ v, LowerAt ψ (w.take s) v Y ∧ UpperAt ψ (w.take e) X v) ∨
        ∃ v, UpperAt ψ (w.take s) X v ∧ UpperAt ψ (w.take e) X (flipV v))

/-- The query of the signed translation read on side `θ`: `(x⁺, y⁺)` on the
left (top-prefix) side and `(y⁻, x⁻)` on the right (bottom-prefix) side. -/
def sideQuery (x y : Var k) : Side → Var (2 * k) × Var (2 * k)
  | .left => (sv x false, sv y false)
  | .right => (sv y true, sv x true)

/-- The events of side `θ`: the events of its query in the signed translation. -/
def SideOccurs (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k)
    (θ : Side) (w : List (Fin n)) : Prop :=
  Occurs (signed c ϕ) (sideQuery x y θ).1 (sideQuery x y θ).2 w

end DeciNSSE.Spine
