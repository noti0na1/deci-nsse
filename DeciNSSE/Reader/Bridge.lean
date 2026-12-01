import DeciNSSE.Reader.LabelReader
import DeciNSSE.Spine.Clash

/-! # Label holes and semantic unsafety

Label-reader holes are exactly the words without events. Under satisfiability
they are precisely unsafe words, so the finite reader supplies the semantic
bridge required by the hole decision procedure. Both sides use the reader of
the signed translation, started at the query of the side.

## Main declarations

- `LabelReader.hole_iff_not_occurs`: label holes are the words without events.
- `LabelReader.side`, `LabelReader.SideHole`: the bundled side reader and its holes.
- `LabelReader.hole_iff_unsafe`: under satisfiability, the holes of a side are its
  unsafe words.
-/

namespace DeciNSSE.LabelReader

open Spine

variable {n k : ℕ}

section Generic

variable {ψ : ConstraintSystem n (2 * k)} {X Y : Var (2 * k)}

/-- Label holes are the words without events (no hypothesis). -/
theorem hole_iff_not_occurs (w : List (Fin n)) :
    (toReader ψ X Y).IsHole w ↔ ¬ Occurs ψ X Y w := by
  rw [Reader.isHole_iff, toReader, mem_rejected_iff, AcceptAt, Occurs]
  simp only [Admitted, mem_eval_U, mem_eval_L, not_or, not_exists, not_and, and_assoc]

end Generic

section Signed

/-- The label reader of side `θ` of the query `ϕ ⊨? x ≤ y`. -/
abbrev side (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) (θ : Side) :
    Reader (Fin n) (State (2 * k)) :=
  toReader (signed c ϕ) (sideQuery x y θ).1 (sideQuery x y θ).2

/-- The holes of side `θ` of the query `ϕ ⊨? x ≤ y`: words that the side reader
rejects without an admitted comparison. -/
abbrev SideHole (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) (θ : Side)
    (w : List (Fin n)) : Prop :=
  (side c ϕ x y θ).IsHole w

variable {c : Fin n → Bool} {ϕ : ConstraintSystem n k} {x y : Var k}

/-- Label-reader holes are the unsafe words of a satisfiable system, on either
side, for every arity and variance. -/
theorem hole_iff_unsafe (hs : Satisfiable c ϕ) (θ : Side) (w : List (Fin n)) :
    SideHole c ϕ x y θ w ↔ Unsafe c ϕ x y θ w :=
  (hole_iff_not_occurs w).trans (unsafe_iff_not_occurs hs θ w).symm

end Signed

end DeciNSSE.LabelReader
