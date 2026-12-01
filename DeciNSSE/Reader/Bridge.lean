import DeciNSSE.Reader.LabelReader
import DeciNSSE.Spine.Clash

/-! # Label holes and semantic unsafety

Label-reader holes are exactly the words without events. Under satisfiability
they are precisely unsafe words, so the finite reader supplies the semantic
bridge required by the hole decision procedure. Both sides use the reader of
the signed translation, started at the query of the side.

## Main declarations

- `LabelReader.hole_iff_not_occurs`: label holes are the words without events.
- `LabelReader.sideReader`, `LabelReader.sideRejected`, `LabelReader.SideHole`:
  the label reader of one side, its rejected states, and the holes of a side.
- `LabelReader.hole_iff_unsafe`: under satisfiability, the holes of a side are its
  unsafe words.
-/

namespace DeciNSSE.LabelReader

open Spine Holes

variable {n k : ℕ}

section Generic

variable {ψ : ConstraintSystem n (2 * k)} {X Y : Var (2 * k)}

/-- Label holes are the words without events (no hypothesis). -/
theorem hole_iff_not_occurs (w : List (Fin n)) :
    IsReaderHole (reader ψ X Y) Admitted (rejected ψ) w ↔ ¬ Occurs ψ X Y w := by
  rw [isReaderHole_iff, mem_rejected_iff, AcceptAt, Occurs]
  simp only [Admitted, mem_eval_U, mem_eval_L, not_or, not_exists, not_and, and_assoc]

end Generic

section Signed

/-- The label reader of side `θ` of the query `ϕ ⊨? x ≤ y`. -/
abbrev sideReader (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) (θ : Side) :
    DFA (Fin n) (State (2 * k)) :=
  reader (signed c ϕ) (sideQuery x y θ).1 (sideQuery x y θ).2

/-- The rejected label states of the signed translation (shared by both sides). -/
abbrev sideRejected (c : Fin n → Bool) (ϕ : ConstraintSystem n k) : Set (State (2 * k)) :=
  rejected (signed c ϕ)

/-- The holes of side `θ` of the query `ϕ ⊨? x ≤ y`: words that the side reader
rejects without an admitted comparison. -/
abbrev SideHole (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) (θ : Side)
    (w : List (Fin n)) : Prop :=
  IsReaderHole (sideReader c ϕ x y θ) Admitted (sideRejected c ϕ) w

variable {c : Fin n → Bool} {ϕ : ConstraintSystem n k} {x y : Var k}

/-- Label-reader holes are the unsafe words of a satisfiable system, on either
side, for every arity and variance. -/
theorem hole_iff_unsafe (hs : Satisfiable c ϕ) (θ : Side) (w : List (Fin n)) :
    SideHole c ϕ x y θ w ↔ Unsafe c ϕ x y θ w :=
  (hole_iff_not_occurs w).trans (unsafe_iff_not_occurs hs θ w).symm

end Signed

end DeciNSSE.LabelReader
