import Mathlib.Data.Nat.Basic
import Mathlib.Order.BoundedOrder.Basic

/-! # Ordered tree labels

Bottom, constructor, and top form the three-element bounded linear order of node labels.
-/

namespace DeciNSSE

/-- The three tree labels, ordered as bottom, constructor, and top. -/
inductive Label where
  | bot | f | top
  deriving DecidableEq, Repr

namespace Label

/-- The numerical ranks give the signature its executable linear order. -/
def rank : Label → Nat
  | bot => 0
  | f => 1
  | top => 2

theorem rank_injective : Function.Injective rank := by
  intro a b h
  cases a <;> cases b <;> simp_all [rank]

instance : LinearOrder Label := LinearOrder.lift' rank rank_injective

instance : Bot Label := ⟨.bot⟩
instance : Top Label := ⟨.top⟩

@[simp] theorem bot_le (a : Label) : bot ≤ a := by cases a <;> decide
@[simp] theorem le_top (a : Label) : a ≤ top := by cases a <;> decide

instance : BoundedOrder Label where
  bot_le := bot_le
  le_top := le_top

@[simp] theorem le_bot_iff (a : Label) : a ≤ bot ↔ a = bot := _root_.le_bot_iff
@[simp] theorem top_le_iff (a : Label) : top ≤ a ↔ a = top := _root_.top_le_iff

end Label

end DeciNSSE
