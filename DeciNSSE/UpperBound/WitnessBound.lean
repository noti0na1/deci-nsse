import DeciNSSE.UpperBound.Periodic

/-! # A uniform bound using only the signed path relations -/

namespace DeciNSSE.UpperBound

open Shortening
open scoped List

/-- A convenient single bound for the two cases, with room for the empty signature. -/
def bound (k : ℕ) := 2 ^ (8 * (k + 1) ^ 4)

theorem shallow_le (k : ℕ) :
    factor (Fintype.card (Relations k)) ^ tri (2 * k) ≤ bound k := by
  rw [card_relations]
  have base : factor (2 ^ ((2 * k) ^ 2)) ≤ 2 ^ ((2 * k) ^ 2 + 2) := by
    rw [pow_add]
    have := Nat.one_le_pow ((2 * k) ^ 2) 2 (by decide)
    unfold factor
    omega
  refine (Nat.pow_le_pow_left base (tri (2 * k))).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [show tri (2 * k) = k * (2 * k + 1) by
    unfold tri; rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]]
  ring_nf
  omega

theorem periodic_le (k : ℕ) :
    Fintype.card (Relations k) ^ 2 + 3 * Fintype.card (Relations k) ≤ bound k := by
  rw [card_relations]
  let N := 2 ^ ((2 * k) ^ 2)
  have h : 1 ≤ N := Nat.one_le_pow _ _ (by decide)
  calc
    N ^ 2 + 3 * N ≤ N ^ 2 * 4 := by nlinarith
    _ = 2 ^ (((2 * k) ^ 2) * 2 + 2) := by rw [pow_add, pow_mul]; rfl
    _ ≤ bound k := by
      apply Nat.pow_le_pow_right (by decide)
      ring_nf
      omega

variable {n k : ℕ} {ψ : ConstraintSystem n (2 * k)} {X Y : Var (2 * k)} {w : Word n}

/-- Every passing path has a short replacement, possibly on a different branch. -/
theorem Checks.short (h : Checks ψ X Y w) :
    ∃ v, Checks ψ X Y v ∧ v.length ≤ bound k := by
  classical
  by_cases e : ∀ u, Checks ψ X Y u → ∃ a, Clear ψ X Y (UpperAt ψ (u ++ [a]))
  · obtain ⟨W, a, p, hw, per, hp, hn⟩ := extend_forever h e
    obtain ⟨V, b, hv, per', hb⟩ := hw.compress per hp
    obtain ⟨j, hj, empty⟩ := hv.early per' hp
    refine ⟨_, hv.truncate per' hp empty, ?_⟩
    rw [streamPrefix_length]
    apply le_trans _ (periodic_le k)
    have := Nat.mul_le_mul_left (Fintype.card (Relations k)) hn
    rw [sq]
    omega
  · push Not at e
    obtain ⟨u, hu, hm⟩ := e
    obtain ⟨p, ho, hk, hr, _, hl⟩ := shorten (congruent ψ) (hu.height hm)
    rw [← ho] at hu
    exact ⟨letters p, hu.keep hk hr, (Nat.le_succ _).trans (hl.trans (shallow_le k))⟩

end DeciNSSE.UpperBound
