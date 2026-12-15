import DeciNSSE.Main
import Mathlib.Data.Fin.VecNotation

/-! # Cut alignment, shared suffixes, and boundary cases for the deciders -/

namespace DeciNSSE.Shortening.Examples

open scoped List

-- Deleting one initial 0 in 00101 makes the final 01 a prefix. The
-- shortened word has the same final letter but fails comparison reflection.
private def bad : Plan ℕ := [([0], 0), ([], 1), ([], 0), ([], 1)]

#guard original bad == [0, 0, 1, 0, 1]
#guard letters bad == [0, 1, 0, 1]

example : ¬ Reflects bad := by
  intro h
  have hp := h (List.drop_suffix 2 bad) (List.suffix_refl _) (by decide)
  exact (by decide : ¬ original (bad.drop 2) <+: original bad) hp

-- Erasing different prefixes of two blocks can identify their remainders.
private def a : Plan ℕ := [([0], 1)]
private def b : Plan ℕ := [([1], 1)]

example : ¬ Coherent {a, b} := by
  intro h
  have eq := h a (by simp) b (by simp) a b (List.suffix_refl _) (List.suffix_refl _) rfl
  exact (by decide : a ≠ b) eq

-- Reuse of a deletion in the same shared suffix is safe.
example : Coherent {a} := by
  intro x hx y hy p q hp hq eq
  simp only [Finset.mem_singleton] at hx hy
  subst x y
  have len : p.length = q.length := by simpa using congrArg List.length eq
  exact (List.suffix_of_suffix_length_le hp hq len.le).eq_of_length len

private def answers {n k : ℕ} (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) :
    Bool × Bool × Bool :=
  (@decide _ (decideEntails c ϕ x y), @decide _ (decideEntailsReg c ϕ x y),
    @decide _ (decideEntailsFin c ϕ x y))

-- At arity zero the empty address suffices for either answer.
#guard answers (n := 0) (fun _ => false) [] (0 : Var 2) 1 == (false, false, false)
#guard answers (n := 0) (fun _ => false) [] (0 : Var 1) 0 == (true, true, true)

private def covariant : Fin 2 → Bool := fun _ => false

-- Distinct unconstrained roots can be separated at the empty word.
#guard answers covariant [] (0 : Var 2) 1 == (false, false, false)
#guard UpperBound.hasPath covariant [] (0 : Var 2) 1

-- Assigning both extreme leaves to one root makes every query vacuous.
private def conflict : ConstraintSystem 2 1 := [.eqBot 0, .eqTop 0]

#guard answers covariant conflict 0 0 == (true, true, true)

-- A root equal to its own binary constructor has no finite solution.
private def cycle : ConstraintSystem 2 1 := [.leF 0 ![0, 0], .fLe ![0, 0] 0]

#guard @decide _ (decideEntailsFin covariant cycle 0 0)

end DeciNSSE.Shortening.Examples
