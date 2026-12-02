import DeciNSSE.Main
import DeciNSSE.LowerBound.Reduction
import DeciNSSE.Complexity.ArityOne
import DeciNSSE.Complexity.ExpLowerBound

/-! # Complexity of non-structural subtype entailment

This module collects the combinatorial results behind the complexity bounds; the
complexity classes themselves (space-bounded machines and Turing machines) are
not formalized. The parameter `k` of `ConstraintSystem n k` is the number of variables,
which is at most the input size.

* **Singly exponential witnesses and decisions.** A side reader with a hole has
  one of length at most `2 ^ (512 * (k + 1) ^ 4)`, independently of arity and
  variance (`UpperBound.sideHole_iff_bounded`, `decideEntails`, `decideEntailsReg`,
  `decideEntailsFin`).
* **Tiling reduction (NEXPTIME-hardness).** For every arity `n ≥ 2` and every
  variance, the emitted system is finitely satisfiable and entails its query in
  each tree domain iff the torus has no tiling with the given initial word
  (`LowerBound.torusSystem_correct`, `LowerBound.initialWordSystem_correct`,
  `LowerBound.initialWordSystem_size`).
* **Arity one.** A reader over a one-letter alphabet with a hole has one of
  length at most `Fintype.card Q - 1` (`Complexity.ArityOne.exists_hole_length_le`,
  `Complexity.ArityOne.decideEntails` and its variants).
* **Long witnesses.** For a covariant constructor of any arity `n ≥ 2` and any `k`,
  `Complexity.ExpLowerBound.counterSystem n k` has `9 * k + 31` variables, a finite
  solution, and shortest counterexample word of length exactly `2 * (k + 1) * 2 ^ k`
  (`Complexity.ExpLowerBound.counterSystem_shortest_hole`,
  `Complexity.ExpLowerBound.counterSystem_result`).
-/
