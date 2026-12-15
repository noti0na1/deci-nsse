import DeciNSSE.Main
import DeciNSSE.LowerBound.Reduction
import DeciNSSE.LowerBound.Succinct
import DeciNSSE.Complexity.ArityOne
import DeciNSSE.Complexity.ExpLowerBound

/-! # Complexity of non-structural subtype entailment

This module collects the combinatorial results behind the complexity bounds; the
complexity classes themselves (space-bounded machines and Turing machines) are
not formalized. The parameter `k` of `ConstraintSystem n k` is the number of variables,
which is at most the input size.

* `UpperBound.not_entails_iff_bounded` and its regular and finite counterparts
  bound counterexample length by `2 ^ (8 * (k + 1) ^ 4)` for every variance.
* `ArityOne.firstEndpoint_spec` needs only the first cut where X can reach
  top, strictly before `2 ^ (2 * k)`.
* `LowerBound.Succinct.sat_iff_certificate` checks the assignment-table part
  of the paper's lower bound. The circuit checks and compilation into
  constraints are proved on paper.
* `LowerBound.initialWordSystem_correct` and `initialWordSystem_size` give
  an independent mechanized reduction from exponential torus tiling.
* `ExpLowerBound.counterSystem_shortest_refutesB` gives a finitely satisfiable
  family on `9 * k + 31` variables with shortest refutation length
  `2 * (k + 1) * 2 ^ k`, for covariant constructors of arity at least two.
-/
