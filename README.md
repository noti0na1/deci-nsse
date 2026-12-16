# Decidability of non-structural subtype entailment

**Non-structural subtype entailment is decidable for bottom, top, and one
constructor of arbitrary finite arity and arbitrary variance in each argument.**
This repository provides a self-contained formalization in
[Lean 4](https://lean-lang.org/) with
[Mathlib](https://github.com/leanprover-community/mathlib4), together with
computable decision procedures over **arbitrary, regular, and finite trees,
including arity zero**.

The paper [*Non-Structural Subtype Entailment Is Decidable and coNEXPTIME-Complete*](paper/main.pdf)
proves both bounds for the covariant binary product in the main text, while
[Appendix B](paper/sections/app-general.tex) extends the proof to arbitrary
arity and variance using the signed variables of the Lean development. The
LaTeX sources live in [paper](paper), alongside standalone
[upper-bound](output/pdf/upper-bound.pdf) and
[lower-bound](output/pdf/lower-bound.pdf) notes.

The input specifies an arity `n`, a variance map `c : Fin n → Bool` (`false`
for covariant, `true` for contravariant), a finite constraint system, and a
queried variable inequality. Binary covariant products and arrows are provided
as named special cases in [Instances.lean](DeciNSSE/Instances.lean).

Entailment asks whether the queried inequality holds in every solution, a
question motivated by constraint simplification in type inference.
[Problem 16 of the TLCA open problem list](https://tlca.di.unito.it/opltlca/opltlcasu23.html)
asks whether entailment is decidable for bottom, top, and one binary
constructor without fixing its variance. Our theorem covers every finite arity,
every variance, and all three tree domains, settling that question under each
reading. Working directly over paths in `Fin n`, we establish a singly
exponential witness-length bound in the number of variables; together with a
reduction from Succinct 3SAT, this yields coNEXPTIME-completeness for every
fixed arity `n ≥ 2` and every variance. Although exhaustive search up to the
worst-case bound suffices for decidability in principle, it is far too slow for
practical type inference. The [Lean solver](#lean-solver) `nsse` instead
searches for compact certificates and verifies them with proved checkers, so
every answer it prints is machine-checked for soundness.

## Contents

- [The problem](#the-problem)
  - [Why entailment matters](#why-entailment-matters)
  - [Trees and non-structural subtyping](#trees-and-non-structural-subtyping)
  - [Constraints, solutions, and the decision question](#constraints-solutions-and-the-decision-question)
  - [Which trees are allowed as solutions?](#which-trees-are-allowed-as-solutions)
- [Formal statements and decision procedures](#formal-statements-and-decision-procedures)
  - [API map](#api-map)
- [Proof of the upper bound](#proof-of-the-upper-bound)
  - [Testing a path](#testing-a-path)
  - [Shortening a witness](#shortening-a-witness)
- [Proof of the lower bound](#proof-of-the-lower-bound)
- [Complexity and scope of the algorithm](#complexity-and-scope-of-the-algorithm)
- [Lean solver](#lean-solver)
  - [Input](#input)
  - [Output and options](#output-and-options)
  - [Examples](#examples)
  - [How it works](#how-it-works)
  - [Checking certificates](#checking-certificates)
  - [What is trusted](#what-is-trusted)
- [Relation to previous work](#relation-to-previous-work)
- [Building and checking](#building-and-checking)
- [Repository layout](#repository-layout)
- [License](#license)

## The problem

### Why entailment matters

Constraint-based type inference records subtyping requirements on unknown
types. A constraint `x ≤ y` is redundant when the remaining constraints already
force it in every solution. Deciding entailment therefore enables constraint
simplification without changing the solution set. This motivation is developed
in [Niehren and Priesnitz (1999)](https://www.ps.uni-saarland.de/Publications/documents/SubTypeEntailment_99.pdf).

**Satisfiability** asks whether at least one solution exists; **entailment**
asks whether every solution satisfies a proposed inequality. Finding a single
solution does not settle entailment, and the constraint language has no literal
for `x ≰ y`.

### Trees and non-structural subtyping

The signature is `{⊥, f, ⊤}`, with one constructor `f` of arity `n`. Bottom and
top are leaves; each constructor node has children indexed by `Fin n`. Trees
may be finite or infinite. The order satisfies

```text
⊥ ≤ t ≤ ⊤                         for every tree t
f(a) ≤ f(b)                       iff, for every i,
                                    a(i) ≤ b(i) when c(i) = false,
                                    b(i) ≤ a(i) when c(i) = true.
```

For infinite trees, these rules are read coinductively: the order is their
**greatest fixed point**. Concretely, labels are ordered `⊥ < f < ⊤` at every
finite path present in both trees, reversing the comparison when the path
contains an odd number of contravariant positions. Accumulated polarity is
`polarity c`; the explicit variance relation is `Tree.Le c`. The notation `≤`
on `Tree n` denotes the covariant order used internally.

The order is *non-structural* because comparable trees may have different
shapes: `⊥ ≤ f(a) ≤ ⊤` even though the extreme trees consist of a single leaf.
For `n = 0`, the only trees are `⊥`, `f()`, and `⊤`, ordered as a three-element
chain. The uniform decision procedures cover this case as well.

### Constraints, solutions, and the decision question

A flat constraint system `ϕ` is a finite list of literals of four forms:

```text
x = ⊥     x = ⊤     x ≤ f(a)     f(a) ≤ x
```

Here `a : Fin n → Var k` selects the child variables from the `k` variables.
A solution `ρ : Var k → Tree n` satisfies every literal under `Tree.Le c`.
The queried inequality `x ≤ y` is not a primitive constraint literal. Nested
type expressions reduce to this flat form in polynomial time by naming each
compound subterm with a fresh variable ([Appendix A](paper/sections/app-flattening.tex));
this preprocessing is proved on paper rather than inside the Lean development.

The judgment `ϕ ⊨ x ≤ y` means that every solution `ρ` satisfies
`Tree.Le c (ρ x) (ρ y)`. The constraint system is finite even though its
solutions may contain infinite trees. When the system is unsatisfiable, every
query holds vacuously.

For example, `x ≤ f(a)` and `f(a) ≤ y` entail `x ≤ y` by transitivity for every
arity and variance, whereas they do not entail `y ≤ x` when `x`, `y`, and the
child variables are distinct (assign `x = ⊥`, `y = ⊤`, and every child variable
to `⊥`).

At positive arity, a variable inequality `x ≤ y` can itself be encoded by two
flat constructor literals using two existential auxiliary variables: the first
argument holds `x` and `y` (swapped when that coordinate is contravariant), and
all remaining arguments share a common filler variable. At arity zero, no flat
system with existential auxiliaries defines order between distinct variables.
Both assertions are proved in
[Constraints/Expressibility.lean](DeciNSSE/Constraints/Expressibility.lean), as
`Characterization.le_definable_iff` and `Characterization.nullary_not_definable`.
The decision interface accepts the queried inequality directly at every arity.

### Which trees are allowed as solutions?

| Domain | Meaning | Lean representation |
| --- | --- | --- |
| Arbitrary trees | All finite and infinite trees | `Tree n` |
| Regular trees | Trees with finitely many distinct rooted subtrees | Unfoldings of `TreeGraph n` |
| Finite trees | Trees with finitely many nodes | Images of `FiniteTree n` |

The representation claims are proved in
[Semantics/Characterization.lean](DeciNSSE/Semantics/Characterization.lean) by
`Characterization.unfold_range_iff` and `Characterization.toTree_range_iff`.
The order characterization is `Characterization.treeLe_eq_gfp`;
`Characterization.lfp_ne_treeLe` shows that the least fixed point differs
whenever there is at least one child position.

A regular tree can be infinite. With a binary covariant constructor, the two
constraints `f(x, x) ≤ x` and `x ≤ f(x, x)` have the full infinite constructor
tree as a solution, but no finite solution. This distinction explains why
finite-tree entailment includes a separate finite-unsatisfiability case.

## Formal statements and decision procedures

Import `DeciNSSE` to use the public API. Arity and variable count are inferred
from the inputs. All names in the following table are in namespace `DeciNSSE`.

| Procedure | Result | Domain of solutions |
| --- | --- | --- |
| `decideEntails c ϕ x y` | `Decidable (Entails c ϕ x y)` | Arbitrary trees |
| `decideEntailsReg c ϕ x y` | `Decidable (EntailsReg c ϕ x y)` | Regular trees |
| `decideEntailsFin c ϕ x y` | `Decidable (EntailsFin c ϕ x y)` | Finite trees |

The signature of the first procedure is

```lean
def decideEntails {n k : ℕ} (c : Fin n → Bool)
    (ϕ : ConstraintSystem n k) (x y : Var k) : Decidable (Entails c ϕ x y)
```

The other two take the same arguments, and none requires satisfiability or
positive arity. Each has a correctness lemma; for example,

```lean
theorem decideEntails_correct {n k : ℕ} (c : Fin n → Bool)
    (ϕ : ConstraintSystem n k) (x y : Var k) :
    @decide _ (decideEntails c ϕ x y) = true ↔ Entails c ϕ x y
```

The semantic definitions distinguish satisfaction by a given valuation from
existence of a solution:

```lean
Sat c ρ ϕ                 -- ρ satisfies every literal of ϕ
Satisfiable c ϕ           -- ∃ ρ, Sat c ρ ϕ
SatisfiableFin c ϕ        -- ∃ σ : Var k → FiniteTree n, Sat c (FiniteTree.toTree ∘ σ) ϕ
Entails c ϕ x y           -- ∀ ρ, Sat c ρ ϕ → Tree.Le c (ρ x) (ρ y)
```

A negative certificate consists of a side `θ : Side` and a path
`w : List (Fin n)`. The [Boolean check](DeciNSSE/UpperBound/Decision.lean)
`refutesB c ϕ x y θ w` combines `satB c ϕ` with `UpperBound.sideB c ϕ x y θ w`.
It is exact for semantic unsafety (`refutesB_iff_unsafe`), and every failed
entailment admits such a certificate (`not_entails_iff_refutesB`).

Given a passing path and satisfiability, the [extractors](DeciNSSE/Countermodels.lean)
construct countermodels: `extractRegular_spec` certifies the unfolded
assignment of `extractRegular c ϕ x y θ w : Var k → TreeGraph n`, and under
finite satisfiability `extractFinite_spec` certifies the corresponding finite
assignment (`extractFinite_toTree` shows that its finite trees agree
identically with the unfoldings of `extractRegular`).

The exact transfer theorems are

```lean
theorem entailsReg_iff_entails {n k : ℕ} (c : Fin n → Bool)
    (ϕ : ConstraintSystem n k) (x y : Var k) :
    EntailsReg c ϕ x y ↔ Entails c ϕ x y

theorem entailsFin_iff {n k : ℕ} (c : Fin n → Bool)
    (ϕ : ConstraintSystem n k) (x y : Var k) :
    EntailsFin c ϕ x y ↔ ¬ SatisfiableFin c ϕ ∨ Entails c ϕ x y
```

Both follow from the [bounded characterizations](DeciNSSE/UpperBound/Decision.lean).
For binary products use `productVariance`; for arrows use `arrowVariance`,
whose domain is contravariant and codomain covariant. Both use the same three
procedures.

### API map

`import DeciNSSE` makes all of the following available; `import DeciNSSE.Main`
suffices for the three main procedures. Names are in namespace `DeciNSSE`.
Each decider in the first two rows returns a `Decidable` instance and has a
correctness theorem named by appending `_correct`, of the form of
`decideEntails_correct` and without premises. The solver is correct by
`solve_correct`.

| Interface | Declarations | Scope | Defined in |
| --- | --- | --- | --- |
| Main deciders | `decideEntails`, `decideEntailsReg`, `decideEntailsFin` | All arities, variances, and tree classes. Uses `UpperBound.bound k`. | [Main](DeciNSSE/Main.lean) |
| Arity-one deciders | `Complexity.ArityOne.decideEntails`, `Complexity.ArityOne.decideEntailsReg`, `Complexity.ArityOne.decideEntailsFin` | Arity one only (`c : Fin 1 → Bool`), in all three domains. Only the first possible endpoint per side needs testing. | [Complexity/ArityOne](DeciNSSE/Complexity/ArityOne.lean) |
| Certifying solver | `solve`, `solveWithFuel`, with `solve_correct` and `solveWithFuel_correct` | Every arity and variance; arbitrary trees (and hence regular trees by `entailsReg_iff_entails`). Returns checked evidence and a countermodel. | [Solver](DeciNSSE/Solver.lean) |

The main deciders run the [bounded path search](DeciNSSE/UpperBound.lean).
Both the general and unary deciders are explicit definitions (use `letI` to
select one locally, or pass it directly to `@decide`). For practical queries,
import `DeciNSSE.Solver` alone; neither the solver nor the standalone checker
imports the tiling reduction.

## Proof of the upper bound

For a flat system on `k` variables, a refutation certificate consists of a
**side and a word** (an *unsafe* path in the terminology of Niehren and
Priesnitz). We first test satisfiability with `satB` (arbitrary or regular
trees) or `satFinB` (finite trees); if the system is unsatisfiable, entailment
holds vacuously. Otherwise, a word passes the side test iff some solution
violates the query on that side and word, so searching both sides up to length
`UpperBound.bound k` (including the empty word) decides entailment.

### Testing a path

Assign each variable two opposite signs, reversing the label order at
contravariant steps. Taking `(X, Y) = (x⁺, y⁺)` on the left side and
`(y⁻, x⁻)` on the right, both sides reduce to seeking a word `w` along which
`X` reaches top while `Y` does not. Once a tree reaches a leaf, its signed
label persists along every extension.

At each cut `i` of `w` (with remaining suffix `rᵢ`), propagate `X` and the
opposite of `Y` along the prefix of `w` through the saturated constraints to
obtain two rows `Aᵢ` and `Bᵢ`: variables in `Aᵢ` must reach top along `rᵢ`,
while those in `Bᵢ` must reach at least the constructor label. Let `P(v)`
collect the forced top constants together with all `Aⱼ` whose suffix `rⱼ` is a
prefix of `v` (when `i < j` and `rⱼ` is nonempty, `rⱼ ⪯ rᵢ` says that `rⱼ` is
a *border* of `rᵢ`). A word `w` of length `m` passes iff:

1. **Root:** at the final cut `m`, no sign in `Aₘ` has a constructor upper bound.
2. **Constants and comparisons:** at every cut `i`, `P(rᵢ)` contains no opposite
   of a sign in `Aᵢ ∪ Bᵢ`.

For example, for `x ≤ f(y, y)` with two covariant children, the left side
forces top on `y` along the suffix obtained by dropping the first letter: `00`
fails because `0` is a prefix of `00`, whereas `01` passes because `1` is not
a prefix of `01`.

[Seeds](DeciNSSE/UpperBound/Seeds.lean) shows this compact formulation
equivalent to the individual constant and suffix-comparison tests
(`checks_iff_seeds`). A recursion on word length propagates top demands
backward to parent nodes, and any conflict created during propagation would
already appear one step closer to the root (`Forward.avoids`), establishing
both consistency and exclusion of `Y`. The resulting
[countermodel](DeciNSSE/UpperBound/Countermodel.lean) is
[regular](DeciNSSE/UpperBound/Regular.lean); when the system is finitely
satisfiable, [finite completion](DeciNSSE/UpperBound/Finite.lean) preserves
the witness through depth `m = |w|` and produces finite trees of depth at most
`m + 4*k² + 1`.

### Shortening a witness

Starting from a passing word `w`, extend it one letter at a time while neither
row hits a forced bottom. Beyond `|w|` the first row is empty (by the root
test), so every comparison that still matters already held on `w`. Two cases
arise:

* **Extension stops at a maximal passing word.** Consider a strict prefix chain
  of suffixes (nested borders) starting at the empty suffix. For each step from
  `S` to a longer suffix beginning with `Sa`, appending `a` to the whole word
  would force a bottom; the signed variable responsible at the cut before `S`
  cannot appear in the rows before any longer suffix in the chain, since `Sa`
  would then already force a bottom inside the word. This bounds the
  [height](DeciNSSE/UpperBound/PathCriterion.lean) by `2 * k`. Applying a
  *block encoding* at the final letter `c` (splitting `w = X₀ c X₁ c … Xₕ c` and
  recursing on the block word `[X₁] … [Xₕ]`) drops the height by at least one,
  since any nonempty suffix chain of blocks expands to a chain strictly
  extending `c`. Shortening shared suffixes of the surviving blocks together
  via a reversal trie ([Shortening.lean](DeciNSSE/Shortening.lean)) preserves
  prefix products and lifts every comparison in the shortened word back to the
  original.
* **Extension continues indefinitely.** Two prefix products past `w` agree, and
  repeating the intervening factor yields an *ultimately periodic* infinite
  word of period `p ≤ N`. Keeping the letter immediately before the earliest
  onset of period `p` (if any) and shortening the prefix before it below length
  `N` preserves the mismatch that breaks the period, keeping all distinct
  equal-suffix pairs inside the unchanged periodic tail. Once the upper row
  vanishes (by cut `B = a + Np`), truncating at `B + a + p` ensures every
  relevant comparison covers a full period inside the tail and extends to
  equality of infinite suffixes
  ([Periodic.lean](DeciNSSE/UpperBound/Periodic.lean)), giving length at most
  `N² + 3N`.

Because prefix products are relations on `2 * k` signs, `N ≤ 2^((2*k)^2)`, and
at height `d` the shortening bound is `(2*(N+1))^(d*(d+1)/2)`.
[WitnessBound](DeciNSSE/UpperBound/WitnessBound.lean) unifies both cases into
`2^(8*(k+1)^4)`, and [Decision](DeciNSSE/UpperBound/Decision.lean) derives the
three bounded characterizations and verifies the executable path check. To
replay the upper bound and its dependencies in a fresh kernel, run:

```sh
lake build DeciNSSE.UpperBound
lake env leanchecker --fresh DeciNSSE.UpperBound
```

## Proof of the lower bound

We reduce the NEXPTIME-complete problem **Succinct 3SAT** to
**non-entailment**. A small Boolean circuit describes exponentially many
clauses: given a clause index and a literal position, it outputs the variable
address and the truth bit that makes that literal true.

A counterexample path selects one literal per clause and ends with a single
assignment table `T`. Small deterministic automata check the clause and
address counters, verify each circuit evaluation, and require each clause
lookup to begin with the resulting variable and bit. The
[path test](#testing-a-path) then forces **every lookup to be a suffix of the
same table `T`**.

For example, `T = @01@10` encodes `x₀ = 1` and `x₁ = 0`. A valid lookup for
`x₁ = 0` copies `@10`, whereas a false claim `x₀ = 0` might try `@00@10`.
Because the delimiter `#` terminates each lookup and the table, the path test
aligns the cuts immediately before their longest common suffix `@10#`. Three
shared passive tag variables (one per symbol in `{@, 0, 1}`) turn the preceding
mismatch (`0` vs. `1`) into a conflict of opposite signs. Every false lookup
exposes such a mismatch immediately before its longest common suffix with `T`
(treating the start of `T` as a distinct symbol).

Thus every passing path certifies one true literal per clause under a single
consistent assignment, while any satisfying assignment supplies all required
suffix copies. Compiling the automata and tag checks into flat constraints
takes polynomial time even though the witness path can be exponentially long.

## Complexity and scope of the algorithm

The exported procedures are computable definitions with compiled code: they
implement finite searches backed by explicit bounds (whereas a classical
`Decidable` instance alone would not provide an executable algorithm), while
using classical reasoning only inside the soundness and bound proofs.

The main deciders search by increasing path length starting from the empty
word, establishing decidability and computability; in practice, the
[solver](#lean-solver) typically finds a compact certificate long before the
worst-case bound.

[Complexity.lean](DeciNSSE/Complexity.lean) packages the combinatorial core of
the complexity bounds; complexity classes themselves (such as Turing machines
and polynomial-time verification) are proved on paper rather than formalized.

* **Singly exponential witnesses (coNEXPTIME upper bound).**
  `UpperBound.not_entails_iff_bounded`,
  `UpperBound.not_entailsReg_iff_bounded`, and
  `UpperBound.not_entailsFin_iff_bounded` characterize non-entailment by
  satisfiability in the chosen domain together with a witness word of length
  at most `2 ^ (8 * (k + 1) ^ 4)`. Nondeterministically guessing a side and a
  word of length `m` within this bound, updating the rows iteratively by
  relational image, and checking all suffix comparisons in `O((m + 1)^3)`
  letter operations runs in time polynomial in the input size and `m`.
* **Succinct 3SAT (coNEXPTIME lower bound).** The
  [reduction](#proof-of-the-lower-bound) maps a satisfiable formula to a
  failed entailment and an unsatisfiable formula to a valid entailment, even
  for systems with a finite solution.
  [Succinct.lean](DeciNSSE/LowerBound/Succinct.lean) proves the lookup
  equivalence (`LowerBound.Succinct.sat_iff_certificate`) given the decoded
  literals and local checks; the automata and their compilation into flat
  constraints are proved in [Section 4](paper/sections/lower-bound.tex) for
  products and extended in [Appendix B](paper/sections/app-general.tex).
* **Independent Lean reduction from torus tiling.** For every arity `n ≥ 2`
  and every variance, the torus-tiling reduction produces a finitely
  satisfiable system that entails its query over arbitrary, regular, and
  finite trees iff the torus has no tiling extending the given initial word
  on row zero (`LowerBound.torusSystem_correct`). For `t` tiles, unary
  exponent `p`, and an initial word of length `r` fitting on row zero,
  setting `m = 65536 * (p + 1) ^ 2 * (t ^ 3 + 6) ^ 3 * (r + 1)` gives at most
  `18 * m + 8` variables and `128 * (n + 1) * (m + 1) ^ 2` literals
  (`LowerBound.torusSystem_size`). The initial-word family sets `p = r + 1`
  (`LowerBound.initialWordSystem_correct`, `LowerBound.initialWordSystem_size`).
  Its NEXPTIME-hardness for a fixed domino system is cited from Tobies,
  *Complexity Results and Practical Algorithms for Logics in Knowledge
  Representation* (2001), Corollary 5.14; neither the hardness of torus
  tiling nor the polynomial running time of the reduction is formalized.
  ([LowerBound/Source.lean](DeciNSSE/LowerBound/Source.lean),
  [LowerBound/Reduction.lean](DeciNSSE/LowerBound/Reduction.lean))
* **Arity one.** Every pair of cuts in order forms a suffix comparison, so
  truncating to the first endpoint permitted by the upper row preserves any
  witness; that row takes at most `2^(2*k)` values. The specialized
  [unary procedures](DeciNSSE/Complexity/ArityOne.lean) scan for this first
  endpoint and test at most one word per side (`firstEndpoint_spec`).
* **Long witnesses.** For a covariant constructor of any arity `n ≥ 2` and
  any `k`, the system `Complexity.ExpLowerBound.counterSystem n k` has
  `9 * k + 31` variables, admits a finite solution, fails entailment in every
  domain, and has shortest `refutesB`-accepted witness of length exactly
  `2 * (k + 1) * 2 ^ k`
  (`Complexity.ExpLowerBound.counterSystem_shortest_refutesB`). Every answer
  returned by the Lean solver on it is a refutation of at least that length
  (`Complexity.ExpLowerBound.counterSystem_result`).
  ([Complexity/ExpLowerBound.lean](DeciNSSE/Complexity/ExpLowerBound.lean))

Together, these bounds establish that **non-entailment is NEXPTIME-complete
and entailment is coNEXPTIME-complete** under polynomial-time many-one
reductions for every fixed arity `n ≥ 2` and every variance, over arbitrary,
regular, and finite trees.

The theorem covers a single constructor of any finite arity and variance; it
does not cover signatures with multiple constructors.

## Lean solver

The `nsse` executable answers entailment queries in practice. It searches for
a certificate, checks it with proved checkers, and builds a countermodel for a
negative answer. [Solver.lean](DeciNSSE/Solver.lean) exports

```lean
def solve (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) : Result c ϕ x y

theorem solve_correct :
  (solve c ϕ x y).answer = true ↔ Entails c ϕ x y
```

and `solveWithFuel_correct`, which proves the same equivalence for every search
budget, lookahead window, and countermodel setting.

```sh
lake build nsse nsse-check
.lake/build/bin/nsse examples/periodic.json
.lake/build/bin/nsse examples/modular.json
sh examples/check.sh
```

### Input

A problem is a JSON object:

```json
{"k": 4, "variance": [0, 0], "lits": [["le", 0, 2, 3], ["ge", 1, 2, 3]], "x": 0, "y": 1}
```

* `k`: the number of variables, numbered from 0.
* `variance`: one entry per argument, `0` covariant and `1` contravariant. For
  a covariant constructor, `"arity": n` may be given instead; `"arity": 0`
  selects the nullary constructor. Without either, the constructor is binary
  and covariant.
* `lits`: the flat literals. `["bot", u]` is `u = ⊥`, `["top", u]` is `u = ⊤`,
  `["le", u, a0, …]` is `u ≤ f(a0, …)` and `["ge", u, a0, …]` is
  `f(a0, …) ≤ u`, with one child variable per argument.
* `x`, `y`: the query `x ≤ y` (defaults 0 and 1).

These are the literal forms of `DeciNSSE.ConstraintSystem`; the arrow `a → b`
is `f(a, b)` with variance `[1, 0]`. Other keys are ignored.

### Output and options

Standard output is one JSON object with `answer` (`true` when the constraints
entail the query), `used_fallback`, and a `certificate`:

| `certificate.kind` | Answer | Content |
| --- | --- | --- |
| `unsat` | true | The constraints have no solution. |
| `entailment` | true | A closed cover of each query side, `left` and `right`. |
| `refutation` | false | A side, `"left"` or `"right"`, and a word passing the path test. |
| `complete` | true | No certificate: the fallback decider answered. |

A negative answer also includes a `countermodel`: an array indexed by
variables, where each entry is a graph with a `root` and `nodes` (`["B"]`,
`["T"]`, or `["F", child0, …]`, with indices local to the graph). Its
unfolding satisfies every constraint and violates the query. Elapsed time is
written to standard error; malformed input or invalid arguments exit with
status 2.

Options may appear before or after `problem.json`:

| Option | Meaning |
| --- | --- |
| `--fuel N` | Search budget in turns (default 100000). |
| `--window N` | Maximum lookahead after a cover refinement (default 0). |
| `--no-countermodel` | Do not build the countermodel of a negative answer. |
| `-h`, `--help` | Print usage and options and exit 0. |

### Examples

| File | Answer | What it shows |
| --- | --- | --- |
| `transitivity.json` | entailed | `x ≤ f(a, b)` and `f(a, b) ≤ y` give `x ≤ y` |
| `reverse.json` | not entailed | the same constraints do not give `y ≤ x` |
| `arrow.json` | entailed | transitivity for the arrow, variance `[1, 0]` |
| `mixed-ternary.json` | entailed | transitivity for a ternary constructor, variance `[1, 0, 1]` |
| `infinite-tree.json` | not entailed | `x = f(x, x)` forces the infinite constructor tree |
| `nullary.json` | entailed | arity zero |
| `periodic.json` | entailed | lassos alone cannot prove it; terminal comparisons do |
| `modular.json` | not entailed | 20 variables; the shortest witness is `0^209 1` |
| `deep-context.json` | entailed | 66 variables; a cover of lassos alone would need 2^32 lassos |

`sh examples/check.sh` solves all nine examples (including full regular
countermodel extraction on negative instances), checks the answers, and
verifies each certificate with `nsse-check`. [SolverExamples](Tests/SolverExamples.lean)
also tests forged certificates, nonempty periods, pruning, and zero-fuel fallback.

### How it works

The solver operates directly on signed paths. At each cut it maintains two bit
masks (`A` for top demands and `C = A ∪ B` for all demands), advancing both by
relational image under the precomputed relation for the next letter. A forced
bottom in `C` or an opposite pair across `A` and `C` at the same cut rules out
the entire branch, whereas a constructor upper bound only prevents stopping at
the current cut.

[Search](DeciNSSE/Solver/Search.lean) alternates three strategies on both sides:

1. Breadth-first search explores one representative word per distinct pair of rows.
2. Iterative deepening retains the word and a bit mask of active periods,
   distinguishing paths such as `00` and `01` that share identical final rows.
3. The prover attempts to cover all paths by a finite set of cut histories.
   Whenever a word escapes the cover, it either refutes the query or exposes a
   periodic conflict; the prover adds the corresponding lassos and retries,
   starting at window zero and applying the requested lookahead only after
   refinement.

Every candidate is verified by the
[packed checker](DeciNSSE/Checker/PackedCheck.lean), where `Checker.passes_iff`
and `Checker.checkPathPacked_iff` connect its single prefix scan to the path
criterion. Search and verification share the
[cover transition](DeciNSSE/Certificates/CoverAutomaton.lean), and the checker
recomputes each listed state independently of the search hash sets.

If the search budget expires or a proposed certificate fails validation,
`Solver.fallback` enumerates words by increasing length up to
`UpperBound.bound k`, pruning a prefix only when both sides are blocked and
returning a passing word as soon as one is found. Note that fuel limits search
turns rather than wall-clock time, so the fallback can still run for a long
time or exhaust memory.

Countermodel extraction ([Solver/Graph.lean](DeciNSSE/Solver/Graph.lean),
[Solver/Extraction.lean](DeciNSSE/Solver/Extraction.lean)) compacts the typed
variance transition system directly into `Vector`-backed `TreeGraph`s and
verifies root and edge consistency in linear time, with exact unfolding
equivalence to `extractRegular` (`Solver.extractReachable_unfold`).

### Checking certificates

`nsse-check problem.json certificate.json` verifies a certificate produced by
`nsse` or by another tool; the second file may be either a complete `nsse`
output or a bare certificate. A positive fallback answer (`{"kind":"complete"}`)
carries no separate certificate, whereas a negative fallback answer includes a
checkable refutation. The three checkable certificate forms are:

```json
{"kind":"unsat"}
{"kind":"refutation","side":"left","word":[]}
{"kind":"entailment",
 "left":{"window":0,"lassos":[],"state_witnesses":[[],[0],[1]]},
 "right":{"window":0,"lassos":[],"state_witnesses":[[],[0],[1]]}}
```

The last object illustrates the schema; an actual cover lists the witness words
of a closed covering automaton for the given problem. Success prints `VERIFIED`
to stdout (exit status 0); rejection prints a reason to stderr (exit status 1);
file or usage errors print diagnostics to stderr (exit status 2).

Words are arrays of letters smaller than the arity. A cover specifies a
natural-number `window`, a list `lassos` of objects `{"stem": u, "period": v}`
with nonempty `v`, and a list `state_witnesses` of words from which Lean
recomputes every cover state. Each lasso requires a conflict between the cuts
after `u` and `u ++ v`. The checker verifies initial membership, coverage of
every listed state, and closure under all child positions; at each state, a
witness is ruled out by a local conflict, a constructor upper bound, a pending
suffix comparison, or a completed lasso, while a blocked prefix stays fixed
because no extension can pass.

`Certificates.checkEntailment_sound` and `Certificates.checkRefutation_sound` in
[Certificates.lean](DeciNSSE/Certificates.lean) prove `Entails` or its negation
for the specification checkers; `Certificates.checkEntailment_sound_regular`,
`Certificates.checkEntailment_sound_finite`, and
`Certificates.checkRefutation_sound_regular` give the regular- and finite-tree
statements. A refutation need not refute finite entailment, which can hold
vacuously. `nsse` and `nsse-check` run the packed checkers of
[Checker/PackedCheck.lean](DeciNSSE/Checker/PackedCheck.lean):
`Checker.checkEntailmentPacked_sound` proves `Entails` for an accepted
entailment certificate, and `Checker.checkRefutationPacked_eq_refutesB`
identifies the packed refutation check with `refutesB`.

### What is trusted

The Lean kernel checks the proofs. Running the executables also trusts the
compiled code, including the compiler, the runtime, and JSON parsing and
serialization. `solve_correct`, `solveWithFuel_correct`, and
`Solver.extractReachable_unfold` use only `propext`, `Classical.choice`, and
`Quot.sound` (see [Building and checking](#building-and-checking)).

## Relation to previous work

- The 1996 [TLCA problem](https://tlca.di.unito.it/opltlca/opltlcasu23.html)
  connects subtype entailment with constraint simplification, citing Pottier
  and Trifonov and Smith. Undecidability of the full first-order theory does
  not settle this restricted implication problem.
- Henglein and Rehof studied the complexity of structural entailment and
  established hardness results for non-structural entailment. See
  [Henglein's publications](https://hjemmesider.diku.dk/~henglein/publications.html)
  and the discussion in
  [Niehren and Priesnitz (1999)](https://www.ps.uni-saarland.de/Publications/documents/SubTypeEntailment_99.pdf).
- [Niehren and Priesnitz (1999)](https://www.ps.uni-saarland.de/Publications/documents/SubTypeEntailment_99.pdf)
  proved PSPACE-completeness for the fragment without explicit top and bottom
  in constraints.
- Niehren and Priesnitz characterized non-structural entailment using cap
  expressions, regular languages, and word equations, with a TACS 2001 version
  and a full account in *Information and Computation* (2003). See the
  [published article](https://doi.org/10.1016/S0890-5401(03)00140-8) and
  [author manuscript](https://www.ps.uni-saarland.de/Publications/documents/SubTypeEntailment_02.pdf).
- Schubert's 2021 decidability claim was withdrawn because an error in
  Lemma 5.5 invalidated the subsequent construction; see the
  [withdrawal notice](https://arxiv.org/abs/2109.02458).
- Jiang, Cui, and Oliveira discuss the open entailment problem in the context
  of type inference in
  [Bidirectional Higher-Rank Polymorphism with Intersection and Union Types, §3.1](https://cuichen.cc/assets/popl25/popl25-extended.pdf).
- R. Sato's Lean 4 formalization
  [nsse-lean](https://github.com/ryosu-sato/nsse-lean) (October 2026)
  independently decides entailment for bottom, top, and one constructor of
  arity `d > 0`, covariant or with arbitrary variance, over arbitrary, regular,
  and finite trees, with nested term premises and queries and computable
  countermodels. It re-proves the forward Niehren-Priesnitz cap-automaton
  characterization and decides universality of the resulting restricted cap
  set expressions; for the covariant case it also proves a counted elementary
  bound of seven nested exponentials.
- The [subtype-entailment](https://github.com/mhenglein/subtype-entailment)
  project of F. Henglein, J. Rehof, and M. Henglein (2026) independently
  decides entailment for bottom and binary product without top, with a
  Lean-checked decision theorem over arbitrary and finite trees. Its paper,
  *Subtype entailment for bottom and binary product, with an explicit-top
  extension*, extends the arbitrary-tree result to an explicit top for the
  same product; contravariant arguments, and hence arrows, are not covered.

In our development, the main deciders and the certifying solver share the same
path criterion, countermodel extraction materializes regular graphs via the
spine construction after a refutation, and the automata used for the
independent tiling lower bound are confined strictly to that reduction.

## Building and checking

Install [elan](https://github.com/leanprover/elan), then run:

```sh
lake exe cache get
lake build
```

The package pins Lean and Mathlib to **v4.36.0**. The first command downloads
compiled Mathlib dependencies; the second checks the whole development and
builds the executables `nsse` and `nsse-check`. Build the test suite with
`lake build Tests`.

To inspect the logical dependencies, save the following as `Check.lean` and
run `lake env lean Check.lean`:

```lean
import DeciNSSE

-- Main decision procedures and solver
#print axioms DeciNSSE.decideEntails
#print axioms DeciNSSE.decideEntailsReg
#print axioms DeciNSSE.decideEntailsFin
#print axioms DeciNSSE.decideEntails_correct
#print axioms DeciNSSE.decideEntailsReg_correct
#print axioms DeciNSSE.decideEntailsFin_correct
#print axioms DeciNSSE.decideEntails_eq
#print axioms DeciNSSE.decideEntailsReg_eq
#print axioms DeciNSSE.decideEntailsFin_eq
#print axioms DeciNSSE.solve_correct
#print axioms DeciNSSE.solveWithFuel_correct
#print axioms DeciNSSE.Solver.extractReachable_unfold

-- Singly exponential upper bound
#print axioms DeciNSSE.UpperBound.checks_iff_seeds
#print axioms DeciNSSE.UpperBound.Forward.avoids
#print axioms DeciNSSE.Shortening.shorten
#print axioms DeciNSSE.UpperBound.checkPath_iff
#print axioms DeciNSSE.UpperBound.not_entails_iff_bounded
#print axioms DeciNSSE.UpperBound.not_entailsReg_iff_bounded
#print axioms DeciNSSE.UpperBound.not_entailsFin_iff_bounded
#print axioms DeciNSSE.UpperBound.search_iff
#print axioms DeciNSSE.Checker.passes_iff
#print axioms DeciNSSE.Checker.checkPathPacked_iff
#print axioms DeciNSSE.Checker.checkRefutationPacked_eq_refutesB
#print axioms DeciNSSE.Checker.checkEntailmentPacked_sound

-- Exponential tiling lower bound (coNEXPTIME-hardness)
#print axioms DeciNSSE.LowerBound.unwrapTorus_iff
#print axioms DeciNSSE.LowerBound.checks_iff
#print axioms DeciNSSE.LowerBound.tokenReader_hole_iff
#print axioms DeciNSSE.LowerBound.binary_hole_iff
#print axioms DeciNSSE.LowerBound.tilingReader_hole_iff
#print axioms DeciNSSE.LowerBound.tilingReader_size
#print axioms DeciNSSE.LowerBound.emit_correct
#print axioms DeciNSSE.LowerBound.varianceLift_holes
#print axioms DeciNSSE.LowerBound.tilingSystem_correct
#print axioms DeciNSSE.LowerBound.tilingSystem_size
#print axioms DeciNSSE.LowerBound.torusSystem_correct
#print axioms DeciNSSE.LowerBound.torusSystem_size
#print axioms DeciNSSE.LowerBound.initialWordSystem_correct
#print axioms DeciNSSE.LowerBound.initialWordSystem_size

-- Succinct 3SAT lower bound, assignment-table argument
#print axioms DeciNSSE.LowerBound.Succinct.sat_iff_certificate

-- Arity one and exponential witness lower bound
#print axioms DeciNSSE.Complexity.ArityOne.firstEndpoint_spec
#print axioms DeciNSSE.Complexity.ArityOne.decideEntails_correct
#print axioms DeciNSSE.Complexity.ExpLowerBound.counterSystem_shortest_refutesB
#print axioms DeciNSSE.Complexity.ExpLowerBound.counterSystem_result
```

These declarations use only the standard axioms `propext`, `Classical.choice`,
and `Quot.sound`. Lean's kernel checks their proof terms; execution of compiled
procedures also relies on the compiler.

## Repository layout

The table lists namespaces relative to `DeciNSSE`. The core decision
proof starts in `Main`, and the executable search starts in `Solver`.

| Module | Namespace | Purpose |
| --- | --- | --- |
| [Data](DeciNSSE/Data): Words, Delimited, Saturation, Periodic | top level, `Words`, `Saturation` | Word operations, marker alignment, finite-set saturation, and ultimately periodic streams |
| [Shortening](DeciNSSE/Shortening.lean) and [Shortening/](DeciNSSE/Shortening) | `Shortening` | Suffix dictionaries, prefix products, and the induction on suffix height |
| [UpperBound](DeciNSSE/UpperBound.lean) and [UpperBound/](DeciNSSE/UpperBound) | `UpperBound` | Path criterion, countermodels, witness bound, and bounded search |
| [Semantics](DeciNSSE/Semantics): Label, Tree, Finite, Regular, Order, Normalization, Safety, Characterization | top level, `Label`, `Tree`, `FiniteTree`, `TreeGraph`, `Safety`, `Characterization` | Labels, trees, finite terms, regular graphs, variance order, normalization, safety witnesses, and fixed-point/domain characterizations |
| [Constraints](DeciNSSE/Constraints): Basic, Closure, PathBounds, Signed, SignDuality, Signs, Safety, RankedExtension, Expressibility | top level, `Covariant`, `Closure`, `PathBounds`, `SignDuality`, `Signs`, `Ranked`, `Characterization` | Flat syntax, satisfaction, entailment, closure, path bounds, signed translation, sign duality, ranked extensions, and flat expressibility |
| [Satisfiability](DeciNSSE/Satisfiability): LeastShape, BoundSets, ShapeGraph, Cycle, Finite, Decide, VarianceShape, Variance | top level, `PathDecision`, `FiniteSat`, `SignDuality` | Least shapes, bound sets, shape and variance graphs, label/cycle clashes, and finite/arbitrary satisfiability tests |
| [Spine](DeciNSSE/Spine): Syntax, Witness | `Spine` | Extend a solution along a witness path for graph extraction |
| [Transfer](DeciNSSE/Transfer): Regular, Finite | `RegularTransfer`, `FiniteTransfer` | Graph construction and finite truncation for executable countermodels |
| [LowerBound](DeciNSSE/LowerBound): Source, Events, [Stopping/](DeciNSSE/LowerBound/Stopping), [Encoding/](DeciNSSE/LowerBound/Encoding), [Reader/](DeciNSSE/LowerBound/Reader), [Emitter/](DeciNSSE/LowerBound/Emitter), Reduction, Succinct | `LowerBound`, `LowerBound.Emitter`, `LowerBound.Controller`, `LowerBound.Succinct` | Torus and square tilings, stopping tables and fixed-width codes, packet/grid encoding, tiling reader, emitter, variance lift, tiling reduction, and Succinct 3SAT lookups |
| [Complexity](DeciNSSE/Complexity.lean) and [Complexity/](DeciNSSE/Complexity): ArityOne, ExpLowerBound | `Complexity.ArityOne`, `Complexity.ExpLowerBound` | Arity-one deciders and exponentially long counterexample witness family |
| [Instances](DeciNSSE/Instances.lean) | top level | Product and arrow variance maps |
| [Main](DeciNSSE/Main.lean) | top level | The three main decision procedures (`decideEntails`, `decideEntailsReg`, `decideEntailsFin`) |
| [Countermodels](DeciNSSE/Countermodels.lean) | top level | Computable regular and finite countermodels |
| [Certificates](DeciNSSE/Certificates.lean) and [Certificates/CoverAutomaton](DeciNSSE/Certificates/CoverAutomaton.lean) | `Certificates` | Certificate formats, covering automata with lassos, specification checkers, and soundness proofs |
| [Checker](DeciNSSE/Checker): BitSet, Closure, Rows, Path, PackedCheck | `Checker`, `Checker.BitSet` | Packed closure, signed relation images, cut comparisons, and verified checkers |
| [Solver](DeciNSSE/Solver.lean) and [Solver/](DeciNSSE/Solver): Search, Graph, Extraction | top level, `Solver`, `Solver.Search`, `Solver.Graph` | Certifying solver, search heuristics, typed-state graph compaction, and reachable regular countermodel extraction |
| [CLI](DeciNSSE/CLI): Json, CheckMain, SolveMain | `CLI.Json`, `CLI.CheckMain`, `CLI.SolveMain` | JSON serialization/parsing and the `nsse-check` and `nsse` executables |
| [Tests](Tests.lean) and [Tests/](Tests): PathExamples, ShorteningExamples, SolverExamples, TilingExamples, RejectionExamples, UnaryExamples | `UpperBound.Examples`, `Shortening.Examples`, `Solver.Examples`, `LowerBound.Examples`, `Complexity.ExpLowerBound.Rejection`, `Complexity.ArityOne` | Checks for path certificates, shortening, tiling, rejection systems, and arity one |

The root module `DeciNSSE.lean` imports the proof library and the solver. Every
module under `DeciNSSE/` is reachable from `import DeciNSSE` except the CLI
front ends under `DeciNSSE/CLI/`, which Lake's executable targets `nsse-check`
and `nsse` build. The folder [examples](examples) holds the solver examples and
`check.sh`. The folder [paper](paper) holds the LaTeX sources of the paper and the
compiled [main.pdf](paper/main.pdf). Run `make -C paper` to build all three
PDFs: [main.pdf](paper/main.pdf) and the standalone
[upper-bound](output/pdf/upper-bound.pdf) and
[lower-bound](output/pdf/lower-bound.pdf) notes (or build a single note with
`make -C paper upper` or `make -C paper lower`).

## License

Apache License 2.0
