# Decidability of non-structural subtype entailment

**Non-structural subtype entailment is decidable for bottom, top, and one
constructor of arbitrary finite arity and arbitrary variance in each argument.**
This repository provides a self-contained formalization in
[Lean 4](https://lean-lang.org/) with
[Mathlib](https://github.com/leanprover-community/mathlib4), together with
computable decision procedures over **arbitrary, regular, and finite trees,
including arity zero**.

The paper [*Non-Structural Subtype Entailment Is Decidable and coNEXPTIME-Complete*](paper/main.pdf)
presents the proof and complexity bounds in full; its LaTeX sources are in
[paper](paper).

The input specifies an arity `n`, a variance map `c : Fin n → Bool`, a finite
constraint system, and a queried variable inequality. Here `false` means
covariant and `true` means contravariant. Binary covariant products and arrows
are named special cases in [Instances.lean](DeciNSSE/Instances.lean).

Entailment asks whether the queried inequality holds in every solution, a
problem motivated by constraint simplification in type inference.
[Problem 16 of the TLCA open problem list](https://tlca.di.unito.it/opltlca/opltlcasu23.html)
asks whether entailment is decidable for bottom, top, and one binary
constructor without fixing the constructor's variance. Our theorem covers every
finite arity, every variance, and all three tree domains, settling that
question under each reading. The proof works directly over paths in `Fin n` and
establishes a singly exponential hole-length bound in the number of variables
(yielding coNEXPTIME-completeness for every arity `n ≥ 2` and every variance,
together with the cited torus-tiling lower bound). Although the resulting
exhaustive searches establish decidability in principle, their worst-case
bounds are far too large for practical type inference. The
[Lean solver](#lean-solver) `nsse` instead searches for compact certificates
and verifies them with proved checkers, ensuring that every answer it prints is
sound.

## Contents

- [The problem](#the-problem)
  - [Why entailment matters](#why-entailment-matters)
  - [Trees and non-structural subtyping](#trees-and-non-structural-subtyping)
  - [Constraints, solutions, and the decision question](#constraints-solutions-and-the-decision-question)
  - [Which trees are allowed as solutions?](#which-trees-are-allowed-as-solutions)
- [Formal statements and decision procedures](#formal-statements-and-decision-procedures)
  - [API map](#api-map)
- [Proof overview](#proof-overview)
  - [1. Normalize variance and translate to signed variables](#1-normalize-variance-and-translate-to-signed-variables)
  - [2. Recover variance models by the variance shape](#2-recover-variance-models-by-the-variance-shape)
  - [3. Express unsafety by a finite spine extension](#3-express-unsafety-by-a-finite-spine-extension)
  - [4. Classify clashes as four kinds of events](#4-classify-clashes-as-four-kinds-of-events)
  - [5. Read the events with a finite label reader](#5-read-the-events-with-a-finite-label-reader)
  - [6. Bound holes to singly exponential length](#6-bound-holes-to-singly-exponential-length)
  - [7. Transfer to regular and finite trees](#7-transfer-to-regular-and-finite-trees)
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

**Satisfiability** asks whether at least one solution exists. **Entailment**
asks whether every solution satisfies a proposed inequality. Finding a single
solution does not by itself settle entailment.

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
The queried inequality `x ≤ y` is not an additional primitive literal.
Nested type expressions reduce to this flat form by naming each compound
subterm with a fresh variable; this standard preprocessing is not part of the
formal development.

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

The other two have the same arguments. None requires satisfiability, positive
arity, or an inhabited path alphabet. Each has a correctness lemma; for example,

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

Countermodels can be computed from a supplied side `θ : Side` and word
`w : List (Fin n)`. By `extractRegular_spec`, the assignment
`extractRegular c ϕ x y θ w : Var k → TreeGraph n` satisfies `ϕ` and refutes
`x ≤ y` whenever `satB c ϕ = true` and `w` is a hole of the side reader
`LabelReader.side c ϕ x y θ` (written `LabelReader.SideHole c ϕ x y θ w`). The
Boolean check `refutesB c ϕ x y θ w` combines both conditions;
`refutesB_correct` proves non-entailment, and `not_entails_iff_refutesB` states
that every non-entailment admits such a certificate. Under `SatisfiableFin c ϕ`,
`extractFinite c ϕ x y θ w : Var k → FiniteTree n` produces a finite
countermodel, proved by `extractFinite_spec` (from a hole) and
`extractFinite_of_unsafe` (from an unsafe word). Both extractors are computable,
with `extractFinite` truncating the regular unfolding at the proved depth bound.
See [Countermodels.lean](DeciNSSE/Countermodels.lean).

The exact transfer theorems are

```lean
theorem entailsReg_iff_entails {n k : ℕ} (c : Fin n → Bool)
    (ϕ : ConstraintSystem n k) (x y : Var k) :
    EntailsReg c ϕ x y ↔ Entails c ϕ x y

theorem entailsFin_iff {n k : ℕ} (c : Fin n → Bool)
    (ϕ : ConstraintSystem n k) (x y : Var k) :
    EntailsFin c ϕ x y ↔ ¬ SatisfiableFin c ϕ ∨ Entails c ϕ x y
```

See [Main.lean](DeciNSSE/Main.lean),
[Transfer/Regular.lean](DeciNSSE/Transfer/Regular.lean), and
[Transfer/Finite.lean](DeciNSSE/Transfer/Finite.lean).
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
| Main deciders | `decideEntails`, `decideEntailsReg`, `decideEntailsFin` | Every arity and variance; arbitrary, regular, and finite trees. Side-hole search up to the singly exponential bound `UpperBound.sideBound k`. | [Main](DeciNSSE/Main.lean) |
| Arity-one deciders | `Complexity.ArityOne.decideEntails`, `Complexity.ArityOne.decideEntailsReg`, `Complexity.ArityOne.decideEntailsFin` | Arity one only (`c : Fin 1 → Bool`), in all three domains. Hole search below the reader state count. | [Complexity/ArityOne](DeciNSSE/Complexity/ArityOne.lean) |
| Certifying solver | `solve`, `solveWithFuel`, with `solve_correct` and `solveWithFuel_correct` | Every arity and variance; arbitrary trees (and hence regular trees by `entailsReg_iff_entails`). Returns checked evidence and a countermodel. | [Solver](DeciNSSE/Solver.lean) |

The six deciders in the first two rows are instantiated via
`LabelReader.decideEntailsWith`, `LabelReader.decideEntailsRegWith`, and
`LabelReader.decideEntailsFinWith` in
[Reader/Decision.lean](DeciNSSE/Reader/Decision.lean), parameterized by a
decider for `LabelReader.SideHole` on each side. The main deciders use
`UpperBound.decideSideHoles`, whose Boolean search `UpperBound.sideSearch`
checks the empty word, handles arity zero, and otherwise enumerates words up to
`UpperBound.sideBound k`. The arity-one search `Complexity.ArityOne.decideSideHoles`
receives the side-reader state count `2 * 4^(2*k)` directly (`LabelReader.card_state`).
Because both decider families target the same propositions, they are declared
as `@[instance_reducible] def` rather than global instances; install one locally
with `letI` or pass it explicitly to `@decide`.

## Proof overview

The proof reduces countermodel existence to finding a finite word called a
*hole* of one of two finite side readers, and then bounds the length of a
shortest hole witness. All reductions, bounds, and transfer arguments are
proved in Lean.

### 1. Normalize variance and translate to signed variables

Normalization exchanges bottom and top according to path polarity while leaving
tree domains unchanged. Each variable receives positive and negative copies,
turning the system into a covariant constraint system on `2*k` variables.
A valuation solves the original variance system exactly when its two
normalizations solve the signed translation (`sat_iff_signed`).
See [Constraints/Signed.lean](DeciNSSE/Constraints/Signed.lean).

### 2. Recover variance models by the variance shape

The least-shape solution of a clash-free covariant system places a constructor
node only where both a lower and an upper constructor bound require one.
Because the signed translation is closed under sign duality (which reverses
each literal, exchanges `⊥` and `⊤`, and flips variable signs), the least
shapes of the two copies `u⁺` and `u⁻` share the same constructor positions
(`SignDuality.leastShape_flip_f`). The *variance shape* of `u` reads, at each
path, the label of the least shape of the copy matching the path's polarity
(`varianceShape`). Without a label clash in the signed translation, this
valuation solves the original variance system (`varianceShape_sat`). A system
is therefore satisfiable iff its signed translation has no label clash
(`satisfiable_iff_signed_not_labelClash`).
See [Satisfiability/LeastShape.lean](DeciNSSE/Satisfiability/LeastShape.lean)
and [Satisfiability/VarianceShape.lean](DeciNSSE/Satisfiability/VarianceShape.lean).

### 3. Express unsafety by a finite spine extension

Closure derives variable inequalities by reflexivity, transitivity, and
constructor decomposition. Upper and lower path judgments capture the bounds
propagated along a tree path. A label clash is precisely the obstruction to a
covariant solution; in its absence, the least shape is a solution.

After variance normalization, an unsafe word is a *top-prefix witness* of a
query of the signed translation: a solution whose normalization reaches `⊤`
from the first root along some prefix of the word without reaching `⊤` from the
second root (`Spine.unsafe_iff_witness`). The *two-spine extension*
(`Spine.twoSpineExtension`) enforces this with two spines of fresh variables,
one from each root. Position `j` of a spine is bounded by a constructor whose
child at letter `w[j]` is position `j + 1` and whose remaining children are a
bottom or top filler chosen by variance. The bound is a lower or upper bound
according to the root's sign shifted by the polarity of the prefix read so far.
The first spine ends in a polarized `⊤` equation, and the second in a polarized
constructor bound.

The signed translation of the two-spine extension is the *four-spine extension*
(`Spine.fourSpineExtension`, `Spine.mem_extension`): for the query `(x⁺, y⁺)`, a
lower spine from `x⁺` ending in `⊤`, a lower spine from `y⁻` ending in a
constructor lower bound, and their sign duals, upper spines from `x⁻` and `y⁺`.
As a signed translation, it is closed under sign duality and sign coherent:
each child carries its parent's sign shifted by its variance. A word is unsafe
iff the two-spine extension is satisfiable, that is, iff the four-spine
extension has no label clash (`Spine.witness_iff_not_labelClash`,
`Spine.unsafe_iff_not_labelClash`): any solution restricts to a witness,
and any witness extends along the traces of its roots. Fresh lower positions
are sources and their sign duals are sinks, so ranks strictly increase along
new nonempty paths. At cut zero the roots are original variables and may
coincide; the closure formulas handle this case without assuming distinctness.
See [Spine/Syntax.lean](DeciNSSE/Spine/Syntax.lean),
[Spine/Closure.lean](DeciNSSE/Spine/Closure.lean), and
[Spine/Witness.lean](DeciNSSE/Spine/Witness.lean).

### 4. Classify clashes as four kinds of events

Clashes of the extension are precisely inherited clashes together with
readiness, child, cross, and self events. The spine from `y⁻` introduces no new
event: by sign duality, its clashes are readiness or cross admissions.
Readiness is checked at every cut. The child test is letter-free and applies at
the terminal cut, even over an empty alphabet. Cross and self events govern
repeated suffixes, with self-admission covering both orientations of the
sign-flipped labels.

After variance normalization, an order failure has two sides: at a prefix of
some word, either `x` reaches `⊤` while `y` does not (left / top-prefix side),
or `y` reaches `⊥` while `x` does not (right / bottom-prefix side). The events
are defined once for a query of the signed translation. The left side evaluates
`(x⁺, y⁺)`. Because a variance solution takes dual values at the two signed
copies of each variable, the right side evaluates `(y⁻, x⁻)` on the same signed
system (`Spine.sideQuery`).

For a satisfiable original system, an unsafe word is precisely a word free of
events (`Spine.unsafe_iff_not_occurs`). Satisfiability rules out inherited
clashes and is required for this model-existence equivalence.
See [Spine/Events.lean](DeciNSSE/Spine/Events.lean) and
[Spine/Clash.lean](DeciNSSE/Spine/Clash.lean).

### 5. Read the events with a finite label reader

A reader state stores upper and lower label sets together with a Boolean latch
for earlier readiness. The label sets track the upper and lower bounds of the
query roots along the prefix read so far and update letter by letter
([Satisfiability/BoundSets.lean](DeciNSSE/Satisfiability/BoundSets.lean)).
Current readiness and the child condition complete the acceptance test. For `m`
variables there are `2 * 4^m` states, so the signed system uses
`N = 2 * 4^(2*k)` states (`LabelReader.card_state`). One reader serves both
sides, started at each side's query (`LabelReader.side`).

A comparison (`IsComparison`) consists of cuts `s < e ≤ |w|` such that
`w.drop e` is a prefix of `w.drop s`; it is admitted when the reader states at
those cuts satisfy the cross or self relation. A *hole* (`Reader.IsHole`) ends
in a rejected state and admits no comparison, terminal comparisons included.
Under satisfiability, `LabelReader.hole_iff_unsafe` gives the exact semantic
bridge.

The label reader satisfies `Reader.RejectedPath` (`LabelReader.instRejectedPath`):
rejection persists between rejected prefixes, and every admitted comparison ends
at or before the first rejected cut `J`, confining admitted endpoints to the
cone `s < e ≤ J`. This holds because at a rejected cut no upper bound has a
constructor child, so the upper set becomes empty one letter later and stays
empty thereafter, whereas both admission relations require a nonempty upper set
at the second cut. See [Reader/LabelReader.lean](DeciNSSE/Reader/LabelReader.lean),
[Reader/RejectedPath.lean](DeciNSSE/Reader/RejectedPath.lean), and
[Reader/Bridge.lean](DeciNSSE/Reader/Bridge.lean).

### 6. Bound holes to singly exponential length

For any reader with the rejected-path property, `UpperBound.hole_dichotomy`
establishes a dichotomy: a reader has a hole iff either it has an eventually
periodic infinite word `UpperBound.OmegaHole` whose preperiod and period are
each at most `N` (from which `UpperBound.short_hole_of_omega` extracts a finite
hole of length at most `N^2 + 3*N`), or it has a finite hole ending at a dead
end (`UpperBound.DeadEnd`, a rejected state with no rejected one-letter
continuation).

For a dead-end hole of a label reader on `m` variables, the canonical block
hierarchy (`Hierarchy.blockHierarchy`, repeatedly splitting a word at its last
letter) has depth at most `2 * m + 1` (`UpperBound.reader_deadEnd_depth`),
giving depth at most `4 * k + 1` on the signed system
(`UpperBound.depth_le_of_deadEnd`).

Each word acts on reader states by its transition function. For a label reader
on `m` variables, at most `labelActions m = 2 ^ (3 * m^2 + 2 * m)` distinct
state transformations occur (`UpperBound.reader_actionBound`), and lifting to
level `j` of the derived transition-reader hierarchy multiplies the action bound
by at most `(N + j) ^ j` (`UpperBound.derivedReader_actionBound`). Within each
level, simultaneous suffix-trie block compression (`UpperBound.exists_shortening`)
replaces every block by an equivalent shortened block while preserving all
transitions, admissions, and suffix comparisons, multiplying the level dictionary
and block-length allowance by at most `1 + 2 * K` per level. Descending from the
unary top yields `UpperBound.exists_short_hole` with length bound
`UpperBound.descentBound`.

Combining the dead-end descent bound and the periodic `OmegaHole` bound gives
the uniform singly exponential bound `UpperBound.sideBound k = 2 ^ (512 * (k + 1) ^ 4)`,
independently of arity and variance (`UpperBound.sideHole_iff_bounded`).
See [Reader/Hierarchy](DeciNSSE/Reader/Hierarchy) and
[UpperBound](DeciNSSE/UpperBound).

### 7. Transfer to regular and finite trees

The least-shape label at a path depends only on the sets of lower and upper
bounds at that path, and both sets update letter by letter. Pairs of such sets
form the states of a finite graph whose unfolding is the least shape
(`shapeGraph`). Pairing the graphs of the two copies `u⁺` and `u⁻` with a
polarity bit yields a finite graph for the variance shape (`varianceGraph`).
For an unsafe word, the variance shape of the two-spine extension is therefore
regular, and its restriction to the original variables is a regular
countermodel at the same word (`RegularTransfer.countermodel_spec`). Hence
regular-tree entailment coincides with unrestricted entailment.
See [Satisfiability/ShapeGraph.lean](DeciNSSE/Satisfiability/ShapeGraph.lean)
and [Transfer/Regular.lean](DeciNSSE/Transfer/Regular.lean).

Finite satisfiability additionally rules out cycle clashes, which are detected
by reachability in a finite graph on variable pairs. Without cycle clashes, the
least-shape solution has bounded depth, and hence so does the variance shape,
which is therefore a finite solution. The same argument transfers countermodels:
because the spine extension is ranked, no nonempty cycle can pass through its
sources or sinks, so the extension introduces no cycle clash. Whenever the
original system has a finite solution, the regular countermodel of an unsafe
word therefore has bounded depth, and truncating it at that bound yields a
finite countermodel (`FiniteTransfer.countermodel_spec`).

The finite-tree procedure first tests finite satisfiability: if it fails,
entailment holds vacuously; otherwise unrestricted entailment gives the answer.
All arities share this construction. See [Transfer](DeciNSSE/Transfer) and
[Satisfiability/Variance.lean](DeciNSSE/Satisfiability/Variance.lean).

## Complexity and scope of the algorithm

The exported procedures are computable definitions with compiled code. They
implement finite searches justified by explicit bounds; a classical choice of
a `Decidable` instance alone would not supply an executable algorithm.
Classical reasoning is used in the proofs of the bounds and correctness.

The exhaustive hole searches of the main deciders enumerate words up to
`UpperBound.sideBound k = 2 ^ (512 * (k + 1) ^ 4)`. These universal searches
remain impractical for type inference; the [Lean solver](#lean-solver) invokes
them only as a fallback.

[Complexity.lean](DeciNSSE/Complexity.lean) collects the combinatorial content
of the complexity bounds; the complexity classes themselves (such as Turing
machines and polynomial-time verification) are not formalized.

* **Singly exponential witnesses (coNEXPTIME upper bound).** Every side reader
  with a hole has one of length at most `2 ^ (512 * (k + 1) ^ 4)`, independently
  of arity and variance (`UpperBound.sideHole_iff_bounded`), where `k` is the
  variable count of `ConstraintSystem n k` (at most the input size).
  `UpperBound.not_entails_iff_bounded`, `UpperBound.not_entailsReg_iff_bounded`,
  and `UpperBound.not_entailsFin_iff_bounded` characterize non-entailment by
  satisfiability and a bounded hole on some side (with finite satisfiability
  in the finite-tree case). In a nondeterministic algorithm, after testing
  satisfiability, one guesses a side and a witness word within this bound;
  verifying its reader run and suffix comparisons takes polynomial time in the
  input and witness lengths, placing non-entailment in NEXPTIME.
  [UpperBound/SideBound.lean](DeciNSSE/UpperBound/SideBound.lean)
* **Exponential tiling (coNEXPTIME lower bound).** For every arity `n ≥ 2` and
  every variance, the reduction from torus tiling produces a finitely
  satisfiable system. When the initial word fits on row zero, the system entails
  its query over arbitrary, regular, and finite trees iff the torus has no tiling
  extending that word (`LowerBound.torusSystem_correct`). For `t` tiles, unary
  exponent `p`, and a word of length `r` fitting row zero, setting
  `m = 65536 * (p + 1) ^ 2 * (t ^ 3 + 6) ^ 3 * (r + 1)` yields at most
  `18 * m + 8` variables and `128 * (n + 1) * (m + 1) ^ 2` literals
  (`LowerBound.torusSystem_size`). The initial-word family takes `p = r + 1`
  (`LowerBound.initialWordSystem_correct`, `LowerBound.initialWordSystem_size`).
  Its NEXPTIME-hardness for a fixed domino system is cited from Tobies,
  *Complexity Results and Practical Algorithms for Logics in Knowledge
  Representation* (2001), Corollary 5.14. Neither the hardness of the torus
  problem nor the polynomial running time of the reduction is formalized.
  [LowerBound/Source.lean](DeciNSSE/LowerBound/Source.lean),
  [LowerBound/Reduction.lean](DeciNSSE/LowerBound/Reduction.lean)
* **Arity one.** A reader over a one-letter alphabet with a hole has one of
  length at most `N - 1` (`Complexity.ArityOne.exists_hole_length_le`).
  `Complexity.ArityOne.decideEntails` and its regular- and finite-tree variants
  follow the run to the first rejected cut, which lies below `N`, and test that
  single word (`Complexity.ArityOne.hole_iff_firstRejectedCut`).
  [Complexity/ArityOne.lean](DeciNSSE/Complexity/ArityOne.lean)
* **Long witnesses.** For a covariant constructor of any arity `n ≥ 2` and any `k`,
  the system `Complexity.ExpLowerBound.counterSystem n k` has `9 * k + 31`
  variables, a finite solution, and no entailment in any domain, and its shortest
  counterexample word has length exactly `2 * (k + 1) * 2 ^ k`, both among
  side-reader holes (`Complexity.ExpLowerBound.counterSystem_shortest_hole`)
  and among words accepted by `refutesB`
  (`Complexity.ExpLowerBound.counterSystem_shortest_refutesB`). Every answer of
  the Lean solver on it is a refutation at least that long
  (`Complexity.ExpLowerBound.counterSystem_result`).
  [Complexity/ExpLowerBound.lean](DeciNSSE/Complexity/ExpLowerBound.lean)

Together with the cited torus-tiling hardness theorem and these running-time
arguments, **non-entailment is NEXPTIME-complete and entailment is
coNEXPTIME-complete** under polynomial-time many-one reductions for every arity
`n ≥ 2` and every variance, in each of the arbitrary, regular, and finite tree
domains.

The theorem covers one constructor with any finite arity and any variance map.
It does not cover arbitrary signatures with multiple constructors.

## Lean solver

The `nsse` executable answers entailment queries in practice. It searches for
a certificate, checks it with proved checkers, and builds a countermodel for a
negative answer. [Solver.lean](DeciNSSE/Solver.lean) exports

```lean
def solve (c : Fin n → Bool) (ϕ : ConstraintSystem n k) (x y : Var k) : Result c ϕ x y

theorem solve_correct :
  (solve c ϕ x y).answer = true ↔ Entails c ϕ x y
```

and `solveWithFuel_correct`, the same statement for every search budget,
terminal window, and countermodel setting.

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
| `refutation` | false | A side, `"left"` or `"right"`, and a word that is a hole of that side's reader. |
| `complete` | true | No certificate: the fallback decider answered. |

A negative answer also has a `countermodel`: an array indexed by variables,
each entry a graph with a `root` and `nodes`. Nodes are `["B"]`, `["T"]`, or
`["F", child0, …]`, with indices local to the graph. Its unfolding satisfies
every constraint and violates the query. Elapsed time is written to standard
error; malformed input or invalid arguments exit with status 2.

Options may appear before or after `problem.json`:

| Option | Meaning |
| --- | --- |
| `--fuel N` | Search budget in turns (default 100000). |
| `--window N` | Lookahead window beyond terminal comparisons in entailment covers (default 0). |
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
| `modular.json` | not entailed | 20 variables; the shortest hole is `0^209 1` |
| `deep-context.json` | entailed | 66 variables; a cover of lassos alone would need 2^32 lassos |

`sh examples/check.sh` solves all nine examples (including full regular
countermodel extraction on negative instances), checks the answers, and
verifies each certificate with `nsse-check`. Every example finishes in under a
second — including building the 20-variable, 4,045-node regular countermodel
for `modular.json` (~0.9 s; ~35 ms with `--no-countermodel`).

### How it works

A breadth-first state search (`StateBFS`), an iterative-deepening `Refuter`,
and a breadth-first covering-automaton `Prover` take turns on both query sides.
The prover explores the cover automaton combining the reader with periodic
lasso and terminal-comparison trackers, adding all admitted comparisons of its
shortest uncovered word as lassos. Active-period masks track suffix comparisons.
The search uses arrays, bit masks, and hash sets and requires no correctness
proof: only a certificate accepted by the checkers yields an answer. If the
search exhausts its fuel or a candidate is rejected, `decideEntails` supplies
the answer and `used_fallback` is `true`; this fallback enumerates words up to
the singly exponential length bound and can be impractically slow. Fuel bounds
the search turns, not total running time.

The verified packed checkers in [Checker](DeciNSSE/Checker) use sparse 64-bit
word-scanning `BitVec` images, pre-bucketed closure tables, shared transition
matrices, constant-time `BitVec.rotateLeft` admission tests, and single-pass
prefix state scans. Refinement lemmas connect them directly to the finite-set
closure and label reader of the proof, with no `@[csimp]` compiler overrides.
Countermodel extraction ([Solver/Graph.lean](DeciNSSE/Solver/Graph.lean),
[Solver/Extraction.lean](DeciNSSE/Solver/Extraction.lean)) compacts the typed
variance transition system directly into `Vector`-backed `TreeGraph`s and
verifies root and edge consistency in linear time, with exact unfolding
equivalence to `extractRegular` (`Solver.extractReachable_unfold`).

### Checking certificates

`nsse-check problem.json certificate.json` checks a certificate produced by
`nsse` or by another tool. The second file is either a complete `nsse` result
or a bare certificate. A fallback result carries no certificate
(`{"kind":"complete"}`), so `nsse-check` has nothing to verify for it:

```json
{"kind":"unsat"}
{"kind":"refutation","side":"left","word":[]}
{"kind":"entailment",
 "left":{"window":0,"lassos":[],"state_witnesses":[[],[0],[1]]},
 "right":{"window":0,"lassos":[],"state_witnesses":[[],[0],[1]]}}
```

The last object illustrates the schema; a real cover lists the witness words of
a closed covering automaton for the particular problem. Success prints
`VERIFIED` to stdout and exits with status 0; rejection prints a reason to
stderr and exits with status 1; file or usage errors print diagnostics to
stderr and exit with status 2.

Words are arrays of letters smaller than the arity. A cover has a
natural-number `window`, a list `lassos` of objects `{"stem": u, "period": v}`
with nonempty `v`, and a list `state_witnesses` of words. Lean computes every
cover state from its witness word. It checks that each lasso is admitted from
the reader state after `u` to the state after `u ++ v`, that the initial cover
state is listed, that every listed state is covered, and that all its letter
successors are listed. A covered state accepts, holds a pending suffix
comparison, or has a wrapped lasso position, and each of these excludes a hole,
so finite closure covers all words. A refutation also checks that the system is
satisfiable, and an `unsat` certificate that it is not.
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

The present proof is self-contained in Lean and Mathlib. It establishes the
semantic bridge directly through signed constraints, spine clashes, and the
label reader, then proves the combinatorial hole bounds. It relies on neither
direction of the published automata characterization, nor a binary encoding of
paths, nor the withdrawn argument. The backend bounds are proved theorems, not
external axioms; the hole-length bound is singly exponential for every variance
and also covers arity zero.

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
#print axioms DeciNSSE.UpperBound.hole_dichotomy
#print axioms DeciNSSE.UpperBound.short_hole_of_omega
#print axioms DeciNSSE.UpperBound.depth_le_of_deadEnd
#print axioms DeciNSSE.UpperBound.side_actionBound
#print axioms DeciNSSE.UpperBound.derivedReader_actionBound
#print axioms DeciNSSE.UpperBound.exists_shortening
#print axioms DeciNSSE.UpperBound.exists_short_hole
#print axioms DeciNSSE.UpperBound.short_deadEnd_sideHole
#print axioms DeciNSSE.UpperBound.sideHole_iff_bounded
#print axioms DeciNSSE.UpperBound.sideSearch_correct
#print axioms DeciNSSE.UpperBound.not_entails_iff_bounded
#print axioms DeciNSSE.UpperBound.not_entailsReg_iff_bounded
#print axioms DeciNSSE.UpperBound.not_entailsFin_iff_bounded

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

-- Arity one and exponential witness lower bound
#print axioms DeciNSSE.Complexity.ArityOne.exists_hole_length_le
#print axioms DeciNSSE.Complexity.ArityOne.decideEntails_correct
#print axioms DeciNSSE.Complexity.ExpLowerBound.counterSystem_shortest_hole
#print axioms DeciNSSE.Complexity.ExpLowerBound.counterSystem_shortest_refutesB
#print axioms DeciNSSE.Complexity.ExpLowerBound.counterSystem_result
```

These declarations use only the standard axioms `propext`, `Classical.choice`,
and `Quot.sound`. Lean's kernel checks their proof terms; execution of compiled
procedures also relies on the compiler.

## Repository layout

The library comprises 94 Lean files (`DeciNSSE.lean` and 93 files under
`DeciNSSE/`), totaling 19,661 lines including comments, docstrings, and the CLI
modules, plus `Tests.lean` and 4 test modules in `Tests/` (323 lines). The
directory import graph is a DAG with zero mutual directory cycles. Namespaces
are relative to `DeciNSSE`: "top level" means `DeciNSSE` itself, and dotted
names such as `Tree.Le` live in the namespace of their prefix.

| Module | Namespace | Purpose |
| --- | --- | --- |
| [Data](DeciNSSE/Data): Words, Saturation | `Words`, `Saturation` | Finite-alphabet powers, periods, and finite-set saturation |
| [Semantics](DeciNSSE/Semantics): Label, Tree, Finite, Regular, Order, Normalization, Safety, Characterization | top level, `Label`, `Tree`, `FiniteTree`, `TreeGraph`, `Safety`, `Characterization` | Labels, trees, finite terms, regular graphs, variance order, normalization, safety witnesses, and fixed-point/domain characterizations |
| [Constraints](DeciNSSE/Constraints): Basic, Closure, PathBounds, Signed, SignDuality, Signs, Safety, RankedExtension, Expressibility | top level, `Covariant`, `Closure`, `PathBounds`, `SignDuality`, `Signs`, `Ranked`, `Characterization` | Flat syntax, satisfaction, entailment, closure, path bounds, signed translation, sign duality, ranked extensions, and flat expressibility |
| [Satisfiability](DeciNSSE/Satisfiability): LeastShape, BoundSets, ShapeGraph, Cycle, Finite, Decide, VarianceShape, Variance | top level, `PathDecision`, `FiniteSat`, `SignDuality` | Least shapes, bound sets, shape and variance graphs, label/cycle clashes, and finite/arbitrary satisfiability tests |
| [Spine](DeciNSSE/Spine): Syntax, Closure, Witness, Events, Clash | `Spine` | Two-spine and four-spine extensions, closure bridge formulas, witness semantics, clash events, and clash analysis |
| [Transfer](DeciNSSE/Transfer): Regular, Finite | top level, `RegularTransfer`, `FiniteTransfer` | Countermodel transfer to regular and finite trees |
| [Reader](DeciNSSE/Reader): Basic, RejectedPath, Periodic, Transition, LabelReader, Bridge, Decision, [Hierarchy/](DeciNSSE/Reader/Hierarchy) | top level, `Reader`, `TransitionReader`, `LabelReader`, `Hierarchy` | Readers, comparisons, holes, rejected-path and periodic theory, transition readers, canonical block hierarchy, label readers, semantic bridge, and parameterized deciders |
| [UpperBound](DeciNSSE/UpperBound): Dichotomy, DeadEndDepth, TransitionMonoid, Erasure, SuffixTrie, BlockCompression, Descent, SideBound | `UpperBound`, `UpperBound.Path` | Dead-end/omega-hole dichotomy, dead-end depth, transition-monoid action counts, suffix-trie block compression, and singly exponential witness bounds |
| [LowerBound](DeciNSSE/LowerBound): Source, [Stopping/](DeciNSSE/LowerBound/Stopping), [Encoding/](DeciNSSE/LowerBound/Encoding), [Reader/](DeciNSSE/LowerBound/Reader), [Emitter/](DeciNSSE/LowerBound/Emitter), Reduction | `LowerBound`, `LowerBound.Emitter`, `LowerBound.Controller` | Torus and square tilings, stopping tables and fixed-width codes, packet/grid encoding, tiling reader, emitter, variance lift, and coNEXPTIME reduction |
| [Complexity](DeciNSSE/Complexity.lean) and [Complexity/](DeciNSSE/Complexity): ArityOne, ExpLowerBound | `Complexity.ArityOne`, `Complexity.ExpLowerBound` | Arity-one deciders and exponentially long counterexample witness family |
| [Instances](DeciNSSE/Instances.lean) | top level | Product and arrow variance maps |
| [Main](DeciNSSE/Main.lean) | top level | The three main decision procedures (`decideEntails`, `decideEntailsReg`, `decideEntailsFin`) |
| [Countermodels](DeciNSSE/Countermodels.lean) | top level | `refutesB` and computable regular and finite countermodels |
| [Certificates](DeciNSSE/Certificates.lean) and [Certificates/CoverAutomaton](DeciNSSE/Certificates/CoverAutomaton.lean) | `Certificates` | Certificate formats, covering automata with lassos, specification checkers, and soundness proofs |
| [Checker](DeciNSSE/Checker): BitSet, Closure, Reader, PackedCheck | `Checker`, `Checker.BitSet` | Sparse 64-bit bit sets, pre-bucketed packed closure, `O(1)` admission packed readers, and verified executable checkers |
| [Solver](DeciNSSE/Solver.lean) and [Solver/](DeciNSSE/Solver): Search, Graph, Extraction | top level, `Solver`, `Solver.Search`, `Solver.Graph` | Certifying solver, search heuristics, typed-state graph compaction, and reachable regular countermodel extraction |
| [CLI](DeciNSSE/CLI): Json, CheckMain, SolveMain | `CLI.Json`, `CLI.CheckMain`, `CLI.SolveMain` | JSON serialization/parsing and the `nsse-check` and `nsse` executables |
| [Tests](Tests.lean) and [Tests/](Tests): ShorteningExamples, TilingExamples, RejectionExamples, UnaryExamples | `UpperBound.Examples`, `LowerBound.Examples`, `Complexity.ExpLowerBound.Rejection`, `Complexity.ArityOne` | Kernel-checked unit tests for shortening, tiling, rejection systems, and arity one |

The root module `DeciNSSE.lean` imports the proof library and the solver. Every
module under `DeciNSSE/` is reachable from `import DeciNSSE` except the CLI
front ends under `DeciNSSE/CLI/`, which Lake's executable targets `nsse-check`
and `nsse` build. The folder [examples](examples) holds the solver examples and
`check.sh`. The folder [paper](paper) holds the LaTeX sources of the paper and
the compiled [main.pdf](paper/main.pdf); build it with `make` in that folder.

## License

Apache License 2.0
