# Editorial review of the NSSE manuscript

15 December 2026 · [Revised paper](../paper/main.pdf)

## Overall assessment

The argument has a strong organizing idea. In the upper bound, shortening a word must preserve the comparisons that matter. In the lower bound, a deliberately created comparison catches a dishonest lookup. The paper is easiest to follow when the reader sees those two uses together before encountering the formal machinery.

The earlier draft introduced several definitions before explaining the obstacle they addressed. It also had enough citations for the classical background, but lacked recent work that changed the conclusion. The revision keeps the main text on the covariant binary product. Appendix B develops the general theorem.

## Where the exposition changed

| Location | Question a reader needs answered | Change |
| --- | --- | --- |
| Introduction and §2 | Why can a single path be difficult to check? | The same example follows 00 and 01. The two paths have identical rows, yet only one permits separation. The distinction between a node label and the label read along an extended path now precedes the first lemma. |
| §§3.1–3.2 | Why do local path tests suffice for a global tree? | The text derives the two rows from opposite implications, names the three tests, and explains why propagating a conflict backwards reaches an initial demand. |
| §§3.3–3.4 | Why introduce height, block weights and a trie? | The deletion in 00101 motivates comparison preservation. The proof explains why the alphabet bound is needed one induction level later and why shared endings have to be shortened together. It then separates the stopping and periodic arguments. |
| §§3.5–3.6 | Why can a regular solution not simply be cut at a common depth? | A constructor constraint compares nodes one level apart. This motivates the pair graph and the protected prefix. |
| §4 | Why copy an entire table suffix to check just one bit? | The copied suffix changes an address lookup into the comparison available to the path test. Each test now has an explicit job in the reduction. |
| §5 and Appendix C | What exactly does Lean check? | The general proof uses a height bound of 2k. The binary argument on paper obtains k. The assignment lookup theorem assumes correct local checks. The independent tiling reduction is separate. |
| §§6–7 and Appendix B | What was already known? | The revised history distinguishes earlier decidability results, recent complexity transfers and the contribution of this path proof. The conclusion asks about the witness-length gap and the reach of the extension argument. |
| Appendix D | Which part of the converse construction fails? | The revised example isolates the two runs that the construction combines. The proof checks the resulting query both with the paper's criterion and with the original automata rules. |

The densest passage remains the transition from the inductive block word back to cuts inside blocks in §3.3. In particular, the left marker is used when multiplying weights, while the next marker ends the remainder used in comparing suffixes. A useful test for a new reader is whether they can explain both placements from the displayed factorization.

## Citation findings

- **Final states in the 2003 paper.** The [authors' typeset manuscript](https://www.ps.uni-saarland.de/Publications/documents/SubTypeEntailment_02.pdf#page=11) defines double underlining in §5. [Table 3](https://www.ps.uni-saarland.de/Publications/documents/SubTypeEntailment_02.pdf#page=15) marks the sources of the bottom, top and reflexivity rules as final. The previous criticism of missing finality was incorrect. [Table 7](https://www.ps.uni-saarland.de/Publications/documents/SubTypeEntailment_02.pdf#page=38) also marks the source in the P-edge rule. The appendix now states the conditions explicitly and traces the failed same-run assumption to [case (3d)](https://www.ps.uni-saarland.de/Publications/documents/SubTypeEntailment_02.pdf#page=41). The argument concerns that construction. It does not exclude other reductions.
- **Counterexample.** I made B final in the six-state example and added the resulting upper literal for B. This removes any dependence on whether the original P-edge target is final. The automaton still rejects 11. I checked its five reachable subsets and used the project solver and standalone checker on the 15 generated literals. The checker verified entailment. The automaton argument and translation remain proofs on paper. Sato's [three-state Lean example](https://github.com/ryosu-sato/nsse-lean/blob/a5fa334192cbf2eb83e1fd85826b8144fd62e05e/NSSE/ErratumInstance.lean) is a different construction.
- **Current results.** The [October announcement](https://lists.seas.upenn.edu/pipermail/types-announce/2026/012767.html), [product development](https://github.com/mhenglein/TLCA-16-subtype-entailment/tree/ddf5e456dcee830cee884b16d53a9d4d0fb06f4d) and [Sato development](https://github.com/ryosu-sato/nsse-lean/tree/a5fa334192cbf2eb83e1fd85826b8144fd62e05e) warrant explicit discussion. The December notes report separate results without top for [arbitrary and regular trees](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/ddf5e456dcee830cee884b16d53a9d4d0fb06f4d/notes/2026-12-14-space-70.md) and [finite trees](https://github.com/mhenglein/TLCA-16-subtype-entailment/blob/ddf5e456dcee830cee884b16d53a9d4d0fb06f4d/notes/2026-12-14-finite-70.md). The first note uses a prior version of this manuscript for the explicit-top result. It cannot independently validate that result.
- **Hardness.** [Williams, Theorem 2.2](https://arxiv.org/pdf/1111.1261#page=5) supports NEXP-completeness. [Cheval, Kremer and Rakotonirina, Definition 11](https://chevalvi.gitlabpages.inria.fr/chevalvi/files/CKR-snp18-long.pdf#page=22) supplies the clause decoder convention. [Tobies, Corollary 5.14](https://arxiv.org/pdf/cs/0106031#page=89) gives the fixed domino system and side length used for the separate reduction.
- **Other corrections.** The specific constrained-automata undecidability argument is in [Su et al., §§5.3.3–5.3.4](https://www.ps.uni-saarland.de/Publications/documents/fot_04.pdf). The bibliography now identifies the manuscript version. I also corrected the [Bogaert–Tison pagination](https://doi.org/10.1007/3-540-55210-3_181) and added the [DEEPSEC proceedings pages](https://doi.org/10.1109/SP.2018.00033).

## Verification and limits

The clean build produced a 29-page manuscript. Its main text ends on page 15. All 68 bibliography entries are cited. I checked the 54 DOI records against Crossref or DataCite and checked the principal theorem, table and definition citations against available source texts. This was a targeted full-text audit. I did not independently rederive every background result, check every publication version or rerun external Lean projects.

The 108 distinct project names checked from Appendix C resolved in Lean. Their reported axioms were confined to propext, Classical.choice and Quot.sound. The paper's narrower binary presentation and the automata counterexample were reviewed separately.

## Before circulation

Five author affiliations remain placeholders. The source also flags the first author's contact details. The authors still need to confirm the LLM-use disclosure and the account of the relationship between the collaborating projects. The public research notes are cited by revision so that this check can be made against the same versions.
