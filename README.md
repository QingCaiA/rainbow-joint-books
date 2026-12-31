# Rainbow thresholds for graphs joined at one vertex

[中文](README.zh-CN.md)

Graph C joins a gem and a three-page book at the position shown below. Replacing one edge gives graph D. Their rainbow avoidance thresholds under prescribed edge-colour counts have different growth rates.

| Study | Result and scope |
| --- | --- |
| [Sharp order for C](SharpHinge/README.md) | Matching upper and lower bounds give $g(C,k)=\Theta(k^{5/4})$ for this particular nine-vertex graph. |
| [Earlier bounds and tests](#base-results) | The original lower bound proves superlinear growth for C. The common-neighbour criterion gives a linear upper bound for D. |

<details>
<summary>Study notes, verification scope and version history</summary>

## [The order of the rainbow quota threshold for a gem and a three-page book sharing one vertex](SharpHinge/README.md)

宝石图与三页书共一点的彩虹配额阈值增长阶

Let C have vertices 0 through 8 and edges 01, 12, 28, 06, 16, 26, 68, 78, 37, 38, 47, 48, 57, 58. For a positive integer k, let g(C,k) be the least nonnegative integer N such that for every n ≥ N, every list of k nonnegative integer counts summing to n(n−1)/2 can be realized as the colour counts of the edges of the complete graph on n vertices with no rainbow subgraph copy of C. All 14 specified edges must have distinct colours in a rainbow copy. We prove that g(C,k) has order k^(5/4) as k → ∞ (i.e., matching upper and lower bounds of order k^(5/4)).

This software supplement contains Lean 4.19.0 sources, Chinese mathematical notes and verification records. Formal checks cover the stated Lean declarations and use precompiled dependencies. QingCaiA directed the research. OpenAI Codex contributed proofs, software and documentation. Gemini Helium reviewed the draft release wording. This release makes no claim of priority or of independent human peer review.

[数学报告](SharpHinge/研究结论与证明.md) · [Verification](SharpHinge/形式化核验与复算.md) · [Previous snapshot](https://github.com/QingCaiA/rainbow-joint-books/tree/7a8fe48972e0aa5b6b433bf9bd8f82611b832595)

</details>

## Base results

**One-vertex unions and common neighbours in rainbow avoidance**

[中文说明](README.zh-CN.md) · [Paper and mathematical proofs in Chinese](PAPER.md) · [Theorem map](CLAIMS.md) · [Prior work](PRIORITY.md) · [Verification log](verification/check.txt)

**The nine-vertex graph C has a superlinear threshold.** Replace its edge $12$ by $18$ and the resulting graph D has a linear threshold. Both have fourteen edges and pass the two earlier order tests.

![The base path in a cone changes from 0–1–2–8 to 0–1–8–2. Bold edges have at least two common neighbours.](exchange.svg)

The shared vertex is 8. The left piece has apex 6 over the indicated path. The right piece is a three-page book with spine 78 and pages 3, 4, 5. The graph C is exactly [the previously unresolved example](https://github.com/QingCaiA/rainbow-root-overlap/blob/da04857c49db212504abdcb1f524e3041d933ca9/Rainbow/Variants.lean). The new lower bound and the existing book upper bound give, for all sufficiently large $k$,

$$
 k^{16/15}/L_C < g(C,k)\le 12289 k^{4/3}.
$$

Here $L_C$ is a positive integer. These bounds preceded the [sharp order Θ(k⁵ᐟ⁴)](SharpHinge/README.md) for C. In D the bold edges contain the path $7,8,6,1$, giving $g(D,k)\le 8k$ for every positive $k$. [Bounds for C](Rainbow/Brackets.lean) · [Separation](Rainbow/Contrast.lean)

## Problem and classification

Following [Wu and Yan, Definition 1.3 and Question 1.5](https://arxiv.org/pdf/2309.05606v1#page=2), fix a finite simple graph $H$ and $k\ge1$. Take the least $N$ such that for every $n\ge N$ and every ordered vector of $k$ nonnegative integers summing to $\binom n2$, some colouring of $K_n$ realizes every entry exactly and contains no rainbow $H$. The copy need not be induced. All target edges must have distinct colours across the entire copy. An absent threshold is assigned infinity. The theorems establish the existence of an actual least start for the asymptotic assertions.

* [For every target](Rainbow/Spine.lean), keep only edges whose endpoints have at least two common neighbours. If these edges do not form a star forest, the threshold is linear. In an exact realization, reversing one of the two payment orders forces every such edge of a rainbow copy to use the fixed colour of its black endpoint.
* [For two parts sharing just one vertex](Rainbow/Dichotomy.lean), assume no further cross edges. Each part on $r$ vertices must satisfy $r\ge3$ and have at least $2r-3$ edges. Superlinear growth holds exactly in the two cases below. Otherwise the threshold is linear with admissible start $8k$.
* [Equivalently](Rainbow/Certificates.lean), in this class the previous Back and Slot tests together with the star forest condition characterize superlinear growth.

The first case is that deleting the joint leaves a forest. In the second, after exchanging parts if needed, one part has a universal vertex distinct from the joint whose removal leaves a forest. The other is a book with the joint at one end of its spine. For at least two pages the joint must have at most one neighbour in the first forest. A single page allows any attachment there. The second case admits the $16/15$ lower exponent. The proof finds a [four-vertex configuration](Rainbow/Pivot.lean) in every realization of a [two-tier quota vector](Rainbow/ForceSeed.lean), then [extends it](Rainbow/Join.lean) with a common set of forbidden colours.

## Verification

Use Lean 4.19.0, Git and Python 3.10 or newer. With elan and the mathlib cache available, run

~~~sh
lake exe cache get
python verify.py
python examples.py
~~~

For existing compiled dependencies at the nine revisions in [lake-manifest.json](lake-manifest.json), use the following command instead of fetching them.

~~~sh
python verify.py --packages PATH_TO_PACKAGES
~~~

The optional flag --record writes a new success log. The driver checks the toolchain, package revisions and tracked changes, builds all project modules in a fresh directory with one Lean thread and warnings as errors, then runs [Audit.lean](Audit.lean) and [Replay.lean](Replay.lean). The auditor prints every public theorem type and its axiom dependencies, plus proof terms for the public Hinge declarations. It collects transitive axioms for the entire library. The replayer rejects project axioms and unsafe or partial constants. It starts with only the external imports, checks duplicates for identical theorem statements and proofs, resubmits project declarations to the kernel and checks the resulting inventory. The Lean distribution and compiled external packages are trusted inputs. Mathlib itself is not rebuilt. No output of the finite Python diagnostics is used by Lean.

The recorded run passed all 100 modules, 403 named public theorems and lemmas, and 1,725 distinct declarations including 1,370 theorem declarations. One identical equation theorem was deduplicated after checking its type and proof. The [axiom union](verification/check.txt#L12993) contains only propext, Classical.choice and Quot.sound. See [kernel replay](verification/check.txt#L13097) and [the final check](verification/check.txt#L13205).

[Source ledger](verification/upstream.tsv) · [Credits and licences](NOTICE.md) · [Finite diagnostics](verification/examples.txt)

QingCaiA, 13 December 2026. OpenAI Codex contributed to the mathematical investigation, proof development, formalization, checks, search and exposition. Code is under [MIT](LICENSE), paper and explanatory materials under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). This research preprint carries no claim of certified priority, first formalization or independent peer review. The general growth classification in degeneracy two remains open.
