# The order of the rainbow quota threshold for a gem and a three-page book sharing one vertex

宝石图与三页书共一点的彩虹配额阈值增长阶

Let C have vertices 0 through 8 and edges 01, 12, 28, 06, 16, 26, 68, 78, 37, 38, 47, 48, 57, 58. For a positive integer k, let g(C,k) be the least nonnegative integer N such that for every n ≥ N, every list of k nonnegative integer counts summing to n(n−1)/2 can be realized as the colour counts of the edges of the complete graph on n vertices with no rainbow subgraph copy of C. All 14 specified edges must have distinct colours in a rainbow copy. We prove that g(C,k) has order k^(5/4) as k → ∞ (i.e., matching upper and lower bounds of order k^(5/4)).

This software supplement contains Lean 4.19.0 sources, Chinese mathematical notes and verification records. Formal checks cover the stated Lean declarations and use precompiled dependencies. QingCaiA directed the research. OpenAI Codex contributed proofs, software and documentation. Gemini Helium reviewed the draft release wording. This release makes no claim of priority or of independent human peer review.

[Wu and Yan, Definition 1.3](https://arxiv.org/pdf/2309.05606#page=2) give the general setting. An earlier version of this project proves a superlinear lower bound for C.

[数学报告](研究结论与证明.md) · [复现和验收](形式化核验与复算.md) · [Previous archive](https://zenodo.org/records/25140769)

Extract into a clean directory with file bytes preserved. The Lean sources match the checked versions. Public packaging omits private correspondence and local records. Paths, notes, checksums and offline packaging checks have been adapted for distribution. Historical module names identify earlier work. Existing notices are retained.
