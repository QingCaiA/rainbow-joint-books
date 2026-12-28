# Attribution and licensing

QingCaiA, *One-vertex unions and common neighbours in rainbow avoidance with prescribed colour counts*, 13 December 2026. [Repository](https://github.com/QingCaiA/rainbow-joint-books). OpenAI Codex contributed to developing the arguments, writing and testing the Lean and Python code, searching prior work, verifying the formalization and drafting the exposition. No independent peer review or priority certification is claimed.

Copyright © 2026 QingCaiA. Code, configuration and verification scripts are distributed under the [MIT licence](LICENSE). The paper, explanatory materials, reports and diagram are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode.en)). Give appropriate credit, link the licence and indicate changes.

## Direct sources

The [file ledger](verification/upstream.tsv) records exact commits, SHA-256 digests and changed files. All three direct sources use the same MIT copyright and permission notice, retained in full in LICENSE.

* [rainbow-root-overlap at da04857](https://github.com/QingCaiA/rainbow-root-overlap/tree/da04857c49db212504abdcb1f524e3041d933ca9) supplies 75 modules, including 72 byte-identical files. Profiles exposes incoming_sum and focused, Boundary exposes cycle_bound, and TwoEmbed exposes Fit and fresh_step. These changes only make existing arguments accessible. Lean and Lake pins, verify.py, Replay.lean, Git settings and licence are unchanged. Audit.lean retains the axiom collector with an updated inventory. See its [source notices](https://github.com/QingCaiA/rainbow-root-overlap/blob/da04857c49db212504abdcb1f524e3041d933ca9/NOTICE.md).
* [rainbow-loose-paths at a0b6204](https://github.com/QingCaiA/rainbow-loose-paths/tree/a0b620428e1d7535c18b69866ccc5b30df1cf04c) supplies Quotas.lean unchanged. This is the two-tier allocation, with no dependence on the path theorem. [Notices](https://github.com/QingCaiA/rainbow-loose-paths/blob/a0b620428e1d7535c18b69866ccc5b30df1cf04c/NOTICE.md).
* [rainbow-root-expansion at 7243d61](https://github.com/QingCaiA/rainbow-root-expansion/tree/7243d610a7ce2451cf22d10b83aa8942be623158) supplies Exact.lean unchanged and the scale and upper-bound portions of FanBudget and BookUpper combined in BookCap. The upper bound for the three-page book is inherited. [Notices](https://github.com/QingCaiA/rainbow-root-expansion/blob/7243d610a7ce2451cf22d10b83aa8942be623158/NOTICE.md).

## Adaptations

LocalViews specializes the two-view proof in Depth to selected failing pairs. Alternate changes the ordering in Sync. JointRate changes the integer exponents in ForcePairs. Assembly retains the protected-leaf proof in ReturnCut. Certificates separates the argument in Blocks from the input that supplies the two orders. Contrast reuses the finite checks from Example and Variants with a different edge set. The least-element proofs in Dichotomy and Brackets use the existing cycle and book bounds. No paper text or figure from another project is redistributed. The external software table below is retained from [the predecessor’s notice](https://github.com/QingCaiA/rainbow-root-overlap/blob/da04857c49db212504abdcb1f524e3041d933ca9/NOTICE.md) under CC BY 4.0.

## External software

The release uses [Lean 4.19.0](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSE) and its [bundled notices](https://github.com/leanprover/lean4/blob/v4.19.0/LICENSES). The nine package revisions are specified in [lake-manifest.json](lake-manifest.json). No external package source or build directory is redistributed. Their licences remain with their repositories.

| Package | Licence at the pinned revision |
|---|---|
| mathlib | [Apache-2.0](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/LICENSE) |
| plausible | [Apache-2.0](https://github.com/leanprover-community/plausible/blob/77e08eddc486491d7b9e470926b3dbe50319451a/LICENSE) |
| LeanSearchClient | [Apache-2.0](https://github.com/leanprover-community/LeanSearchClient/blob/25078369972d295301f5a1e53c3e5850cf6d9d4c/LICENSE) |
| importGraph | [Apache-2.0](https://github.com/leanprover-community/import-graph/blob/e6a9f0f5ee3ccf7443a0070f92b62f8db12ae82b/LICENSE) |
| ProofWidgets | [Apache-2.0](https://github.com/leanprover-community/ProofWidgets4/blob/c4919189477c3221e6a204008998b0d724f49904/LICENSE) |
| aesop | [Apache-2.0](https://github.com/leanprover-community/aesop/blob/5d50b08dedd7d69b3d9b3176e0d58a23af228884/LICENSE) |
| Qq | [Apache-2.0](https://github.com/leanprover-community/quote4/blob/fa4f7f15d97591a9cf3aa7724ba371c7fc6dda02/LICENSE) |
| batteries | [Apache-2.0](https://github.com/leanprover-community/batteries/blob/f5d04a9c4973d401c8c92500711518f7c656f034/LICENSE) |
| Cli | [MIT](https://github.com/leanprover/lean4-cli/blob/02dbd02bc00ec4916e99b04b2245b30200e200d0/LICENSE) |

No code from the Google DeepMind formalization is incorporated.
