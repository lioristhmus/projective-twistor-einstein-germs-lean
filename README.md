# Lean formalization of the coefficient comparison in Theorem 6.3

This source package accompanies Paper 1 of Lior Isthmus's series on twistor correspondences for Einstein geometry. It targets [the fixed manuscript, version 1.1](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md).

For one fixed admissible presentation and the fixed trial rule used in Proposition 5.9, Lean verifies the coefficient comparison in Theorem 6.3 for bounded holomorphic input families and for single inputs. At each order, all 14 families of stored components, including the stored inverses, agree as germs along the compact marked sky with the Taylor jets of a common analytic representative. Its series converges at ε = 1 with the theorem’s geometric tail bound, uniformly on the retained parameter set.

## Reading the result

The [proof blueprint for Theorem 6.3](BLUEPRINT.md) follows the finite and analytic constructions in the manuscript and identifies the declarations used in the Lean comparison.

- The [theorem statement](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_6_3_public_candidate_v2.lean) gives the hypotheses and quantifiers. The [kernel-checked declaration](ProjectiveTwistorEinsteinGerms/Cards/Closed/C_6_3_public_candidate_v2.lean) assembles its dependencies.
- The finite execution and its normalization are chosen before the radii and the Cartan witness. For every admissible witness the theorem supplies an analytic normalization with the stated agreement. On the finite side, jets of analytic lifts represent the finite-order outputs, with the same branch conventions on both sides. A [separate comparison theorem](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_6_3_universal_comparison_any_presentation_v1.lean) gives stored-tuple agreement for any pair of normalizations satisfying its hypotheses.
- The [trial-stage definition](ProjectiveTwistorEinsteinGerms/Cards/Definitions/D_5_9_noncircular_trial_defs_v1.lean) identifies the optical obstruction computed from the actual trial data with the class used for the next correction.
- The theorem compares the finite and analytic six-component sections through every finite order. Their local comparison radius may depend on the parameter and order. The [stored-tuple agreement predicate](ProjectiveTwistorEinsteinGerms/Cards/Definitions/D_6_3_milestone_interfaces_v1.lean) specifies the domains and bounds for the common analytic representative.
- On the ray atlas, the comparison covers the distinguished sections `I` and `X`, their three Gram pairings and the stored Cauchy data. The full componentwise comparison of the rank-six ray-bundle matrices (manuscript line 1304), nonlinear changes of trial atlas (lines 1052–1086), and fixed finite conditioned point/spin diagrams (line 1309) remain outside this milestone.
- Some Lean comments retain line numbers from manuscript v1.0 or describe obligations at an earlier stage of the proof. Use the numbered statements in the linked v1.1 manuscript and the propositions in the checked declarations to locate the claims.

## Finite Laurent calculation using AxiomMath/Stacks

A separate supplement uses the projective-line Čech calculation in AxiomMath/Stacks for a finite Laurent calculation related to the source data in Paper 1. [`FiniteLaurentMiddle.exists_unique_middle`](ProjectiveTwistorEinsteinGerms/Twistor/FiniteLaurentMiddle.lean#L77) uses two Stacks lemmas to prove that the middle Laurent part is uniquely determined modulo the Čech differential. [`SourceCechDifferential.lean`](ProjectiveTwistorEinsteinGerms/Twistor/SourceCechDifferential.lean) relates the differential to the chart difference used for the source data.

The six supplementary modules form a separate import closure. Their source hashes match an earlier successful build with the pinned Lean and Mathlib versions. That verification audited 87 declarations in the calculation and the port and found only `propext`, `Classical.choice`, and `Quot.sound`. The package entry point and the 4,109-module, 20-declaration audit below retain their original scope. See [third-party source and attribution](THIRD-PARTY.md#axiommathstacks).

## Source and build

The [license](LICENSE) gives the terms for code and documentation. [Third-party source](THIRD-PARTY.md) identifies the bundled mathlib and AxiomMath/Stacks adaptations.

The [package entry point](ProjectiveTwistorEinsteinGerms.lean) imports 20 declarations whose axioms were checked. Together they cover 4,109 project modules. The rebuild for the final Theorem 6.3 declaration selected 3,785 project modules. The endpoint declarations for Theorems B.4 and 3.3 and the four endpoints for Proposition 4.1 were verified separately. Some lemmas used for Proposition 4.1 also occur in the proof of Theorem 6.3. For the forward construction in Theorem 2.4, the [checked declaration](ProjectiveTwistorEinsteinGerms/Cards/Closed/C_2_4_metric_level_generated_strict_v2.lean) shows that the ray data of the analytic normalization at ε = 1 recover a marked Einstein metric germ whose two free curvature records agree with the input. Coverage of Theorem 2.4 is partial. The results of §§7–10 are outside this release.

The toolchain is Lean 4.35.0. The Lake configuration pins mathlib to `56a005855ea17e0b0958f73ec801ae140b0a1679` and the manifest records the public Git revisions of its dependencies. With the toolchain and dependencies available, the package target is `lake build ProjectiveTwistorEinsteinGerms`. Building the full target can require substantial resources.

On 28 November 2026 the package was rebuilt offline with the public Lake configuration and locally available copies of its pinned dependencies, starting with an empty project build directory. The rebuild compiled all 4,109 project modules and the package entry point. Both `lake build ProjectiveTwistorEinsteinGerms` and `lake build` exited successfully. Each of the 20 target declarations was checked with `#print axioms` after importing its own module and again after importing the package entry point. All 20 reported exactly `propext`, `Classical.choice` and `Quot.sound`. After an attribution comment was added to `CatalanMajorant.lean`, the changed module was recompiled, both package builds passed again, and the axiom check through the package entry point returned the same three axioms for all 20 declarations.

The manuscript SHA-256 is `4656ea43e242db566847247a8a189417760055f0a0dd7f3efa2f71e8f3e4f379`. File hashes for this source package are in [SHA256SUMS](SHA256SUMS). From the package root, use `shasum -a 256 -c SHA256SUMS` or `sha256sum -c SHA256SUMS` to verify them.
