# Einstein germs and the local analytic gravitational googly problem

This Lean 4 package accompanies Lior Isthmus's [Paper 1, version 1.1](https://github.com/lioristhmus/projective-twistor-einstein-germs/blob/a263eb1a61119465a932b333b7efd6197d31485e/release/paper-v1.1/manuscript.md). It formalizes the main local analytic correspondence of Theorems 2.4 and 9.10–9.12. The starting data are two analytic classes on one projective twistor space. The comparison recovers marked Einstein metric germs and relates them to independently specified operator data, for complex Λ including zero.

**[Proof blueprint for Theorem 9.12](BLUEPRINT-9.12.md)** · [83 manuscript entries](blueprint/manuscript.md) · [19 direct arguments](blueprint/arguments.md) · [44 checked declarations](blueprint/dependencies.md)

**Start with Theorem 9.12.** Read the [precise proposition](ProjectiveTwistorEinsteinGerms/Cards/Theorems/T_9_12_main_correspondence_v6.lean#L97), its [proof](ProjectiveTwistorEinsteinGerms/Cards/Solutions/S_9_12_main_correspondence_v6_v1.lean) and the [theorem applying that proof to its dependencies](ProjectiveTwistorEinsteinGerms/Cards/Closed/C_9_12_main_correspondence_v6.lean). The suffix `v6` identifies the Lean formulation. The manuscript remains at version 1.1.

The [reading guide](CORRESPONDENCE.md) explains which data are fixed across the comparison, where the hypotheses on families enter, and what the formalization covers. It also points to the earlier statements retained as parts of the proof. The scope excludes the Schwarzschild application in §10 and Appendix K and does not assert the full generality of every auxiliary statement.

## Theorem 6.3

For the fixed trial rule, all 14 families of stored components agree to each finite order with the Taylor jets of a common analytic representative. Its series converges at ε = 1, with a geometric bound on the tail. The [original blueprint](BLUEPRINT.md), [earlier README and verification history](THEOREM-6.3.md), and [checked comparison](ProjectiveTwistorEinsteinGerms/Cards/Closed/C_6_3_public_candidate_v2.lean) are preserved. The module counts and scope in the earlier README refer to that milestone.

## Finite Laurent calculation using AxiomMath/Stacks

The [finite Laurent calculation](ProjectiveTwistorEinsteinGerms/Twistor/FiniteLaurentMiddle.lean#L77) uses a port of the projective-line Čech calculation from AxiomMath/Stacks. The [source differential](ProjectiveTwistorEinsteinGerms/Twistor/SourceCechDifferential.lean) relates the result to the chart difference used for the source data. The six modules have a separate import graph and build. See [attribution and upstream hashes](THIRD-PARTY.md#axiommathstacks).

## Source and build

Start in the root of a clean checkout with Git and elan installed. Verify the source inventory with `shasum -a 256 -c SHA256SUMS` on macOS or `sha256sum -c SHA256SUMS` on Linux. The [toolchain](lean-toolchain) selects Lean 4.35.0. The [manifest](lake-manifest.json) pins mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` and the other Git dependencies. The manuscript SHA-256 is `4656ea43e242db566847247a8a189417760055f0a0dd7f3efa2f71e8f3e4f379`.

### Main formalization

The [entry point](ProjectiveTwistorEinsteinGerms.lean) imports 44 modules exposing the selected declarations, including the original 20. Their combined dependency graph contains 9,397 project modules, excluding the entry point itself and external packages. Of these, 9,213 are in the import graph of the final Theorem 9.12 module, counting that module.

```sh
lake env true
lake exe cache get
lake build ProjectiveTwistorEinsteinGerms
lake build
lake env lean -j1 checks/Main.lean
```

The first two commands prepare the pinned dependencies and fetch the mathlib cache. The last command imports only the package entry point and runs [44 axiom queries](checks/Main.lean). For a narrower build, request `lake build +ProjectiveTwistorEinsteinGerms.Cards.Closed.C_6_3_public_candidate_v2` in place of the package builds. The full axiom check needs the complete entry point.

### Stacks supplement

Use a second clean checkout of the same revision to reproduce this calculation independently. Prepare the same dependencies with `lake env true` and `lake exe cache get`, then run the following commands.

```sh
P=ProjectiveTwistorEinsteinGerms
lake build \
  +$P.Ports.StacksS3a.EgaSgaAttribute \
  +$P.Ports.StacksS3a.StacksAttribute \
  +$P.Ports.StacksS3a.LaurentCharts \
  +$P.Ports.StacksS3a.ProjectiveLine \
  +$P.Twistor.FiniteLaurentMiddle \
  +$P.Twistor.SourceCechDifferential
lake env lean -j1 checks/Stacks.lean
```

The [17 supplement queries](checks/Stacks.lean) import the source differential module. For both lists the expected axiom set for each declaration is `propext`, `Classical.choice`, `Quot.sound`. Inspect the output as well as the exit status. Lean checks the formal propositions. Their correspondence to the manuscript is a separate question addressed by the reading guide.

See [LICENSE](LICENSE) for code and documentation terms and [THIRD-PARTY.md](THIRD-PARTY.md) for bundled adaptations.
