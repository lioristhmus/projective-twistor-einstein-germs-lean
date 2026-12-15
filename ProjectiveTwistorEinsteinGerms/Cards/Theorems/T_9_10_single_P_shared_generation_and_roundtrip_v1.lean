module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_same_generated_source_selection_v1

/-!
# Unified Single-`P` Rooted Generation and Theorem 2.4 Round-Trip (`T_9_10_single_P_shared_generation_and_roundtrip_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) asserting that ONE single fixed
admissible repair presentation `P` (`IsP59RepairPresentation P`) simultaneously carries:
1. the Theorem 9.10 shared rooted clock/sky operator generation source `SameRootedClockSkySource P`,
   and
2. the full Theorem 2.4 unified single-`P` generation, finite-prefix determination `R(N, d)`,
   metric recovery, and ray round-trip package `HasSinglePRoundTrip P`.

Both witnesses are derived from the exact same `P` returned by
`T_5_9_fixed_rule_canonical_transcript_adjacent_v1`, without ever equating distinct existential
presentations.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- One single fixed presentation `P` simultaneously carries `SameRootedClockSkySource P`,
`IsP59RepairPresentation P`, and `HasSinglePRoundTrip P`. -/
def T_9_10_single_P_shared_generation_and_roundtrip_v1 : Prop :=
  ∃ (P : GenerationPresentation) (_src : SameRootedClockSkySource P),
    IsP59RepairPresentation P ∧ HasSinglePRoundTrip P

end ProjectiveTwistorEinsteinGerms.Cards

end
