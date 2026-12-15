module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_single_P_generation_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_option_b2_interfaces_v1

/-!
# Same-Presentation Round-Trip Assembly (`T_9_10_same_P_has_roundtrip_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) proving that any single fixed
admissible repair presentation `P` (`IsP59RepairPresentation P`) equipped with canonical-readout,
family-uniform V3, fixed-rule, non-circular §5 execution transcripts carries the complete
Theorem 2.4 generation, finite-prefix determination, metric recovery, and ray round-trip package
`HasSinglePRoundTrip P`.

This separates the `P`-dependent derivation of `HasSinglePRoundTrip P` from the existential choice
of `P` in `T_5_9_fixed_rule_canonical_transcript_adjacent_v1`, allowing Theorem 9.10's shared
rooted source `SameRootedClockSkySource P` and Theorem 2.4's `HasSinglePRoundTrip P` to be derived
simultaneously on the exact same witness `P`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set

/-- Any fixed repair presentation `P` supplying canonical-readout, family-uniform V3, fixed-rule,
and non-circular §5 execution transcripts on every admissible input family `a` satisfies the
complete single-`P` Theorem 2.4 round-trip package `HasSinglePRoundTrip P`. -/
def T_9_10_same_P_has_roundtrip_v1 : Prop :=
  ∀ (P : GenerationPresentation),
    IsP59RepairPresentation P →
    (∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
      ∃ (E : Sec5ExecutionTranscript k) (U : Set (GenerationParam k)),
        HasCanonicalReadoutTranscriptOn P a U E ∧
        HasFamilyUniformSec5TranscriptV3 P a U E ∧
        HasFixedRuleSec5Transcript P a E ∧
        HasNonCircularSec5TrialStages P a E) →
    HasSinglePRoundTrip P

end ProjectiveTwistorEinsteinGerms.Cards

end
