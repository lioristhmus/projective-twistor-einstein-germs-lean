module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_strict_v2_interfaces_v1

/-!
# Strict V2 Finite-Side Source Construction from Strict V2 Transcript Supply (Plan 6.3-2 Part A)

Conditional intermediate lemma card constructing `LaunchFiniteSourceConstructionStrictV2` from
`FNCTranscriptSupplyStrictAV2` alone, reusing the existing pointwise closed cards while preserving
`HasStrictSec5ExecutionTranscriptV2 P a E` and `HasMarkedReadoutMetrics a E` on the same
transcript `E`.

Manuscript: `source/paper-v1.0/manuscript.md`, §5.4–5.7, §6.2 (L1228–1246), §6.3 (L1281–1283).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Finite-side source construction (`LaunchFiniteSourceConstructionStrictV2`) from the strict V2
§5 execution transcript supply (`FNCTranscriptSupplyStrictAV2`) alone. -/
def T_6_2_launch_finite_source_construction_from_strict_v2 : Prop :=
  FNCTranscriptSupplyStrictAV2 → LaunchFiniteSourceConstructionStrictV2

end ProjectiveTwistorEinsteinGerms.Cards

end
