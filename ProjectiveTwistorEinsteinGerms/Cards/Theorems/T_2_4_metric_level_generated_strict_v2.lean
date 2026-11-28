module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_strict_v2_interfaces_v1

/-!
# Strict V2 Theorem 2.4 (Line 223 Core) Generated Family (Plan 6.3-2 Part A)

Strict V2 re-wiring of `T_2_4_metric_level_generated` onto
`T_5_fnc_transcript_supply_strict_a_v2`, replacing `LaunchGeneratedFamilyConclusionA` with
`LaunchGeneratedFamilyConclusionStrictV2` so that `HasStrictSec5ExecutionTranscriptV2 P a E`
(closing M1 & M2) and `HasMarkedReadoutMetrics a E` appear explicitly in the theorem conclusion.

Manuscript: `source/paper-v1.0/manuscript.md`, §2.4 Theorem 2.4 (L223) and §6.2–6.3 (L1226–1308).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Strict V2 generated-family core of Theorem 2.4 (L223), exposing
`HasStrictSec5ExecutionTranscriptV2` and `HasMarkedReadoutMetrics` on the existential §5
execution transcript `E`. -/
def T_2_4_metric_level_generated_strict_v2 : Prop :=
  ∃ P : GenerationPresentation, IsGenerationPresentation P ∧ IsFixedSec5CochainOperations P ∧
    (∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
      LaunchGeneratedFamilyConclusionStrictV2 P a) ∧
    ∀ (Λ : ℂ) (a : OriginalInputRep), IsOriginalInput a →
      LaunchGeneratedFamilyConclusionStrictV2 P (singleGenerationInput Λ a)

end ProjectiveTwistorEinsteinGerms.Cards

end
