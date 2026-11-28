module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_strict_v2_interfaces_v1

/-!
# Strict V2 Launch Assembly from Strict V2 Transcript Supply Alone (Theorem 2.4, Line 223)

Conditional intermediate lemma card deriving `LaunchGeneratedFamilyConclusionStrictV2` for both
bounded holomorphic families and arbitrary single original inputs from
`FNCTranscriptSupplyStrictAV2` alone, keeping `HasStrictSec5ExecutionTranscriptV2 P a E`
(closing M1 & M2) and `HasMarkedReadoutMetrics a E` explicitly exposed on the existential
transcript `E`.

Manuscript: `source/paper-v1.0/manuscript.md`, §2.4 Theorem 2.4 (L223) and §6.2–6.3 (L1226–1308).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Strict V2 generated-family assembly (`LaunchGeneratedFamilyConclusionStrictV2`) from the
strict V2 §5 execution transcript supply (`FNCTranscriptSupplyStrictAV2`) alone. -/
def T_2_4_line223_launch_assembly_from_strict_v2 : Prop :=
  FNCTranscriptSupplyStrictAV2 →
    ∃ P : GenerationPresentation, IsGenerationPresentation P ∧ IsFixedSec5CochainOperations P ∧
      (∀ (k : ℕ) (a : GenerationInput k), IsGenerationInput a →
        LaunchGeneratedFamilyConclusionStrictV2 P a) ∧
      ∀ (Λ : ℂ) (a : OriginalInputRep), IsOriginalInput a →
        LaunchGeneratedFamilyConclusionStrictV2 P (singleGenerationInput Λ a)

end ProjectiveTwistorEinsteinGerms.Cards

end
