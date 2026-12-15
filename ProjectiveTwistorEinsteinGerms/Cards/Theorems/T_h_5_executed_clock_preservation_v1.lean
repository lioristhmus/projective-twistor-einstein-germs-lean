module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_5_executed_clock_preservation_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology BigOperators

/-- The clock and the complete simultaneous correction belong to the same
actual finite execution. The family clause uses the canonical transcript once
and keeps the same transcript for the corrected ray/tractor reconstruction. -/
def T_h_5_executed_clock_preservation_v1 : Prop :=
  (∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (N : ℕ) (p : GenerationParam k),
    p ∈ a.base → HasFixedRuleSec5Transcript P a E →
    HasNonCircularSec5TrialStageAt P a E N p →
    HasH5ExecutedClockPreservationAt P a E N p) ∧
  ∃ P : GenerationPresentation, IsP59RepairPresentation P ∧
    ∀ {k : ℕ} (a : GenerationInput k), IsGenerationInput a →
      ∃ (E : Sec5ExecutionTranscript k) (U : Set (GenerationParam k)),
        IsOpen U ∧ a.retained ⊆ U ∧ closure U ⊆ a.base ∧ IsCompact (closure U) ∧
        HasFixedRuleSec5Transcript P a E ∧ HasFamilyUniformSec5TranscriptV3 P a U E ∧
        ∀ p ∈ a.base, ∀ N : ℕ, HasH5ExecutedClockPreservationAt P a E N p

end ProjectiveTwistorEinsteinGerms.Cards
end
