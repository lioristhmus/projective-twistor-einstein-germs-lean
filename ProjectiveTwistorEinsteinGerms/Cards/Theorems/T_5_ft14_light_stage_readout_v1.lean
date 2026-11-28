module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_ft14_readout_defs_v1

/-!
# Unconditional light stage readout and geometric tube fit (Section 5, v1)
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Bundles unconditional `FT14LightStageReadoutSpec` and `ft14_stageChartFit_of_tube`. -/
def T_5_ft14_light_stage_readout_v1 : Prop :=
  FT14LightStageReadoutSpec ∧
  (∀ {N : ℕ} {P : GenerationPresentation} (C : GenerationStage (N + 1)) {r_pt r_dir δ R' : ℝ},
    IsGenerationPresentation P → IsFiniteContactStage C →
    (∀ i j, P.independent i j → ∀ z ∈ C.overlap i j, ∀ q,
      C.point i j z q = generationPointFromLog (N + 1) (C.logCoeff i j) i j z q) →
    1 < r_dir → FT4OverlapInAnnulus C r_dir →
    0 < δ → 1 < R' → R' ≤ r_dir →
    (∀ i, C.chart i ⊆ k5Tube δ R') →
    (1 + R') * δ + 2 * ((2 + R') * δ) * R' ^ 2 < r_pt →
    FT14LightStageChartFit C r_pt r_dir ((2 + R') * δ))

end ProjectiveTwistorEinsteinGerms.Cards
