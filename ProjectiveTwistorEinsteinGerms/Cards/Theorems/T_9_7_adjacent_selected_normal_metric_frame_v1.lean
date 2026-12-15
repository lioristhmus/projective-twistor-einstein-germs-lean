module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_section_spin_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_finite_source_interfaces_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter
open scoped Topology

/-- The actual two successive normal metrics and radial frames of the same
finite source agree through the lower amplitude degree via the same Cartan
metric and frame. Both finite witnesses are kept. -/
def T_9_7_adjacent_selected_normal_metric_frame_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k)
    (E : Sec5ExecutionTranscript k) (F : FiniteGenerationNormalization k)
    (W : CartanGenerationWitness k) (J : CartanMetricJets k)
    (N : ℕ) (p : GenerationParam k) (L L' : FiniteSourceMetricLift)
    (A A' : FinitePhysicalRayFlow) (S S' : ℂ → RayTuple K5Chart)
    (Y Y' : ℂ → StoredRayTuple ℂ),
    IsGenerationPresentation P → IsCartanGenerationWitness P a W → IsCartanMetricJets a W J →
    IsFullFiniteSourceNormalizationV2 P a E F → p ∈ F.nearby →
    IsFiniteSixComponentProlongationWitness P a E F N p L A S Y →
    IsFiniteSixComponentProlongationWitness P a E F (N + 1) p L' A' S' Y' →
    ∃ r : ℝ, 0 < r ∧
      let U := ball (0 : ℂ) r ×ˢ ball (0 : Point) r
      (∀ i j : Index,
        AnalyticOnNhd ℂ (fun u : ℂ × Point => L.metric u.1 u.2 i j) U ∧
        AnalyticOnNhd ℂ (fun u : ℂ × Point => L'.metric u.1 u.2 i j) U ∧
        AnalyticOnNhd ℂ (fun u : ℂ × Point => A.frame u.1 u.2 i j) U ∧
        AnalyticOnNhd ℂ (fun u : ℂ × Point => A'.frame u.1 u.2 i j) U) ∧
      ∀ x ∈ ball (0 : Point) r, ∀ i j : Index,
        jetTrunc N (fun ε => L.metric ε x i j) = jetTrunc N (fun ε => L'.metric ε x i j) ∧
        jetTrunc N (fun ε => A.frame ε x i j) = jetTrunc N (fun ε => A'.frame ε x i j)

end ProjectiveTwistorEinsteinGerms.Cards

end
