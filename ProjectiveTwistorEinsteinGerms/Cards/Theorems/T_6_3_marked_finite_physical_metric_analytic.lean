module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_assembly_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_2_nine_direction_grid
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter FixedTangent CoordinateFields
open scoped Topology

/-- The stored central marking, stored density normalization, and joint chart
regularity provide the coordinate hypotheses used in physical metric descent. -/
def T_6_3_marked_finite_physical_metric_analytic : Prop :=
  ∀ (P : GenerationPresentation), ∀ (D : GenerationDomains), ∀ (Y : ℂ → StoredRayTuple ℂ), ∀ (g : ℂ → MetricField), ∀ (physical : RayTuple K5Chart), ∀ (normalized : RayTuple K5Chart), (HasCommonSkyBuffer D) → (IsActualCentralStorage D (Y 0) normalized) → (IsLaunchChartNormalization P D (Y 0) physical normalized) → (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s) → (∀ᶠ ε in 𝓝 (0 : ℂ), IsPrescribedAuxiliaryMetric D (Y ε) (g ε)) → ∀ (F : ℂ → MPt → Matrix Index Index ℂ), ∀ (γ : ℂ → MPt → MPt → ℂ → MPt), ∀ (ρ : ℝ), ∀ (R : ℝ), ∀ (K : ℝ), ∀ (T : ℝ), (∀ᶠ ε in 𝓝 (0 : ℂ), IsHitFlowData (g ε) (F ε) (γ ε) ρ R K T) → (∀ j i, nineSpinEntries (nineGraphCovectors (fun x q => Y 0 (.graph (false,false)) (x,q)) 0 j) i =
      algebraMap ℚ ℂ (nineFlatCovectors j i)) → ∀ i j, AnalyticAt ℂ (fun z : ℂ × MPt => g z.1 z.2 i j) (0,0)

end ProjectiveTwistorEinsteinGerms.Cards
