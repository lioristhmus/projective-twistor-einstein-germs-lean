module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_assembly_interfaces_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_scalar_graph_action
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_2_nine_direction_grid
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric
open scoped Topology

/-- The jointly analytic metric is the physical L.metric from the very same
finite normalization. The remaining input about the nine directions is
membership of the actual selected residue hits in the stored Moser image. -/
def T_6_3_finite_source_physical_metric_analytic_of_north_images : Prop :=
  ∀ (P : GenerationPresentation), (IsGenerationPresentation P) → ∀ {N : ℕ}, ∀ {Λ : ℂ}, ∀ {D : GenerationDomains}, ∀ {L : FiniteSourceMetricLift}, ∀ {A : FinitePhysicalRayFlow}, ∀ (Y : ℂ → StoredRayTuple ℂ), ∀ (normalized : ℂ → RayTuple K5Chart), (HasCommonSkyBuffer D) → (IsLaunchFiniteMetricTransport N P Λ D L A) → (IsActualCentralStorage D (Y 0) (normalized 0)) → (∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s) → (∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L A ε)) D (Y ε) ∧
      IsLaunchChartNormalization P D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      IsPrescribedAuxiliaryMetric D (Y ε) (L.metric ε) ∧
      IsStoredRayGeometry D (Y ε) (normalized ε) ∧
      IsLaunchFreshStoredOptics P D (Y ε) (normalized ε) (L.metric ε) ∧
      IsActualCentralStorage D (Y ε) (normalized ε) ∧
      IsPushedForwardSkies D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε)) → (∀ j : Fin 9, let d : ℂ × ℂ := nineDirectionGrid j
      ‖storedNorthOldAngle (Y 0) 0 ![d.1,d.2]‖ < D.directionRadius) → (∀ j : Fin 9, let d : ℂ × ℂ := nineDirectionGrid j
      storedNorthPhysicalPoint P (Y 0) (A.frame 0) (A.geodesic 0) A.chartRadius A.timeRadius
        0 ![d.1,d.2] ∈ storedMoser (Y 0) storedNorthChart false '' D.chart storedNorthChart) → ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => L.metric u.1 u.2 i j) (0,0)

end ProjectiveTwistorEinsteinGerms.Cards
