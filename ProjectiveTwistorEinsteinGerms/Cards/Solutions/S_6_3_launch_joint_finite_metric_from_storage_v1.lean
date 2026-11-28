module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_source_physical_metric_analytic_of_zero_direction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_marked_stored_north_angle_eq_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_submersion
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter

open scoped Topology

/-- Block TC: successor copy of `finiteSourcePhysicalMetricAnalytic_from_storage`
(moser-field/finite-analytic-v007) on the successor amplitude germ.
Joint analyticity of the actual physical metric of the same finite
normalizer witness, from its stored charts and the canonical physical
incidence. The branch at zero is determined by the four evaluations, and
the connected direction ball supplies the prescribed nine sample rays. -/
private theorem launchFiniteSourcePhysicalMetricAnalytic_from_storage (finiteSourcePhysicalMetricAnalytic_of_zeroDirection : T_4_2_sky_branch → T_4_2_hit_estimates → T_4_2_sky_local → T_4_2_sky_basic → T_4_2_hit_atlas_core → T_4_2_ray_atlas_chart → T_6_3_finite_source_physical_metric_analytic_of_zero_direction) (markedStoredNorthAngle_eq_zero : T_4_2_sky_submersion → T_6_3_marked_stored_north_angle_eq_zero)
    (submersion : T_4_2_sky_submersion)
    (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates) (localBranch : T_4_2_sky_local)
    (sky : T_4_2_sky_basic) (atlas : T_4_2_hit_atlas_core) (changeChart : T_4_2_ray_atlas_chart)
    (P : GenerationPresentation) (present : IsGenerationPresentation P) {N : ℕ} {Λ : ℂ}
    {D : GenerationDomains}
    {L : FiniteSourceMetricLift} {A : FinitePhysicalRayFlow}
    (Y : ℂ → StoredRayTuple ℂ) (normalized : ℂ → RayTuple K5Chart)
    (dom : HasCommonSkyBuffer D)
    (transport : IsLaunchFiniteMetricTransport N P Λ D L A)
    (center : IsActualCentralStorage D (Y 0) (normalized 0))
    (regularity : ∀ s, StoredRayAnalyticOn (Set.univ : Set (GenerationParam 0)) 0 D (fun _ => Y) s)
    (stored : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsPrescribedMoser P (generationRayForms (generationPhysicalRay P Λ L A ε)) D (Y ε) ∧
      IsLaunchChartNormalization P D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε) ∧
      IsPrescribedAuxiliaryMetric D (Y ε) (L.metric ε) ∧
      IsStoredRayGeometry D (Y ε) (normalized ε) ∧
      IsLaunchFreshStoredOptics P D (Y ε) (normalized ε) (L.metric ε) ∧
      IsActualCentralStorage D (Y ε) (normalized ε) ∧
      IsPushedForwardSkies D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε)) :
    ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => L.metric u.1 u.2 i j) (0,0) := by
  have path := transport.1.self_of_nhds
  have angle : storedNorthOldAngle (Y 0) 0 0 = 0 :=
    markedStoredNorthAngle_eq_zero submersion P present D Y (normalized 0)
      (0 * Λ) (L.metric 0) (A.frame 0) (A.geodesic 0) (A.parallelTractor 0)
      A.ambientRadius A.chartRadius A.velocityBound A.timeRadius path.1 path.2.2
      dom stored.self_of_nhds.2.1 center regularity
  have start : ‖storedNorthOldAngle (Y 0) 0 0‖ < D.directionRadius := by
    rw [angle,norm_zero]
    exact zero_lt_one.trans dom.2.1
  exact finiteSourcePhysicalMetricAnalytic_of_zeroDirection branch est localBranch sky atlas changeChart
    P present Y normalized dom transport center regularity stored start

private theorem launchJointFiniteMetricFromItsStorage_checked (finiteSourcePhysicalMetricAnalytic_of_zeroDirection : T_4_2_sky_branch → T_4_2_hit_estimates → T_4_2_sky_local → T_4_2_sky_basic → T_4_2_hit_atlas_core → T_4_2_ray_atlas_chart → T_6_3_finite_source_physical_metric_analytic_of_zero_direction) (markedStoredNorthAngle_eq_zero : T_4_2_sky_submersion → T_6_3_marked_stored_north_angle_eq_zero)
    (submersion : T_4_2_sky_submersion)
    (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates) (localBranch : T_4_2_sky_local)
    (sky : T_4_2_sky_basic) (atlas : T_4_2_hit_atlas_core) (changeChart : T_4_2_ray_atlas_chart) :
    LaunchJointFiniteMetricFromItsStorage := by
  intro P present N Λ D L A Y normalized dom transport center regularity stored
  exact (launchFiniteSourcePhysicalMetricAnalytic_from_storage finiteSourcePhysicalMetricAnalytic_of_zeroDirection markedStoredNorthAngle_eq_zero) submersion branch est localBranch sky atlas changeChart
    P present Y normalized dom transport center regularity stored

/-- The card `T_6_3_launch_joint_finite_metric_from_storage`. -/
theorem S_6_3_launch_joint_finite_metric_from_storage_v1
    (h1 : T_6_3_finite_source_physical_metric_analytic_of_zero_direction)
    (h2 : T_6_3_marked_stored_north_angle_eq_zero)
    (h3 : T_4_2_sky_submersion)
    (h4 : T_4_2_sky_branch)
    (h5 : T_4_2_hit_estimates)
    (h6 : T_4_2_sky_local)
    (h7 : T_4_2_sky_basic)
    (h8 : T_4_2_hit_atlas_core)
    (h9 : T_4_2_ray_atlas_chart) :
    T_6_3_launch_joint_finite_metric_from_storage := by
  unfold T_6_3_launch_joint_finite_metric_from_storage
  exact @launchJointFiniteMetricFromItsStorage_checked (fun _ _ _ _ _ _ => h1) (fun _ => h2) h3 h4 h5 h6 h7 h8 h9

end ProjectiveTwistorEinsteinGerms.Cards
