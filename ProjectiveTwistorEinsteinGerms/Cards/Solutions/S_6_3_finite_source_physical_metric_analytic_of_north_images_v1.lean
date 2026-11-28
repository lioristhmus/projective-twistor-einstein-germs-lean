module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_source_physical_metric_analytic_of_north_images
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_central_stored_nine_covectors_from_image
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_marked_finite_physical_metric_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_north_spatial_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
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
private theorem finiteSourcePhysicalMetricAnalytic_of_northImages (centralStoredNineCovectorsFromImage : T_4_2_sky_branch → T_4_2_hit_estimates → T_4_2_sky_local → T_4_2_sky_basic → T_4_2_hit_atlas_core → T_4_2_ray_atlas_chart → T_6_3_central_stored_nine_covectors_from_image) (markedFinitePhysicalMetricAnalytic : T_6_3_marked_finite_physical_metric_analytic) (storedNorthSpatialSlice : T_6_3_stored_north_spatial_slice)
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
      IsPushedForwardSkies D (Y ε) (generationPhysicalRay P Λ L A ε) (normalized ε))
    (smalls : ∀ j : Fin 9, let d : ℂ × ℂ := nineDirectionGrid j
      ‖storedNorthOldAngle (Y 0) 0 ![d.1,d.2]‖ < D.directionRadius)
    (images : ∀ j : Fin 9, let d : ℂ × ℂ := nineDirectionGrid j
      storedNorthPhysicalPoint P (Y 0) (A.frame 0) (A.geodesic 0) A.chartRadius A.timeRadius
        0 ![d.1,d.2] ∈ storedMoser (Y 0) storedNorthChart false '' D.chart storedNorthChart) :
    ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => L.metric u.1 u.2 i j) (0,0) := by
  have fixed := stored.self_of_nhds
  have path := transport.1.self_of_nhds
  have analytic : IsNorthStorageAnalytic D (Y 0) :=
    storedNorthSpatialSlice regularity (p := (0 : GenerationParam 0)) (Set.mem_univ _)
      (ε := (0 : ℂ)) (mem_closedBall_zero_iff.mpr (by simp))
  have flat := centralStoredNineCovectorsFromImage branch est localBranch sky atlas changeChart
    P present D (Y 0) (normalized 0) (0 * Λ) (L.metric 0) (A.frame 0) (A.geodesic 0) (A.parallelTractor 0)
    A.ambientRadius A.chartRadius A.velocityBound A.timeRadius path.1 path.2.2 dom fixed.2.1
    center fixed.2.2.2.1 fixed.1 analytic smalls images
  exact markedFinitePhysicalMetricAnalytic P D Y L.metric (generationPhysicalRay P Λ L A 0) (normalized 0)
    dom center fixed.2.1 regularity (stored.mono fun _ h => h.2.2.1)
    A.frame A.geodesic A.ambientRadius A.chartRadius A.velocityBound A.timeRadius
    (transport.1.mono fun _ h => h.1) flat

/-- The card `T_6_3_finite_source_physical_metric_analytic_of_north_images`. -/
theorem S_6_3_finite_source_physical_metric_analytic_of_north_images_v1
    (h1 : T_6_3_central_stored_nine_covectors_from_image)
    (h2 : T_6_3_marked_finite_physical_metric_analytic)
    (h3 : T_6_3_stored_north_spatial_slice)
    (h4 : T_4_2_sky_branch)
    (h5 : T_4_2_hit_estimates)
    (h6 : T_4_2_sky_local)
    (h7 : T_4_2_sky_basic)
    (h8 : T_4_2_hit_atlas_core)
    (h9 : T_4_2_ray_atlas_chart) :
    T_6_3_finite_source_physical_metric_analytic_of_north_images := by
  unfold T_6_3_finite_source_physical_metric_analytic_of_north_images
  intro P present N Λ D L A Y normalized dom transport center regularity stored smalls images
  exact @finiteSourcePhysicalMetricAnalytic_of_northImages (fun _ _ _ _ _ _ => h1) h2 h3 h4 h5 h6 h7 h8 h9 P present N Λ D L A Y normalized dom transport center regularity stored smalls images

end ProjectiveTwistorEinsteinGerms.Cards
