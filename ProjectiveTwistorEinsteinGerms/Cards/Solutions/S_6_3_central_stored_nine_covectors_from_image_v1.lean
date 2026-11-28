module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_central_stored_nine_covectors_from_image
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_north_inverse_from_center_image
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_central_stored_nine_covectors
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_central_stored_north_physical_continuous
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_moser_inverse_on_central_image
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

open FixedTangent PlaneWaves CoordinateFields Filter

open scoped Topology

/-- The actual central physical image condition suffices for the right
inverse used by the north–north scalar graph. The local inverse is the
same stored Moser inverse, restricted to the image of a singleton. -/
private theorem actualNorthInverseFromPhysicalCenter (actualNorthInverseFromCenterImage : T_6_3_actual_north_inverse_from_center_image) (centralStoredNorthPhysicalContinuous : T_4_2_sky_basic → T_4_2_hit_atlas_core → T_4_2_ray_atlas_chart → T_6_3_central_stored_north_physical_continuous) (storedMoserInverseOnCentralImage : T_6_3_stored_moser_inverse_on_central_image)
    (sky : T_4_2_sky_basic) (atlas : T_4_2_hit_atlas_core) (changeChart : T_4_2_ray_atlas_chart)
    (P : GenerationPresentation) (D : GenerationDomains) (Y : StoredRayTuple ℂ)
    (S : RayTuple K5Chart) (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ R K T : ℝ) (data : IsHitFlowData g F γ ρ R K T)
    (tr : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (dom : HasCommonSkyBuffer D)
    (stored : IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T) S)
    (center : IsActualCentralStorage D Y S) (geom : IsStoredRayGeometry D Y S)
    (moser : IsPrescribedMoser P
      (generationRayForms (generationRayTupleWithFrame P Λ g F γ A R T)) D Y)
    (reg : IsNorthStorageAnalytic D Y)
    (q : K5Dir) (hq : ‖q‖ < D.directionRadius)
    (small : ‖storedNorthOldAngle Y 0 q‖ < D.directionRadius)
    (image : storedNorthPhysicalPoint P Y F γ R T 0 q ∈
      storedMoser Y storedNorthChart false '' D.chart storedNorthChart) :
    IsActualNorthInverse P Y F γ R T q := by
  have continuous := centralStoredNorthPhysicalContinuous sky atlas changeChart P D Y S Λ g F γ A
    ρ R K T data tr dom stored center reg q hq
  apply actualNorthInverseFromCenterImage P D Y S Λ g F γ A R T dom stored center moser q hq small image continuous
  intro z hz hsky
  obtain ⟨_, _, _, opened, _, forwardCore, _, _, _, _, parents⟩ := dom
  let M := storedMoser Y storedNorthChart false
  let α := generationRayForms (generationRayTupleWithFrame P Λ g F γ A R T)
  have hM : AnalyticAt ℂ M z := by
    apply analyticAt_pi_iff.mpr
    intro s
    exact reg.2.2 s z ((parents _).2.2.1 (forwardCore _ _ hz))
  have model : ∀ u ∈ ({z} : Set P9Pt), u ∈ D.chart storedNorthChart ∧ ModelSkyIn D u := by
    intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    exact ⟨hz, hsky⟩
  have analytic : ∀ u ∈ ({z} : Set P9Pt), AnalyticAt ℂ M u := by
    intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    exact hM
  obtain ⟨V, hV, imageSubset, _, inverse, _⟩ :=
    storedMoserInverseOnCentralImage P D Y S α storedNorthChart {z} geom center moser
      (opened storedNorthChart) isCompact_singleton model analytic
  have target : M z ∈ V := imageSubset (Set.mem_image_of_mem M (Set.mem_singleton z))
  filter_upwards [hV.mem_nhds target] with w hw
  exact inverse hw

/-- For the actual already stored tuple, the nine center memberships supply
the literal nine-direction covectors with no additional inverse or
regularity premise on the moving physical hit points. -/
private theorem centralStoredNineCovectorsFromImage (actualNorthInverseFromCenterImage : T_6_3_actual_north_inverse_from_center_image) (centralStoredNineCovectors : T_4_2_sky_branch → T_4_2_hit_estimates → T_4_2_sky_local → T_6_3_central_stored_nine_covectors) (centralStoredNorthPhysicalContinuous : T_4_2_sky_basic → T_4_2_hit_atlas_core → T_4_2_ray_atlas_chart → T_6_3_central_stored_north_physical_continuous) (storedMoserInverseOnCentralImage : T_6_3_stored_moser_inverse_on_central_image)
    (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates) (localBranch : T_4_2_sky_local)
    (sky : T_4_2_sky_basic) (atlas : T_4_2_hit_atlas_core) (changeChart : T_4_2_ray_atlas_chart)
    (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (D : GenerationDomains) (Y : StoredRayTuple ℂ) (normalized : RayTuple K5Chart)
    (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ R K T : ℝ) (data : IsHitFlowData g F γ ρ R K T)
    (tr : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (dom : HasCommonSkyBuffer D)
    (stored : IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T) normalized)
    (center : IsActualCentralStorage D Y normalized)
    (geom : IsStoredRayGeometry D Y normalized)
    (moser : IsPrescribedMoser P
      (generationRayForms (generationRayTupleWithFrame P Λ g F γ A R T)) D Y)
    (analytic : IsNorthStorageAnalytic D Y)
    (smalls : ∀ j : Fin 9, let d : ℂ × ℂ := nineDirectionGrid j
      ‖storedNorthOldAngle Y 0 ![d.1, d.2]‖ < D.directionRadius)
    (images : ∀ j : Fin 9, let d : ℂ × ℂ := nineDirectionGrid j
      storedNorthPhysicalPoint P Y F γ R T 0 ![d.1, d.2] ∈
        storedMoser Y storedNorthChart false '' D.chart storedNorthChart) :
    ∀ j i, nineSpinEntries (nineGraphCovectors
      (fun x q => Y (.graph (false, false)) (x, q)) 0 j) i =
      algebraMap ℚ ℂ (nineFlatCovectors j i) := by
  apply centralStoredNineCovectors branch est localBranch P present D Y normalized Λ g F γ A ρ R K T
    data tr dom stored center geom analytic smalls
  intro j
  let d : ℂ × ℂ := nineDirectionGrid j
  let q : K5Dir := ![d.1, d.2]
  have hq : ‖q‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro l
    fin_cases j <;> fin_cases l <;> norm_num [q, d, nineDirectionGrid]
  exact (actualNorthInverseFromPhysicalCenter actualNorthInverseFromCenterImage centralStoredNorthPhysicalContinuous storedMoserInverseOnCentralImage) sky atlas changeChart P D Y normalized Λ g F γ A ρ R K T
    data tr dom stored center geom moser analytic q (hq.trans_lt dom.2.1) (smalls j) (images j)

/-- The card `T_6_3_central_stored_nine_covectors_from_image`. -/
theorem S_6_3_central_stored_nine_covectors_from_image_v1
    (h1 : T_6_3_actual_north_inverse_from_center_image)
    (h2 : T_6_3_central_stored_nine_covectors)
    (h3 : T_6_3_central_stored_north_physical_continuous)
    (h4 : T_6_3_stored_moser_inverse_on_central_image)
    (h5 : T_4_2_sky_branch)
    (h6 : T_4_2_hit_estimates)
    (h7 : T_4_2_sky_local)
    (h8 : T_4_2_sky_basic)
    (h9 : T_4_2_hit_atlas_core)
    (h10 : T_4_2_ray_atlas_chart) :
    T_6_3_central_stored_nine_covectors_from_image := by
  unfold T_6_3_central_stored_nine_covectors_from_image
  intro P present D Y normalized Λ g F γ A ρ R K T data tr dom stored center geom moser analytic smalls images
  exact @centralStoredNineCovectorsFromImage h1 (fun _ _ _ => h2) (fun _ _ _ => h3) h4 h5 h6 h7 h8 h9 h10 P present D Y normalized Λ g F γ A ρ R K T data tr dom stored center geom moser analytic smalls images

end ProjectiveTwistorEinsteinGerms.Cards
