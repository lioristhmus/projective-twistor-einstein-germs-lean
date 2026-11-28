module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_source_physical_metric_analytic_of_zero_direction
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_central_marked_sky_angle
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_source_physical_metric_analytic_of_north_images
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_north_spatial_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_local
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_ray_atlas_chart
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric

open scoped Topology

private theorem storedNorthDirection_in_modelTube (centralMarkedSkyAngle : T_4_2_sky_branch → T_4_2_hit_estimates → T_4_2_central_marked_sky_angle)
    (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates)
    (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (D : GenerationDomains) (Y : StoredRayTuple ℂ) (S : RayTuple K5Chart)
    (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ R K T : ℝ) (data : IsHitFlowData g F γ ρ R K T)
    (tr : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (dom : HasCommonSkyBuffer D)
    (stored : IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T) S)
    (center : IsActualCentralStorage D Y S) (geom : IsStoredRayGeometry D Y S)
    (q : K5Dir) (hq : ‖q‖ < D.directionRadius) (small : ‖storedNorthOldAngle Y 0 q‖ < D.directionRadius) :
    storedNorthOldAngle Y 0 q = -(q 0,q 1) ∧
    storedNorthPhysicalPoint P Y F γ R T 0 q ∈
      storedMoser Y storedNorthChart false '' D.chart storedNorthChart := by
  let i := storedNorthChart
  let e := P.physicalChart
  let u := storedNorthOldAngle Y 0 q
  let w := storedNorthPhysicalPoint P Y F γ R T 0 q
  let z : P9Pt := ![0,0,-u.1,0,-u.2]
  let J := storedMoser Y i true
  let φ := hitTransition F γ T R e
  have h₁ : ‖-u.1‖ < D.directionRadius := by simpa only [norm_neg] using (norm_fst_le u).trans_lt small
  have h₂ : ‖-u.2‖ < D.directionRadius := by simpa only [norm_neg] using (norm_snd_le u).trans_lt small
  have model : ModelSkyIn D z := ⟨⟨rfl,rfl,rfl⟩,h₁,h₂⟩
  have inChart : z ∈ D.chart i := by
    obtain ⟨δ,hδ,tube⟩ := dom.2.2.2.2.1
    exact tube i ⟨by simpa [z] using hδ,by simpa [z] using hδ,by simpa [z] using hδ,h₁,h₂⟩
  obtain ⟨U, O, ψ, α, μ, Q, G, H, I, V, B⟩ := S
  obtain ⟨_,X0,_,_,_,moser0,_⟩ := center
  obtain ⟨_,_,atPoint⟩ := stored
  obtain ⟨old,_,_,_,_,_,jet⟩ := (atPoint 0 (mem_ball_self dom.1)).2.2.2.2 i q hq
  rw [X0] at old
  have real : w = atlasCoord φ (skyFamily F γ T R e 0 (e i).1 (e i).2 u) i := by
    simp only [w,storedNorthPhysicalPoint,X0,φ,e,i,u]
  have coords := centralMarkedSkyAngle branch est e i g F γ ρ R K T data φ tr u old
  have atW : hitBase (e i) w = 0 ∧ u = hitDir w := by
    rw [real]
    exact coords
  have flatChart : e i = (true,true) := present.2.2.2.1 i
  have base := atW.1
  rw [flatChart] at base
  have b₀ := congrFun base (p1Other true,p1Hat true)
  have b₁ := congrFun base (p1Hat true,p1Other true)
  have b₂ := congrFun base (p1Other true,p1Other true)
  simp [hitBase,p1Other,p1Hat] at b₀ b₁ b₂
  have b₃ : u.1 = w 3 := congrArg Prod.fst atW.2
  have b₄ : u.2 = w 4 := congrArg Prod.snd atW.2
  have exactW : w = generationFlatToPhysical z := by
    funext j
    fin_cases j <;> simp [generationFlatToPhysical,z,b₀,b₁,b₂,b₃.symm,b₄.symm]
  have fixed := moser0 i z (geom.1 ▸ inChart) model
  have jFlat : J w = z := by
    rw [exactW]
    exact fixed.2.1
  have jNorm : J w = k5Jet1 (fun q' => Y (.graph i) (0, q')) q := jet
  have solve := jFlat.symm.trans jNorm
  have e₀ : -u.1 = q 0 := by simpa [z, k5Jet1] using congrFun solve 2
  have e₁ : -u.2 = q 1 := by simpa [z, k5Jet1] using congrFun solve 4
  refine ⟨Prod.ext ?_ ?_,⟨z,inChart,fixed.1.trans exactW.symm⟩⟩
  · simpa only [u,Prod.fst_neg,neg_neg] using congrArg (fun a : ℂ => -a) e₀
  · simpa only [u,Prod.snd_neg,neg_neg] using congrArg (fun a : ℂ => -a) e₁

/-- A single old direction at the zero angle places the entire central
physical sky of the north chart in the forward Moser image. The angle is
then forced on the connected stored direction ball by analyticity. -/
private theorem storedNorthCenters_of_zeroDirection (centralMarkedSkyAngle : T_4_2_sky_branch → T_4_2_hit_estimates → T_4_2_central_marked_sky_angle)
    (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates)
    (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (D : GenerationDomains) (Y : StoredRayTuple ℂ) (S : RayTuple K5Chart)
    (Λ : ℂ) (g : MetricField) (F : Point → Matrix Index Index ℂ)
    (γ : Point → Point → ℂ → Point) (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ R K T : ℝ) (data : IsHitFlowData g F γ ρ R K T)
    (tr : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (dom : HasCommonSkyBuffer D)
    (stored : IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ g F γ A R T) S)
    (center : IsActualCentralStorage D Y S) (geom : IsStoredRayGeometry D Y S)
    (regular : IsNorthStorageAnalytic D Y)
    (zeroDirection : ‖storedNorthOldAngle Y 0 0‖ < D.directionRadius) :
    ∀ q : K5Dir, ‖q‖ < D.directionRadius →
      storedNorthOldAngle Y 0 q = -(q 0,q 1) ∧
      ‖storedNorthOldAngle Y 0 q‖ < D.directionRadius ∧
      storedNorthPhysicalPoint P Y F γ R T 0 q ∈
        storedMoser Y storedNorthChart false '' D.chart storedNorthChart := by
  let U := ball (0 : K5Dir) D.directionRadius
  let old := storedNorthOldAngle Y 0
  let model := fun q : K5Dir => -(q 0,q 1)
  have hp : 0 < D.directionRadius := zero_lt_one.trans dom.2.1
  have hz : (0 : K5Dir) ∈ U := mem_ball_self hp
  have domain := dom
  obtain ⟨hPoint,_,_,_,_,_,_,cores,_,_,parents⟩ := domain
  have coeff (s : Fin 2) : AnalyticOnNhd ℂ (fun q => Y (.graphDirectionInverse storedNorthChart s) (0,q)) U := by
    intro q hq
    have hc := (cores 0 (mem_ball_self hPoint)).2.2 storedNorthChart q (mem_ball_zero_iff.mp hq)
    have hn : (0,q) ∈ D.parent (.graphDirectionInverse storedNorthChart s) :=
      (parents _).2.2.1 (hc.2.2 s)
    exact (regular.2.1 s (0,q) hn).comp (f := fun q => ((0 : MPt),q)) (analyticAt_const.prod analyticAt_id)
  have hOld : AnalyticOnNhd ℂ old U := fun q hq => (coeff 0 q hq).prod (coeff 1 q hq)
  have hModel : AnalyticOnNhd ℂ model U := by
    intro q _
    exact (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt q).prod
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt q)).neg
  have nearSmall : ∀ᶠ q in 𝓝 (0 : K5Dir), ‖old q‖ < D.directionRadius :=
    ContinuousAt.eventually_lt (hOld 0 hz).continuousAt.norm continuousAt_const zeroDirection
  have first : old =ᶠ[𝓝 0] model := by
    filter_upwards [isOpen_ball.mem_nhds hz,nearSmall] with q hq hu
    exact ((storedNorthDirection_in_modelTube centralMarkedSkyAngle) branch est P present D Y S Λ g F γ A ρ R K T data tr
      dom stored center geom q (mem_ball_zero_iff.mp hq) hu).1
  have all := hOld.eqOn_of_preconnected_of_eventuallyEq hModel
    (convex_ball (0 : K5Dir) D.directionRadius).isPreconnected hz first
  intro q hq
  have eq : old q = model q := all (mem_ball_zero_iff.mpr hq)
  have small : ‖old q‖ < D.directionRadius := by
    rw [eq]
    change ‖-(q 0,q 1)‖ < D.directionRadius
    rw [norm_neg,Prod.norm_def]
    exact max_lt ((norm_le_pi_norm q 0).trans_lt hq) ((norm_le_pi_norm q 1).trans_lt hq)
  have both := (storedNorthDirection_in_modelTube centralMarkedSkyAngle) branch est P present D Y S Λ g F γ A ρ R K T data tr
    dom stored center geom q hq small
  exact ⟨both.1, small, both.2⟩

/-- Supply joint regularity of the very same finite physical metric from
the single central old-direction check, using the nine prescribed samples. -/
private theorem finiteSourcePhysicalMetricAnalytic_of_zeroDirection (centralMarkedSkyAngle : T_4_2_sky_branch → T_4_2_hit_estimates → T_4_2_central_marked_sky_angle) (finiteSourcePhysicalMetricAnalytic_of_northImages : T_4_2_sky_branch → T_4_2_hit_estimates → T_4_2_sky_local → T_4_2_sky_basic → T_4_2_hit_atlas_core → T_4_2_ray_atlas_chart → T_6_3_finite_source_physical_metric_analytic_of_north_images) (storedNorthSpatialSlice : T_6_3_stored_north_spatial_slice)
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
    (zeroDirection : ‖storedNorthOldAngle (Y 0) 0 0‖ < D.directionRadius) :
    ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => L.metric u.1 u.2 i j) (0,0) := by
  have fixed := stored.self_of_nhds
  have path := transport.1.self_of_nhds
  have analytic : IsNorthStorageAnalytic D (Y 0) :=
    storedNorthSpatialSlice regularity (p := (0 : GenerationParam 0)) (Set.mem_univ _)
      (ε := (0 : ℂ)) (mem_closedBall_zero_iff.mpr (by simp))
  have images := (storedNorthCenters_of_zeroDirection centralMarkedSkyAngle) branch est P present D (Y 0) (normalized 0)
    (0 * Λ) (L.metric 0) (A.frame 0) (A.geodesic 0) (A.parallelTractor 0)
    A.ambientRadius A.chartRadius A.velocityBound A.timeRadius path.1 path.2.2
    dom fixed.2.1 center fixed.2.2.2.1 analytic zeroDirection
  apply finiteSourcePhysicalMetricAnalytic_of_northImages branch est localBranch sky atlas changeChart
    P present Y normalized dom transport center regularity stored
  · intro j
    let d : ℂ × ℂ := nineDirectionGrid j
    let q : K5Dir := ![d.1,d.2]
    have small : ‖q‖ ≤ 1 := by
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro s
      fin_cases j <;> fin_cases s <;> norm_num [q,d,nineDirectionGrid]
    exact (images q (small.trans_lt dom.2.1)).2.1
  intro j
  let d : ℂ × ℂ := nineDirectionGrid j
  let q : K5Dir := ![d.1,d.2]
  have small : ‖q‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro s
    fin_cases j <;> fin_cases s <;> norm_num [q,d,nineDirectionGrid]
  exact (images q (small.trans_lt dom.2.1)).2.2

/-- The card `T_6_3_finite_source_physical_metric_analytic_of_zero_direction`. -/
theorem S_6_3_finite_source_physical_metric_analytic_of_zero_direction_v1
    (h1 : T_4_2_central_marked_sky_angle)
    (h2 : T_6_3_finite_source_physical_metric_analytic_of_north_images)
    (h3 : T_6_3_stored_north_spatial_slice)
    (h4 : T_4_2_sky_branch)
    (h5 : T_4_2_hit_estimates)
    (h6 : T_4_2_sky_local)
    (h7 : T_4_2_sky_basic)
    (h8 : T_4_2_hit_atlas_core)
    (h9 : T_4_2_ray_atlas_chart) :
    T_6_3_finite_source_physical_metric_analytic_of_zero_direction := by
  unfold T_6_3_finite_source_physical_metric_analytic_of_zero_direction
  intro P present N Λ D L A Y normalized dom transport center regularity stored zeroDirection
  exact @finiteSourcePhysicalMetricAnalytic_of_zeroDirection (fun _ _ => h1) (fun _ _ _ _ _ _ => h2) h3 h4 h5 h6 h7 h8 h9 P present N Λ D L A Y normalized dom transport center regularity stored zeroDirection

end ProjectiveTwistorEinsteinGerms.Cards
