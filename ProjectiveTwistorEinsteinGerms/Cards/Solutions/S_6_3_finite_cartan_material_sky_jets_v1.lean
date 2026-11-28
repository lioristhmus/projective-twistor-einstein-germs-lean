module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_cartan_material_sky_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_connection_jets_eq_of_spatial_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_material_sky_jets_on_nearby_points
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_congr_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_spatial_taylor_slice_at_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_metric_coefficient_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_radial_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_family_geodesic_flow
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_ode_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_implicit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_osgood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_canonical_transverse_hit_jet
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import Mathlib.Analysis.ODE.Gronwall
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric

open scoped Topology

private theorem actualSliceCoeffJet (jetTrunc_congr_germ : T_6_3_jet_trunc_congr_germ) (spatialTaylorSlice_at_analytic : T_6_3_spatial_taylor_slice_at_analytic) (N : ℕ)
    (g : ℂ → MetricField) (H : ℂ → FormalNormalMetric.Metric ℂ)
    (read : ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ h, H ε = ActualMarkedMetricTaylor.matrixTaylor (g ε) h)
    (i j : Index) (b : Index →₀ ℕ) :
    jetTrunc N (fun ε => MvPowerSeries.coeff b (H ε i j)) =
      jetTrunc N (fun ε => MvPowerSeries.coeff b (spatialTaylorSlice (fun z => g z.1 z.2 i j) ε)) := by
  apply jetTrunc_congr_germ N
  filter_upwards [read] with ε he
  obtain ⟨h,hh⟩ := he
  simp only [hh, ActualMarkedMetricTaylor.matrixTaylor,
    spatialTaylorSlice_at_analytic (f := fun z : ℂ × Point => g z.1 z.2 i j) (ε := ε) (h i j)]

/-- Positive-order physical sky comparison for the actual finite source
and the actual original Cartan witness, before either Moser inverse or
four-point evaluation. The finite source supplies the spatial coefficients
of this exact L.metric and the same A supplies both finite selectors. -/
private theorem finiteCartanMaterialSkyJets (actualConnectionJets_eq_of_spatialTaylor : T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_jet_trunc_ring_hom → T_6_3_actual_connection_jets_eq_of_spatial_taylor) (actualMaterialSkyJets_on_nearbyPoints : T_4_1_family_radial_frame → T_4_2_family_geodesic_flow → T_4_2_geodesic_unique → T_6_jet_trunc_residue → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_jet_trunc_ring_hom → T_6_jet_trunc_inv → T_6_jet_coeff_clm_comp → T_6_jet_ode_congruent → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_holo_series_fderiv → T_4_2_hit_implicit → T_4_2_sky_branch_estimates → T_4_2_sky_branch → T_holo_osgood → T_6_3_canonical_transverse_hit_jet → T_6_jet_multivariate_comp_lift → T_6_jet_multivariate_comp_vec → T_6_3_actual_material_sky_jets_on_nearby_points) (jetTrunc_congr_germ : T_6_3_jet_trunc_congr_germ) (spatialTaylorSlice_at_analytic : T_6_3_spatial_taylor_slice_at_analytic)
    (formal : T_6_3_metric_coefficient_comparison)
    (familyFrame : T_4_1_family_radial_frame) (familyFlow : T_4_2_family_geodesic_flow)
    (unique : T_4_2_geodesic_unique) (res : T_6_jet_trunc_residue)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic) (mul : T_6_jet_trunc_ring_hom) (inv : T_6_jet_trunc_inv)
    (clm : T_6_jet_coeff_clm_comp) (ode : T_6_jet_ode_congruent)
    (coeff : T_6_3_taylor_coeff_bound) (series : T_6_3_taylor_hasSum)
    (tail : T_6_3_geometric_tail) (holoderiv : T_holo_series_fderiv)
    (hitImplicit : T_4_2_hit_implicit) (estimates : T_4_2_sky_branch_estimates)
    (branch : T_4_2_sky_branch) (osgood : T_holo_osgood)
    (transverse : T_6_3_canonical_transverse_hit_jet)
    (compLift : T_6_jet_multivariate_comp_lift) (compVec : T_6_jet_multivariate_comp_vec)
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {J : CartanMetricJets k}
    {D : GenerationDomains}
    {L : FiniteSourceMetricLift} {A : FinitePhysicalRayFlow}
    (p : GenerationParam k) (hp : p ∈ a.base)
    (hW : IsCartanGenerationWitness P a W) (hJ : IsCartanMetricJets a W J)
    (transport : IsLaunchFiniteMetricTransport N P (a.label p) D L A)
    (H : FormalNormalMetric.Metric (JetAlgebra N))
    (finite : IsFiniteGenerationMetric N (a.label p) (a.input p) H)
    (finiteRead : ∀ i j b, ∃ U : ℂ → FormalNormalMetric.Metric ℂ,
      (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ q, U ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) q) ∧
      MvPowerSeries.coeff b (H i j) = jetTrunc N (fun ε => MvPowerSeries.coeff b (U ε i j)))
    (analyticL : ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => L.metric u.1 u.2 i j) (0,0)) :
    ∃ α r : ℝ, 0 < α ∧ 0 < r ∧ ∀ i : K5Chart,
      let c := P.physicalChart i
      let f := fun q : MaterialSkyParameter ℂ =>
        skyBranch (A.frame q.1) (A.geodesic q.1) A.timeRadius A.chartRadius q.2.1 c q.2.2
      let g := fun q : MaterialSkyParameter ℂ =>
        skyBranch (W.frame p q.1) (W.geodesic p q.1) W.timeRadius W.chartRadius q.2.1 c q.2.2
      AnalyticOnNhd ℂ f (materialSkyDomain (ball 0 α) r) ∧
      AnalyticOnNhd ℂ g (materialSkyDomain (ball 0 α) r) ∧
      ∀ (x : Point) (z : ℂ × ℂ), ‖x‖ < r / 5 → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
        jetTruncVec N (fun ε => (f (ε,x,z)).1) = jetTruncVec N (fun ε => (g (ε,x,z)).1) ∧
        jetTrunc N (fun ε => (f (ε,x,z)).2.1) = jetTrunc N (fun ε => (g (ε,x,z)).2.1) ∧
        jetTrunc N (fun ε => (f (ε,x,z)).2.2) = jetTrunc N (fun ε => (g (ε,x,z)).2.2) := by
  have pos : 0 < W.Tb := zero_lt_one.trans hW.1
  have parent : 0 < W.Tin := pos.trans hW.2.1
  have analyticW (i j : Index) : AnalyticAt ℂ (fun u : ℂ × Point => W.metric p u.1 u.2 i j) (0,0) := by
    let ins := fun u : ℂ × Point => (p,u)
    have hi : AnalyticAt ℂ ins (0,0) := analyticAt_const.prod analyticAt_id
    exact (hW.2.2.2.1 i j (p,0,0) ⟨hp,mem_ball_self parent,mem_ball_self hW.2.2.1⟩).comp (f := ins) hi
  have entries {g : ℂ → MetricField}
      (a : ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => g u.1 u.2 i j) (0,0)) :
      ∀ᶠ u in 𝓝 ((0,0) : ℂ × Point),
        ∀ i j, AnalyticAt ℂ (fun v : ℂ × Point => g v.1 v.2 i j) u :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (a i j).eventually_analyticAt
  obtain ⟨b,hb,near⟩ := Metric.eventually_nhds_iff.mp ((entries analyticL).and (entries analyticW))
  have both (u : ℂ × Point) (hu : u ∈ ball (0 : ℂ) b ×ˢ ball (0 : Point) b) := near (y := u) (by
    rw [Prod.dist_eq]
    exact max_lt hu.1 hu.2)
  have jointL (i j : Index) :
      AnalyticOnNhd ℂ (fun u : ℂ × Point => L.metric u.1 u.2 i j) (ball 0 b ×ˢ ball 0 b) :=
    fun u hu => (both u hu).1 i j
  have jointW (i j : Index) :
      AnalyticOnNhd ℂ (fun u : ℂ × Point => W.metric p u.1 u.2 i j) (ball 0 b ×ˢ ball 0 b) :=
    fun u hu => (both u hu).2 i j
  obtain ⟨⟨cm,cn,ce,cr⟩,U,cartanSlice,cartanRead⟩ := hJ N p hp
  obtain ⟨fm,fn,fe,fr⟩ := finite
  have formalEq := formal N (JetAlgebra N) (AlgHom.id ℂ (JetAlgebra N))
    (generationFormalLambda N (a.label p)) (J N p) H cm cn ce fm fn fe (fun r h => (fr r h).trans (cr r h).symm)
  have sliceEq (i j : Index) (d : Index →₀ ℕ) :
      jetTrunc N (fun ε => MvPowerSeries.coeff d (spatialTaylorSlice (fun u => L.metric u.1 u.2 i j) ε)) =
        jetTrunc N (fun ε => MvPowerSeries.coeff d (spatialTaylorSlice (fun u => W.metric p u.1 u.2 i j) ε)) := by
    obtain ⟨V,hV,read⟩ := finiteRead i j d
    exact ((actualSliceCoeffJet jetTrunc_congr_germ spatialTaylorSlice_at_analytic) N _ V hV i j d).symm.trans
      (read.symm.trans ((formalEq i j d).trans
        ((cartanRead i j d).trans ((actualSliceCoeffJet jetTrunc_congr_germ spatialTaylorSlice_at_analytic) N _ U cartanSlice i j d))))
  have dataL := transport.1.mono fun _ h => h.1
  have close : ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ closedBall (0 : ℂ) W.Tb := closedBall_mem_nhds 0 pos
  have dataW := close.mono fun ε h => (hW.2.2.2.2.2 p hp ε h).2.2.2.1
  have det {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
      {ρ R K T : ℝ} (flow : IsHitFlowData g F γ ρ R K T) : (g 0).det ≠ 0 := by
    have hρ := flow.1.trans flow.2.2.1
    exact (flow.2.2.2.2.1 0 (by simpa only [norm_zero] using hρ)).2.2
  have conn := actualConnectionJets_eq_of_spatialTaylor commute reads basic mul N L.metric (W.metric p)
    isOpen_ball (mem_ball_self hb) hb jointL jointW (det dataL.self_of_nhds) (det dataW.self_of_nhds) sliceEq
  obtain ⟨α,r,ha,hr,sky⟩ := actualMaterialSkyJets_on_nearbyPoints familyFrame familyFlow unique res
    commute reads basic mul inv clm ode coeff series tail holoderiv hitImplicit estimates branch osgood
    transverse compLift compVec N L.metric (W.metric p) A.frame (W.frame p) A.geodesic (W.geodesic p)
    dataL dataW analyticL analyticW conn
  exact ⟨α,r,ha,hr,fun i => sky (P.physicalChart i)⟩

/-- The card `T_6_3_finite_cartan_material_sky_jets`. -/
theorem S_6_3_finite_cartan_material_sky_jets_v1
    (h1 : T_6_3_actual_connection_jets_eq_of_spatial_taylor)
    (h2 : T_6_3_actual_material_sky_jets_on_nearby_points)
    (h3 : T_6_3_jet_trunc_congr_germ)
    (h4 : T_6_3_spatial_taylor_slice_at_analytic)
    (h5 : T_6_3_metric_coefficient_comparison)
    (h6 : T_4_1_family_radial_frame)
    (h7 : T_4_2_family_geodesic_flow)
    (h8 : T_4_2_geodesic_unique)
    (h9 : T_6_jet_trunc_residue)
    (h10 : T_6_amp_coeff_spatial_deriv)
    (h11 : T_6_jet_coeff_trunc_formula)
    (h12 : T_5_jet_coeff_basic)
    (h13 : T_6_jet_trunc_ring_hom)
    (h14 : T_6_jet_trunc_inv)
    (h15 : T_6_jet_coeff_clm_comp)
    (h16 : T_6_jet_ode_congruent)
    (h17 : T_6_3_taylor_coeff_bound)
    (h18 : T_6_3_taylor_hasSum)
    (h19 : T_6_3_geometric_tail)
    (h20 : T_holo_series_fderiv)
    (h21 : T_4_2_hit_implicit)
    (h22 : T_4_2_sky_branch_estimates)
    (h23 : T_4_2_sky_branch)
    (h24 : T_holo_osgood)
    (h25 : T_6_3_canonical_transverse_hit_jet)
    (h26 : T_6_jet_multivariate_comp_lift)
    (h27 : T_6_jet_multivariate_comp_vec) :
    T_6_3_finite_cartan_material_sky_jets := by
  unfold T_6_3_finite_cartan_material_sky_jets
  intro k N P a W J D L A p hp hW hJ transport H finite finiteRead analyticL
  exact @finiteCartanMaterialSkyJets (fun _ _ _ _ => h1) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h2) h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h27 k N P a W J D L A p hp hW hJ transport H finite finiteRead analyticL

end ProjectiveTwistorEinsteinGerms.Cards
