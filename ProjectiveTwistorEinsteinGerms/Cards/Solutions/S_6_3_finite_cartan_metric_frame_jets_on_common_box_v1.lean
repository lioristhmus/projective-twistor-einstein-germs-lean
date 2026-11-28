module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_cartan_metric_frame_jets_on_common_box
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_actual_radial_frame_joint_of_metric_at_mark
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_connection_jets_eq_of_spatial_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_radial_frame_jets_eq_of_connection_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_amplitude_metric_entry_germ_eq_of_taylor
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_jet_trunc_congr_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_spatial_taylor_slice_at_analytic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_metric_coefficient_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_radial_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_ode_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_fderiv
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

open GenericAnalyticGeodesic (inverseField)

open scoped Topology

private theorem sliceCoeffJet_of_actualTaylor (jetTrunc_congr_germ : T_6_3_jet_trunc_congr_germ) (spatialTaylorSlice_at_analytic : T_6_3_spatial_taylor_slice_at_analytic) (N : ℕ)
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

private theorem fieldEntries_analyticNear
    {g : ℂ → Point → Matrix Index Index ℂ}
    (a : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0,0)) :
    ∀ᶠ z in 𝓝 ((0,0) : ℂ × Point),
      ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => g u.1 u.2 i j) z :=
  Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (a i j).eventually_analyticAt

/-- On one amplitude and spatial box the original finite and Cartan metric
and radial frame entries are jointly analytic. At each fixed point in the
spatial ball the amplitude jets of both actual fields agree. The inputs
are the exact formal metric reads of the two physical families. -/
private theorem finiteCartanMetricFrameJets_on_commonBox (actualRadialFrameJoint_of_metricAt_mark : T_4_1_family_radial_frame → T_4_2_actual_radial_frame_joint_of_metric_at_mark) (actualConnectionJets_eq_of_spatialTaylor : T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_jet_trunc_ring_hom → T_6_3_actual_connection_jets_eq_of_spatial_taylor) (actualRadialFrameJets_eq_of_connectionJets : T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_jet_trunc_ring_hom → T_6_jet_coeff_clm_comp → T_6_jet_ode_congruent → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_holo_series_fderiv → T_6_3_actual_radial_frame_jets_eq_of_connection_jets) (actualAmplitudeMetricEntryGerm_eq_of_taylor : T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_3_amplitude_metric_entry_germ_eq_of_taylor) (jetTrunc_congr_germ : T_6_3_jet_trunc_congr_germ) (spatialTaylorSlice_at_analytic : T_6_3_spatial_taylor_slice_at_analytic)
    (formal : T_6_3_metric_coefficient_comparison) (familyFrame : T_4_1_family_radial_frame)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic) (mul : T_6_jet_trunc_ring_hom)
    (clm : T_6_jet_coeff_clm_comp) (ode : T_6_jet_ode_congruent)
    (coeff : T_6_3_taylor_coeff_bound) (series : T_6_3_taylor_hasSum)
    (tail : T_6_3_geometric_tail) (holoderiv : T_holo_series_fderiv)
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
    ∃ r : ℝ, 0 < r ∧
      let U := ball (0 : ℂ) r ×ˢ ball (0 : Point) r
      (∀ i j, AnalyticOnNhd ℂ (fun u : ℂ × Point => L.metric u.1 u.2 i j) U ∧
        AnalyticOnNhd ℂ (fun u : ℂ × Point => W.metric p u.1 u.2 i j) U ∧
        AnalyticOnNhd ℂ (fun u : ℂ × Point => A.frame u.1 u.2 i j) U ∧
        AnalyticOnNhd ℂ (fun u : ℂ × Point => W.frame p u.1 u.2 i j) U) ∧
      ∀ x ∈ ball (0 : Point) r, ∀ i j,
        (jetTrunc N (fun ε => L.metric ε x i j) = jetTrunc N (fun ε => W.metric p ε x i j)) ∧
        jetTrunc N (fun ε => A.frame ε x i j) = jetTrunc N (fun ε => W.frame p ε x i j) := by
  have pos : 0 < W.Tb := zero_lt_one.trans hW.1
  have parent : 0 < W.Tin := pos.trans hW.2.1
  have analyticW (i j : Index) : AnalyticAt ℂ (fun u : ℂ × Point => W.metric p u.1 u.2 i j) (0,0) := by
    let ins := fun u : ℂ × Point => (p,u)
    have hi : AnalyticAt ℂ ins (0,0) := analyticAt_const.prod analyticAt_id
    exact (hW.2.2.2.1 i j (p,0,0) ⟨hp,mem_ball_self parent,mem_ball_self hW.2.2.1⟩).comp (f := ins) hi
  obtain ⟨b,hb,near⟩ := Metric.eventually_nhds_iff.mp
    ((fieldEntries_analyticNear analyticL).and (fieldEntries_analyticNear analyticW))
  let Db := ball (0 : ℂ) b ×ˢ ball (0 : Point) b
  have both (u : ℂ × Point) (hu : u ∈ Db) := near (y := u) (by
    rw [Prod.dist_eq]
    exact max_lt hu.1 hu.2)
  have jointL (i j : Index) : AnalyticOnNhd ℂ (fun u : ℂ × Point => L.metric u.1 u.2 i j) Db :=
    fun u hu => (both u hu).1 i j
  have jointW (i j : Index) : AnalyticOnNhd ℂ (fun u : ℂ × Point => W.metric p u.1 u.2 i j) Db :=
    fun u hu => (both u hu).2 i j
  obtain ⟨⟨cm,cn,ce,cr⟩,U,cartanSlice,cartanRead⟩ := hJ N p hp
  obtain ⟨fm,fn,fe,fr⟩ := finite
  have formalEq := formal N (JetAlgebra N) (AlgHom.id ℂ (JetAlgebra N))
    (generationFormalLambda N (a.label p)) (J N p) H cm cn ce fm fn fe (fun r h => (fr r h).trans (cr r h).symm)
  have sliceEq (i j : Index) (d : Index →₀ ℕ) :
      jetTrunc N (fun ε => MvPowerSeries.coeff d (spatialTaylorSlice (fun u => L.metric u.1 u.2 i j) ε)) =
        jetTrunc N (fun ε => MvPowerSeries.coeff d (spatialTaylorSlice (fun u => W.metric p u.1 u.2 i j) ε)) := by
    obtain ⟨V,hV,read⟩ := finiteRead i j d
    exact ((sliceCoeffJet_of_actualTaylor jetTrunc_congr_germ spatialTaylorSlice_at_analytic) N _ V hV i j d).symm.trans
      (read.symm.trans ((formalEq i j d).trans
        ((cartanRead i j d).trans ((sliceCoeffJet_of_actualTaylor jetTrunc_congr_germ spatialTaylorSlice_at_analytic) N _ U cartanSlice i j d))))
  have metricEq : ∀ᶠ x in 𝓝 (0 : Point), ∀ i j,
      jetTrunc N (fun ε => L.metric ε x i j) = jetTrunc N (fun ε => W.metric p ε x i j) :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      actualAmplitudeMetricEntryGerm_eq_of_taylor commute reads basic N isOpen_ball (mem_ball_self hb) hb
        (fun u => L.metric u.1 u.2 i j) (fun u => W.metric p u.1 u.2 i j) (jointL i j) (jointW i j) (sliceEq i j)
  have dataL := transport.1.mono fun _ h => h.1
  have close : ∀ᶠ ε in 𝓝 (0 : ℂ), ε ∈ closedBall (0 : ℂ) W.Tb := closedBall_mem_nhds 0 pos
  have dataW := close.mono fun ε h => (hW.2.2.2.2.2 p hp ε h).2.2.2.1
  have det {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
      {ρ R K T : ℝ} (flow : IsHitFlowData g F γ ρ R K T) : (g 0).det ≠ 0 := by
    have hρ := flow.1.trans flow.2.2.1
    exact (flow.2.2.2.2.1 0 (by simpa only [norm_zero] using hρ)).2.2
  have conn := actualConnectionJets_eq_of_spatialTaylor commute reads basic mul N L.metric (W.metric p)
    isOpen_ball (mem_ball_self hb) hb jointL jointW (det dataL.self_of_nhds) (det dataW.self_of_nhds) sliceEq
  have jA := actualRadialFrameJoint_of_metricAt_mark familyFrame
    L.metric A.frame A.geodesic dataL analyticL
  have jW := actualRadialFrameJoint_of_metricAt_mark familyFrame
    (W.metric p) (W.frame p) (W.geodesic p) dataW analyticW
  obtain ⟨c,hc,frameNear⟩ := Metric.eventually_nhds_iff.mp
    ((fieldEntries_analyticNear jA).and (fieldEntries_analyticNear jW))
  obtain ⟨d,hd,metricNear⟩ := Metric.eventually_nhds_iff.mp metricEq
  let frameRadius := min (A.chartRadius / 2) (W.chartRadius / 2)
  have positiveFrames : 0 < frameRadius :=
    lt_min (half_pos dataL.self_of_nhds.1) (half_pos dataW.self_of_nhds.1)
  let r := min (min b c) (min d frameRadius)
  have hr : 0 < r := lt_min (lt_min hb hc) (lt_min hd positiveFrames)
  have rb : r ≤ b := (min_le_left _ _).trans (min_le_left _ _)
  have rc : r ≤ c := (min_le_left _ _).trans (min_le_right _ _)
  have rd : r ≤ d := (min_le_right _ _).trans (min_le_left _ _)
  have rf : r ≤ frameRadius := (min_le_right _ _).trans (min_le_right _ _)
  have frames (x : Point) (hx : x ∈ ball (0 : Point) r) :=
    actualRadialFrameJets_eq_of_connectionJets commute reads basic mul clm ode coeff series tail holoderiv
      N L.metric (W.metric p) A.frame (W.frame p) A.geodesic (W.geodesic p) dataL dataW
      analyticL analyticW jA jW conn x ((mem_ball_zero_iff.mp hx).trans_le rf)
  refine ⟨r,hr,?_,?_⟩
  · intro i j
    have inclusion : ball (0 : ℂ) r ×ˢ ball (0 : Point) r ⊆ Db := fun u hu =>
      ⟨ball_subset_ball rb hu.1,ball_subset_ball rb hu.2⟩
    have frameAt (u : ℂ × Point) (hu : u ∈ ball (0 : ℂ) r ×ˢ ball (0 : Point) r) :=
      frameNear (y := u) (by
        rw [Prod.dist_eq]
        exact max_lt (ball_subset_ball rc hu.1) (ball_subset_ball rc hu.2))
    exact ⟨(jointL i j).mono inclusion,(jointW i j).mono inclusion,
      fun u hu => (frameAt u hu).1 i j,fun u hu => (frameAt u hu).2 i j⟩
  · intro x hx i j
    exact ⟨metricNear (y := x) (ball_subset_ball rd hx) i j,frames x hx i j⟩

/-- The card `T_6_3_finite_cartan_metric_frame_jets_on_common_box`. -/
theorem S_6_3_finite_cartan_metric_frame_jets_on_common_box_v1
    (h1 : T_4_2_actual_radial_frame_joint_of_metric_at_mark)
    (h2 : T_6_3_actual_connection_jets_eq_of_spatial_taylor)
    (h3 : T_6_3_actual_radial_frame_jets_eq_of_connection_jets)
    (h4 : T_6_3_amplitude_metric_entry_germ_eq_of_taylor)
    (h5 : T_6_3_jet_trunc_congr_germ)
    (h6 : T_6_3_spatial_taylor_slice_at_analytic)
    (h7 : T_6_3_metric_coefficient_comparison)
    (h8 : T_4_1_family_radial_frame)
    (h9 : T_6_amp_coeff_spatial_deriv)
    (h10 : T_6_jet_coeff_trunc_formula)
    (h11 : T_5_jet_coeff_basic)
    (h12 : T_6_jet_trunc_ring_hom)
    (h13 : T_6_jet_coeff_clm_comp)
    (h14 : T_6_jet_ode_congruent)
    (h15 : T_6_3_taylor_coeff_bound)
    (h16 : T_6_3_taylor_hasSum)
    (h17 : T_6_3_geometric_tail)
    (h18 : T_holo_series_fderiv) :
    T_6_3_finite_cartan_metric_frame_jets_on_common_box := by
  unfold T_6_3_finite_cartan_metric_frame_jets_on_common_box
  intro k N P a W J D L A p hp hW hJ transport H finite finiteRead analyticL
  exact @finiteCartanMetricFrameJets_on_commonBox (fun _ => h1) (fun _ _ _ _ => h2) (fun _ _ _ _ _ _ _ _ _ _ => h3) (fun _ _ _ => h4) h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 k N P a W J D L A p hp hW hJ transport H finite finiteRead analyticL

end ProjectiveTwistorEinsteinGerms.Cards
