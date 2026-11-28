module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_finite_stored_moser_forward_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_cartan_metric_frame_jets_on_common_box
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_residue_marked_normal_of_metric_jets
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
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_marked_einstein_germ_congr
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

open Amplitude FixedTangent PlaneWaves CoordinateFields AnalyticRadialLift Filter Metric

open scoped Topology

/-- Successor copy (block TC) of `finiteStoredMoserForwardJets`
(moser-field/stage-forward-v001): only the analytic normalization predicate is
replaced; the proof text is unchanged.
Compare the actual finite and Cartan stored forward Moser maps directly from
the finite transport, normal-metric read and residue. This uses the original
prescriptions on both sides, without supposing that either stored trajectory
is analytic or that the finite lift is Einstein away from amplitude zero. -/
private theorem launchFiniteStoredMoserForwardJets (finiteCartanMetricFrameJets_on_commonBox : T_6_3_metric_coefficient_comparison → T_4_1_family_radial_frame → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_jet_trunc_ring_hom → T_6_jet_coeff_clm_comp → T_6_jet_ode_congruent → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_holo_series_fderiv → T_6_3_finite_cartan_metric_frame_jets_on_common_box) (finiteResidueMarkedNormal_of_metricJets : T_6_jet_trunc_residue → T_4_3_marked_einstein_germ_congr → T_6_3_finite_residue_marked_normal_of_metric_jets)
    (formal : T_6_3_metric_coefficient_comparison) (familyFrame : T_4_1_family_radial_frame)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic) (mul : T_6_jet_trunc_ring_hom)
    (clm : T_6_jet_coeff_clm_comp) (ode : T_6_jet_ode_congruent)
    (coeff : T_6_3_taylor_coeff_bound) (series : T_6_3_taylor_hasSum)
    (tail : T_6_3_geometric_tail) (holoderiv : T_holo_series_fderiv)
    (bridge : StoredForwardOfMarkedMetricJets)
    (residueRead : T_6_jet_trunc_residue) (congrEinstein : T_4_3_marked_einstein_germ_congr)
    {k N : ℕ} {P : GenerationPresentation} {a : GenerationInput k}
    {W : CartanGenerationWitness k} {J : CartanMetricJets k}
    {D : GenerationDomains}
    {L : FiniteSourceMetricLift} {A : FinitePhysicalRayFlow}
    (present : IsGenerationPresentation P) (p : GenerationParam k) (hp : p ∈ a.base)
    (hW : IsCartanGenerationWitness P a W) (hJ : IsCartanMetricJets a W J)
    (transport : IsLaunchFiniteMetricTransport N P (a.label p) D L A)
    (H : FormalNormalMetric.Metric (JetAlgebra N))
    (finite : IsFiniteGenerationMetric N (a.label p) (a.input p) H)
    (finiteRead : ∀ i j b, ∃ U : ℂ → FormalNormalMetric.Metric ℂ,
      (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ q, U ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) q) ∧
      MvPowerSeries.coeff b (H i j) = jetTrunc N (fun ε => MvPowerSeries.coeff b (U ε i j)))
    (analyticL : ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => L.metric u.1 u.2 i j) (0,0))
    (Y : ℂ → StoredRayTuple ℂ) (dom : HasCommonSkyBuffer D)
    (finitePrescribed : ∀ᶠ ε in 𝓝 (0:ℂ), IsPrescribedMoser P
      (generationRayForms (generationPhysicalRay P (a.label p) L A ε)) D (Y ε))
    (B : AnalyticGenerationNormalization k) (hB : IsLaunchAnalyticNormalization P a W B)
    (nearby : p ∈ B.nearby) (X : StoredRayTuple (JetAlgebra N))
    (read : ∀ s x, x ∈ D.core s → X s x = jetTrunc N (fun ε => Y ε s x)) :
    ∀ (i : K5Chart) (j : Fin 5) (z : P9Pt), CompactModelSky z →
      X (.moser i false j) =ᶠ[𝓝 z] fun x => jetTrunc N (fun ε => B.Y p ε (.moser i false j) x) := by
  obtain ⟨r,hr,regular,eqn⟩ := finiteCartanMetricFrameJets_on_commonBox formal familyFrame
    commute reads basic mul clm ode coeff series tail holoderiv p hp hW hJ transport H finite finiteRead analyticL
  have b : (0:ℂ) ∈ closedBall 0 W.Tb := mem_closedBall_self (zero_lt_one.trans hW.1).le
  have data := hW.2.2.2.2.2 p hp 0 b
  have phys : ∀ᶠ x in 𝓝 (0:Point), ∀ i j,
      jetTrunc N (fun ε => L.metric ε x i j) = jetTrunc N (fun ε => W.metric p ε x i j) ∧
      jetTrunc N (fun ε => A.frame ε x i j) = jetTrunc N (fun ε => W.frame p ε x i j) := by
    filter_upwards [ball_mem_nhds (0:Point) hr] with x hx
    exact eqn x hx
  obtain ⟨ρ,_,normal⟩ := finiteResidueMarkedNormal_of_metricJets residueRead congrEinstein N _
    (W.metric p) L.metric data.2.1 (phys.mono fun _ e j l => (e j l).1)
  have hit := (transport.1.self_of_nhds).1
  have origin : ((0:ℂ),(0:Point)) ∈ ball (0:ℂ) r ×ˢ ball (0:Point) r := ⟨mem_ball_self hr,mem_ball_self hr⟩
  have pres : ∀ᶠ ε in 𝓝 (0:ℂ), IsPrescribedMoser P (hilbertForm (L.metric ε) (A.frame ε) P.physicalChart) D (Y ε) ∧
      IsPrescribedMoser P (hilbertForm (W.metric p ε) (W.frame p ε) P.physicalChart) B.D (B.Y p ε) := by
    have disk : closedBall (0:ℂ) B.Tc ∈ 𝓝 0 := closedBall_mem_nhds _ (zero_lt_one.trans hB.2.2.1)
    filter_upwards [finitePrescribed,disk] with ε hf he
    have chart := (hB.2.2.2.2.2.2.2.2 p nearby ε he).2.1
    have wray := (hW.2.2.2.2.2 p hp ε (closedBall_subset_closedBall hB.2.2.2.1.le he)).2.2.2.2.2.2.1
    rw [wray] at chart
    exact ⟨hf,chart⟩
  exact bridge N P present L.metric (W.metric p) A.frame (W.frame p)
    normal data.2.1 hit.1 hit.2.2.2.2.2.1 hW.2.2.1 data.2.2.1
    (fun j l => ⟨(regular j l).1 _ origin,(regular j l).2.1 _ origin,
      (regular j l).2.2.1 _ origin,(regular j l).2.2.2 _ origin⟩) phys D B.D dom hB.2.1
    Y (B.Y p) pres X read

/-- The card `T_6_3_launch_finite_stored_moser_forward_jets`. -/
theorem S_6_3_launch_finite_stored_moser_forward_jets_v1
    (h1 : T_6_3_finite_cartan_metric_frame_jets_on_common_box)
    (h2 : T_6_3_finite_residue_marked_normal_of_metric_jets)
    (h3 : T_6_3_metric_coefficient_comparison)
    (h4 : T_4_1_family_radial_frame)
    (h5 : T_6_amp_coeff_spatial_deriv)
    (h6 : T_6_jet_coeff_trunc_formula)
    (h7 : T_5_jet_coeff_basic)
    (h8 : T_6_jet_trunc_ring_hom)
    (h9 : T_6_jet_coeff_clm_comp)
    (h10 : T_6_jet_ode_congruent)
    (h11 : T_6_3_taylor_coeff_bound)
    (h12 : T_6_3_taylor_hasSum)
    (h13 : T_6_3_geometric_tail)
    (h14 : T_holo_series_fderiv)
    (h15 : T_6_jet_trunc_residue)
    (h16 : T_4_3_marked_einstein_germ_congr) :
    T_6_3_launch_finite_stored_moser_forward_jets := by
  unfold T_6_3_launch_finite_stored_moser_forward_jets
  intro bridge k N P a W J D L A present p hp hW hJ transport H finite finiteRead analyticL Y dom finitePrescribed B hB nearby X read
  exact @launchFiniteStoredMoserForwardJets (fun _ _ _ _ _ _ _ _ _ _ _ _ => h1) (fun _ _ => h2) h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 bridge h15 h16 k N P a W J D L A present p hp hW hJ transport H finite finiteRead analyticL Y dom finitePrescribed B hB nearby X read

end ProjectiveTwistorEinsteinGerms.Cards
