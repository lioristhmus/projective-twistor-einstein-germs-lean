module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_moser_group
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_forward_of_marked_metric_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_inverse_data
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_cartan_metric_frame_jets_on_common_box
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_inverse_core_is_flat_image
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_inverse_jets_from_left_germs
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_finite_cartan_stored_multiplier_jets_on_common_box
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_finite_stored_moser_forward_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_metric_coefficient_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_family_radial_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_inv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_ode_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_series_fderiv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_residue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_marked_einstein_germ_congr
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_joint_finite_metric_from_storage
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoordinateCalculus
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

/-- Group 1 for the successor normalizations. The proof is the old one
(`finiteStageForwardComparison_from_storage`, `finiteSourceStoredMoserMultiplierJets` and the
inverse step of `restoreEvaluatedComparisonGerms`) with the successor witnesses; the
positions of the projected conjuncts are unchanged. -/
private theorem launchMoserGroupSlices (actualMoserInverseData : T_6_3_actual_moser_inverse_data) (finiteCartanMetricFrameJets_on_commonBox : T_6_3_metric_coefficient_comparison → T_4_1_family_radial_frame → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_jet_trunc_ring_hom → T_6_jet_coeff_clm_comp → T_6_jet_ode_congruent → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_holo_series_fderiv → T_6_3_finite_cartan_metric_frame_jets_on_common_box) (inverseCoreIsFlatImage : T_6_3_inverse_core_is_flat_image) (inverseJetsFromLeftGerms : T_6_jet_multivariate_comp_vec → T_6_3_inverse_jets_from_left_germs) (launchFiniteCartanStoredMultiplierJets_on_commonBox : T_6_jet_trunc_ring_hom → T_6_jet_trunc_inv → T_6_jet_trunc_residue → T_6_jet_multivariate_comp_vec → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_3_launch_finite_cartan_stored_multiplier_jets_on_common_box) (launchFiniteStoredMoserForwardJets : (open Amplitude FixedTangent PlaneWaves CoordinateFields AnalyticRadialLift Filter Metric in open scoped Topology in (T_6_3_metric_coefficient_comparison) → (T_4_1_family_radial_frame) → (T_6_amp_coeff_spatial_deriv) → (T_6_jet_coeff_trunc_formula) → (T_5_jet_coeff_basic) → (T_6_jet_trunc_ring_hom) → (T_6_jet_coeff_clm_comp) → (T_6_jet_ode_congruent) → (T_6_3_taylor_coeff_bound) → (T_6_3_taylor_hasSum) → (T_6_3_geometric_tail) → (T_holo_series_fderiv) → (StoredForwardOfMarkedMetricJets) → (T_6_jet_trunc_residue) → (T_4_3_marked_einstein_germ_congr) → ∀ {k : ℕ}, ∀ {N : ℕ}, ∀ {P : GenerationPresentation}, ∀ {a : GenerationInput k}, ∀ {W : CartanGenerationWitness k}, ∀ {J : CartanMetricJets k}, ∀ {D : GenerationDomains}, ∀ {L : FiniteSourceMetricLift}, ∀ {A : FinitePhysicalRayFlow}, (IsGenerationPresentation P) → ∀ (p : GenerationParam k), (p ∈ a.base) → (IsCartanGenerationWitness P a W) → (IsCartanMetricJets a W J) → (IsLaunchFiniteMetricTransport N P (a.label p) D L A) → ∀ (H : FormalNormalMetric.Metric (JetAlgebra N)), (IsFiniteGenerationMetric N (a.label p) (a.input p) H) → (∀ i j b, ∃ U : ℂ → FormalNormalMetric.Metric ℂ,
      (∀ᶠ ε in 𝓝 (0 : ℂ), ∃ q, U ε = ActualMarkedMetricTaylor.matrixTaylor (L.metric ε) q) ∧
      MvPowerSeries.coeff b (H i j) = jetTrunc N (fun ε => MvPowerSeries.coeff b (U ε i j))) → (∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => L.metric u.1 u.2 i j) (0,0)) → ∀ (Y : ℂ → StoredRayTuple ℂ), (HasCommonSkyBuffer D) → (∀ᶠ ε in 𝓝 (0:ℂ), IsPrescribedMoser P
      (generationRayForms (generationPhysicalRay P (a.label p) L A ε)) D (Y ε)) → ∀ (B : AnalyticGenerationNormalization k), (IsLaunchAnalyticNormalization P a W B) → (p ∈ B.nearby) → ∀ (X : StoredRayTuple (JetAlgebra N)), (∀ s x, x ∈ D.core s → X s x = jetTrunc N (fun ε => Y ε s x)) → ∀ (i : K5Chart) (j : Fin 5) (z : P9Pt), CompactModelSky z →
      X (.moser i false j) =ᶠ[𝓝 z] fun x => jetTrunc N (fun ε => B.Y p ε (.moser i false j) x)))
    (formal : T_6_3_metric_coefficient_comparison) (familyFrame : T_4_1_family_radial_frame)
    (commute : T_6_amp_coeff_spatial_deriv) (reads : T_6_jet_coeff_trunc_formula)
    (basic : T_5_jet_coeff_basic) (mul : T_6_jet_trunc_ring_hom) (invJet : T_6_jet_trunc_inv)
    (comp : T_6_jet_multivariate_comp_vec)
    (clm : T_6_jet_coeff_clm_comp) (ode : T_6_jet_ode_congruent)
    (coeff : T_6_3_taylor_coeff_bound) (series : T_6_3_taylor_hasSum)
    (tail : T_6_3_geometric_tail) (holoderiv : T_holo_series_fderiv)
    (bridge : StoredForwardOfMarkedMetricJets)
    (residueRead : T_6_jet_trunc_residue) (congrEinstein : T_4_3_marked_einstein_germ_congr)
    (jointFromStorage : LaunchJointFiniteMetricFromItsStorage) : LaunchMoserGroupSlices := by
  intro k P a E F W B J present source hW hB hJ N p hp
  obtain ⟨dom,metric,L,A,normalized,Y,_,_,_,transport,center,regularity,stored,finiteRead,read⟩ :=
    source.2.2 N p hp.1
  have pBase := source.1.2.2 hp.1
  have joint := jointFromStorage P present Y normalized dom transport center regularity
    (stored.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.1⟩)
  have forward := launchFiniteStoredMoserForwardJets formal familyFrame commute reads basic mul clm
    ode coeff series tail holoderiv bridge residueRead congrEinstein present p pBase hW hJ
    transport (F.formalMetric N p) metric finiteRead joint Y dom (stored.mono fun _ e => e.1)
    B hB hp.2 (F.X N p) read
  obtain ⟨r,hr,regular,entries⟩ := finiteCartanMetricFrameJets_on_commonBox formal familyFrame
    commute reads basic mul clm ode coeff series tail holoderiv p pBase hW hJ
    transport (F.formalMetric N p) metric finiteRead joint
  have multiplier : ∀ (i : K5Chart) (inv : Bool) (x : P9Pt),
      x ∈ StoredSkyCore (.moserMultiplier i inv) →
      F.X N p (.moserMultiplier i inv) =ᶠ[𝓝 x]
        fun y => jetTrunc N (fun ε => B.Y p ε (.moserMultiplier i inv) y) :=
    fun i inv x hx => launchFiniteCartanStoredMultiplierJets_on_commonBox mul invJet residueRead comp
      commute reads basic p pBase hW B hB hp.2 (F.domain N p) L A normalized Y dom transport center
      regularity (stored.mono fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
        h.2.2.2.2.2.2.1⟩)
      (F.X N p) read forward r hr regular entries i inv x hx
  have dom' := dom
  obtain ⟨_,_,_,_,_,_,_,_,_,_,ranges⟩ := dom'
  have readCore : ∀ (s : StoredRayComponent) (x : StoredRayArgument s), x ∈ StoredSkyCore s →
      F.X N p s =ᶠ[𝓝 x] fun y => jetTrunc N (fun ε => Y ε s y) := by
    intro s x hx
    have hj := source.2.1 N s
    have hm := (hj.2.2 (p,x) (hj.2.1 ⟨hp.1,hx⟩)).2
    filter_upwards [(ranges s).2.1.mem_nhds hm] with y hy
    exact read s y hy
  have hB' := hB
  obtain ⟨_,dB,tc,_,_,rB,_,_,storage⟩ := hB'
  have pos : 0 < B.Tc := lt_trans zero_lt_one tc
  have inverse : ∀ (i : K5Chart) (j : Fin 5) (w : P9Pt), w ∈ StoredSkyCore (.moser i true j) →
      F.X N p (.moser i true j) =ᶠ[𝓝 w]
        fun y => jetTrunc N (fun ε => B.Y p ε (.moser i true j) y) := by
    intro i j w hw
    obtain ⟨z,hz,zw⟩ := inverseCoreIsFlatImage i w hw
    subst zw
    have fm := actualMoserInverseData (Set.univ : Set (GenerationParam 0)) 0 (Set.mem_univ _) 0
      le_rfl P (F.domain N p) (fun _ => Y) (generationPhysicalRay P (a.label p) L A) normalized dom
      regularity center stored.self_of_nhds.2.2.2.1 (stored.mono fun _ h => h.1) i z hz
    have cent := storage p hp.2 0 (Metric.mem_closedBall_self pos.le)
    have cp : ∀ᶠ ε in 𝓝 (0:ℂ),
        IsPrescribedMoser P (generationRayForms (W.ray p ε)) B.D (B.Y p ε) := by
      filter_upwards [Metric.ball_mem_nhds (0:ℂ) pos] with ε he
      exact (storage p hp.2 ε (Metric.ball_subset_closedBall he)).2.1
    have cm := actualMoserInverseData B.nearby p hp.2 B.Tc pos.le P B.D B.Y
      (W.ray p) (B.ray p) dB rB cent.2.2.2.2.2.2.1 cent.2.2.2.2.1 cp i z hz
    have each (l : Fin 5) : ∀ᶠ u in 𝓝 z, jetTrunc N (fun ε => Y ε (.moser i false l) u) =
        jetTrunc N (fun ε => B.Y p ε (.moser i false l) u) :=
      (readCore (.moser i false l) z hz).symm.trans (forward i l z hz)
    have vec : ∀ᶠ u : P9Pt in 𝓝 z,
        jetTruncVec N (fun s => moserAtAmplitude Y i false (s,u)) =
          jetTruncVec N (fun s => moserAtAmplitude (B.Y p) i false (s,u)) :=
      (eventually_all.mpr each).mono fun _ h => funext h
    have eq := inverseJetsFromLeftGerms comp (Fin 5) N (moserAtAmplitude Y i false)
      (moserAtAmplitude (B.Y p) i false) (moserAtAmplitude Y i true)
      (moserAtAmplitude (B.Y p) i true) z (generationFlatToPhysical z)
      fm.1 cm.1 fm.2.1 cm.2.1 fm.2.2.1 cm.2.2.1 fm.2.2.2 cm.2.2.2 vec
    exact (readCore (.moser i true j) _ hw).trans (eq.mono fun u h => congrFun h j)
  refine ⟨?_, multiplier⟩
  intro i inv j x hx
  cases inv
  · exact forward i j x hx
  · exact inverse i j x hx

/-- The card `T_6_3_launch_moser_group`. -/
theorem S_6_3_launch_moser_group_v1
    (h1 : T_6_3_actual_moser_inverse_data)
    (h2 : T_6_3_finite_cartan_metric_frame_jets_on_common_box)
    (h3 : T_6_3_inverse_core_is_flat_image)
    (h4 : T_6_3_inverse_jets_from_left_germs)
    (h5 : T_6_3_launch_finite_cartan_stored_multiplier_jets_on_common_box)
    (h6 : T_6_3_launch_finite_stored_moser_forward_jets)
    (h7 : T_6_3_metric_coefficient_comparison)
    (h8 : T_4_1_family_radial_frame)
    (h9 : T_6_amp_coeff_spatial_deriv)
    (h10 : T_6_jet_coeff_trunc_formula)
    (h11 : T_5_jet_coeff_basic)
    (h12 : T_6_jet_trunc_ring_hom)
    (h13 : T_6_jet_trunc_inv)
    (h14 : T_6_jet_multivariate_comp_vec)
    (h15 : T_6_jet_coeff_clm_comp)
    (h16 : T_6_jet_ode_congruent)
    (h17 : T_6_3_taylor_coeff_bound)
    (h18 : T_6_3_taylor_hasSum)
    (h19 : T_6_3_geometric_tail)
    (h20 : T_holo_series_fderiv)
    (h21 : T_6_jet_trunc_residue)
    (h22 : T_4_3_marked_einstein_germ_congr)
    (h23 : T_6_3_launch_joint_finite_metric_from_storage)
    (h24 : T_6_3_stored_forward_of_marked_metric_jets) :
    T_6_3_launch_moser_group := by
  unfold T_6_3_launch_moser_group
  exact @launchMoserGroupSlices h1 (fun _ _ _ _ _ _ _ _ _ _ _ _ => h2) h3 (fun _ => h4) (fun _ _ _ _ _ _ _ => h5) (by unfold T_6_3_launch_finite_stored_moser_forward_jets at h6; intro _c1 _c2 _c3 _c4 _c5 _c6 _c7 _c8 _c9 _c10 _c11 _c12 a13 _c14 _c15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42; exact @h6 a13 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37 a38 a39 a40 a41 a42) h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
    (by unfold T_6_3_stored_forward_of_marked_metric_jets at h24; exact h24) h21 h22 h23

end ProjectiveTwistorEinsteinGerms.Cards
