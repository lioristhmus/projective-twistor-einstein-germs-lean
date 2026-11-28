module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_constructed_physical_moser_endpoint_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_generation_moser_field_near_compact_sky
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_field_jets_near_compact_sky
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_patch_from_marked_metric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_real_flow_has_deriv_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_real_flow_zero
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_amplitude_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_real_moser_path_endpoint_jets
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_segment_lift
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_trunc_ring_hom
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_amp_coeff_spatial_deriv
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_trunc_formula
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_jet_coeff_basic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_multivariate_comp_vec
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_coeff_clm_comp
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_jet_ode_congruent
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_coeff_bound
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_taylor_hasSum
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_geometric_tail
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Topology.ContinuousMap.Compact
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields AnalyticRadialLift Filter Set

open scoped Topology

private def comparisonClock (t : ℝ) : Segment := projIcc 0 1 zero_le_one ((t+1)/3)

private theorem comparisonClock_one : comparisonClock 1 = moserFinalTime := by
  apply Subtype.ext
  norm_num [comparisonClock,moserFinalTime,projIcc]

/-- Starting with the actual metric and frame germs, construct both initialized
Moser trajectories and compare the amplitude jets of their physical time-one maps.
Only the residue of each metric is required to be marked normal Einstein. -/
private theorem constructedPhysicalMoserEndpointJets (actualGenerationMoserField_near_compactSky : T_6_3_actual_generation_moser_field_near_compact_sky) (actualMoserFieldJetsNearCompactSky : T_6_jet_trunc_ring_hom → T_6_amp_coeff_spatial_deriv → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_jet_multivariate_comp_vec → T_6_3_actual_moser_field_jets_near_compact_sky) (actualMoserPatch_from_markedMetric : T_holo_segment_lift → T_6_3_actual_moser_patch_from_marked_metric) (actualMoserRealFlow_hasDerivAt : T_6_3_actual_moser_real_flow_has_deriv_at) (actualMoserRealFlow_zero : T_6_3_actual_moser_real_flow_zero) (analyticAt_amplitude_slice : T_6_3_analytic_at_amplitude_slice) (realMoserPathEndpointJets : T_6_jet_ode_congruent → T_6_jet_coeff_trunc_formula → T_5_jet_coeff_basic → T_6_jet_coeff_clm_comp → T_6_3_taylor_coeff_bound → T_6_3_taylor_hasSum → T_6_3_geometric_tail → T_6_3_real_moser_path_endpoint_jets) (lift : T_holo_segment_lift)
    (ringJet : T_6_jet_trunc_ring_hom) (commute : T_6_amp_coeff_spatial_deriv)
    (reads : T_6_jet_coeff_trunc_formula) (basic : T_5_jet_coeff_basic)
    (comp : T_6_jet_multivariate_comp_vec) (clm : T_6_jet_coeff_clm_comp)
    (ode : T_6_jet_ode_congruent) (coeff : T_6_3_taylor_coeff_bound)
    (series : T_6_3_taylor_hasSum) (tail : T_6_3_geometric_tail)
    (N : ℕ) (P : GenerationPresentation) (hP : IsGenerationPresentation P)
    (i : K5Chart) (z : P9Pt) (hz : CompactModelSky z)
    (g h : ℂ → MetricField) (F G : ℂ → Point → Matrix Index Index ℂ)
    {l l' : ℂ} {ρ σ R S : ℝ} (normal : IsMarkedNormalEinsteinOn l (g 0) ρ)
    (normal' : IsMarkedNormalEinsteinOn l' (h 0) σ)
    (hR : 0 < R) (rad : IsRadialFrameOn (g 0) R (F 0))
    (hS : 0 < S) (rad' : IsRadialFrameOn (h 0) S (G 0))
    (joint : ∀ j l, AnalyticAt ℂ (fun q : ℂ × Point => g q.1 q.2 j l) (0,0) ∧
      AnalyticAt ℂ (fun q : ℂ × Point => h q.1 q.2 j l) (0,0) ∧
      AnalyticAt ℂ (fun q : ℂ × Point => F q.1 q.2 j l) (0,0) ∧
      AnalyticAt ℂ (fun q : ℂ × Point => G q.1 q.2 j l) (0,0))
    (phys : ∀ᶠ x in 𝓝 (0:Point), ∀ j l, jetTrunc N (fun ε => g ε x j l) = jetTrunc N (fun ε => h ε x j l) ∧
      jetTrunc N (fun ε => F ε x j l) = jetTrunc N (fun ε => G ε x j l)) :
    ∃ (Φ Ψ : ℂ × P9Pt → C(Segment,P9Pt)) (m n : ℂ × P9Pt → ℂ),
      (∀ᶠ q in 𝓝 ((0:ℂ),z), ActualMoserPathData P i g F q (Φ q) (m q) ∧
        ActualMoserPathData P i h G q (Ψ q) (n q)) ∧
      ∀ᶠ x in 𝓝 z, jetTruncVec N (fun ε => P.toPhysical i (Φ (ε,x) moserFinalTime)) =
        jetTruncVec N (fun ε => P.toPhysical i (Ψ (ε,x) moserFinalTime)) := by
  have ag := fun j l => (joint j l).1
  have ah := fun j l => (joint j l).2.1
  have af := fun j l => (joint j l).2.2.1
  have ab := fun j l => (joint j l).2.2.2
  obtain ⟨Φ,m,aΦ,_,_,fixed,_,_,data⟩ :=
    actualMoserPatch_from_markedMetric lift P hP i g F 0 z hz normal hR rad ag af
  obtain ⟨Ψ,n,aΨ,_,_,fixed',_,_,data'⟩ :=
    actualMoserPatch_from_markedMetric lift P hP i h G 0 z hz normal' hS rad' ah ab
  have both := data.and data'
  refine ⟨Φ,Ψ,m,n,both.mono (fun _ e => ⟨e.1.1,e.2.1⟩),?_⟩
  let V := actualGenerationMoserField P i g F
  let W := actualGenerationMoserField P i h G
  have hol (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) : AnalyticAt ℂ V (0,(t:ℂ),z) ∧ AnalyticAt ℂ W (0,(t:ℂ),z) :=
    ⟨(actualGenerationMoserField_near_compactSky P hP i g F 0 t z hz normal hR rad ag af).1,
     (actualGenerationMoserField_near_compactSky P hP i h G 0 t z hz normal' hS rad' ah ab).1⟩
  have jets (t : ℝ) (_ : t ∈ Icc (0:ℝ) 1) := actualMoserFieldJetsNearCompactSky
    ringJet commute reads basic comp N P hP i (t:ℂ) z hz g h F G normal hR rad joint phys
  have init (q : ℂ × P9Pt) (f : C(Segment,P9Pt)) {gg : ℂ → MetricField}
      {FF : ℂ → Point → Matrix Index Index ℂ} {c : ℂ} (d : ActualMoserPathData P i gg FF q f c) :
      f (comparisonClock 0) = q.2 := (actualMoserRealFlow_zero f).trans d.solves.1
  have flow := realMoserPathEndpointJets ode reads basic clm coeff series tail N V W z hol jets Φ Ψ
    comparisonClock aΦ aΨ ⟨fixed,fixed'⟩ (by
      filter_upwards [both] with q e
      exact ⟨init _ _ e.1.1,init _ _ e.2.1,fun t ht =>
        ⟨(actualMoserRealFlow_hasDerivAt P i g F q _ e.1.1.solves t ht).hasDerivWithinAt,
         (actualMoserRealFlow_hasDerivAt P i h G q _ e.2.1.solves t ht).hasDerivWithinAt⟩⟩)
  have present := hP
  obtain ⟨_,_,_,_,_,_,δ,D,hδ,hD,charts⟩ := present
  obtain ⟨⟨hz0,hz1,hz3⟩,hz2,hz4⟩ := hz
  have ht : z ∈ k5Tube δ D :=
    ⟨by simpa [hz0] using hδ,by simpa [hz1] using hδ,by simpa [hz3] using hδ,hz2.trans_lt hD,hz4.trans_lt hD⟩
  have ins : Tendsto (fun x : P9Pt => ((0:ℂ),x)) (𝓝 z) (𝓝 (0,z)) :=
    continuousAt_const.prodMk continuousAt_id
  let ev : C(Segment,P9Pt) →L[ℂ] P9Pt := ContinuousMap.evalCLM ℂ moserFinalTime
  have endAn := (ev.analyticAt (Φ (0,z))).comp (f := Φ) aΦ
  have ends : Tendsto (fun x => Φ (0,x) moserFinalTime) (𝓝 z) (𝓝 z) := by
    have eqz : ev (Φ (0,z)) = z := by rw [fixed]; rfl
    have actual : Tendsto (fun x => Φ (0,x) moserFinalTime) (𝓝 z) (𝓝 (ev (Φ (0,z)))) :=
      endAn.continuousAt.tendsto.comp ins
    rwa [eqz] at actual
  filter_upwards [flow,ins.eventually aΦ.eventually_analyticAt,ins.eventually aΨ.eventually_analyticAt,
    ends.eventually ((charts i).1 z ht).eventually_analyticAt] with x hx hΦ hΨ atPhysical
  have endJet := hx 1 ⟨zero_le_one,le_rfl⟩
  rw [comparisonClock_one] at endJet
  have liftΦ := (ev.analyticAt (Φ (0,x))).comp (f := fun ε => Φ (ε,x)) (analyticAt_amplitude_slice hΦ)
  have liftΨ := (ev.analyticAt (Ψ (0,x))).comp (f := fun ε => Ψ (ε,x)) (analyticAt_amplitude_slice hΨ)
  have outer := atPhysical.comp (f := @Prod.snd ℂ P9Pt) (x := ((0:ℂ),Φ (0,x) moserFinalTime)) analyticAt_snd
  exact comp (Fin 5) (Fin 5) N (fun q => P.toPhysical i q.2) (fun q => P.toPhysical i q.2)
    (fun ε => Φ (ε,x) moserFinalTime) (fun ε => Ψ (ε,x) moserFinalTime)
    liftΦ liftΨ outer outer (Eventually.of_forall fun _ => rfl) endJet

/-- The card `T_6_3_constructed_physical_moser_endpoint_jets`. -/
theorem S_6_3_constructed_physical_moser_endpoint_jets_v1
    (card_h1 : T_6_3_actual_generation_moser_field_near_compact_sky)
    (card_h2 : T_6_3_actual_moser_field_jets_near_compact_sky)
    (card_h3 : T_6_3_actual_moser_patch_from_marked_metric)
    (card_h4 : T_6_3_actual_moser_real_flow_has_deriv_at)
    (card_h5 : T_6_3_actual_moser_real_flow_zero)
    (card_h6 : T_6_3_analytic_at_amplitude_slice)
    (card_h7 : T_6_3_real_moser_path_endpoint_jets)
    (card_h8 : T_holo_segment_lift)
    (card_h9 : T_6_jet_trunc_ring_hom)
    (card_h10 : T_6_amp_coeff_spatial_deriv)
    (card_h11 : T_6_jet_coeff_trunc_formula)
    (card_h12 : T_5_jet_coeff_basic)
    (card_h13 : T_6_jet_multivariate_comp_vec)
    (card_h14 : T_6_jet_coeff_clm_comp)
    (card_h15 : T_6_jet_ode_congruent)
    (card_h16 : T_6_3_taylor_coeff_bound)
    (card_h17 : T_6_3_taylor_hasSum)
    (card_h18 : T_6_3_geometric_tail) :
    T_6_3_constructed_physical_moser_endpoint_jets := by
  unfold T_6_3_constructed_physical_moser_endpoint_jets
  intro N P hP i z hz g h F G l l' ρ σ R S normal normal' hR rad hS rad' joint phys
  exact @constructedPhysicalMoserEndpointJets card_h1 (fun _ _ _ _ _ => card_h2) (fun _ => card_h3) card_h4 card_h5 card_h6 (fun _ _ _ _ _ _ _ => card_h7) card_h8 card_h9 card_h10 card_h11 card_h12 card_h13 card_h14 card_h15 card_h16 card_h17 card_h18 N P hP i z hz g h F G l l' ρ σ R S normal normal' hR rad hS rad' joint phys

end ProjectiveTwistorEinsteinGerms.Cards
