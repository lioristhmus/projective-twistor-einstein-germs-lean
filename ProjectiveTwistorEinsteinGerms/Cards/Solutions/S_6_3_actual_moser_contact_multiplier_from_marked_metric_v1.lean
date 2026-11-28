module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_contact_multiplier_from_marked_metric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_generation_moser_field_near_compact_sky
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_hilbert_gap_first_jet_on_compact_sky
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_at_actual_hilbert_gap_joint
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_analytic_moser_trajectory_contact_multiplier
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_physical_moser_endpoint_first_jet
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_segment_lift
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticPathComposition
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticNonlinearVolterra
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNormalMetricFirstJet
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields AnalyticRadialLift Filter

open scoped Topology Interval

set_option maxHeartbeats 1100000 in
/-- The actual §6.2 endpoint and contact multiplier on a joint germ of
parameters and initial points. Both arise from the same initialized
trajectory in the fixed signed Hilbert frame. -/
private theorem actualMoserContactMultiplier_from_markedMetric (actualGenerationMoserField_near_compactSky : T_6_3_actual_generation_moser_field_near_compact_sky) (actualHilbertGap_firstJet_on_compactSky : T_6_3_actual_hilbert_gap_first_jet_on_compact_sky) (analyticAt_actualHilbertGap_joint : T_6_3_analytic_at_actual_hilbert_gap_joint) (analyticMoserTrajectory_contactMultiplier : T_holo_segment_lift → T_6_3_analytic_moser_trajectory_contact_multiplier) (physicalMoserEndpoint_firstJet : T_6_3_physical_moser_endpoint_first_jet)
    (lift : T_holo_segment_lift)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (P : GenerationPresentation) (hP : IsGenerationPresentation P) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (p : U) (z : P9Pt) (hz : CompactModelSky z)
    {Λ : ℂ} {ρ R : ℝ}
    (hNormal : IsMarkedNormalEinsteinOn Λ (g p) ρ) (hR : 0 < R)
    (hRadial : IsRadialFrameOn (g p) R (F p))
    (hG : ∀ a b, AnalyticAt ℂ (fun q : U × Point => g q.1 q.2 a b) (p, 0))
    (hF : ∀ a b, AnalyticAt ℂ (fun q : U × Point => F q.1 q.2 a b) (p, 0)) :
    let initial : Segment := ⟨(1 : ℝ) / 3, by norm_num, by norm_num⟩
    let endpoint : Segment := ⟨(2 : ℝ) / 3, by norm_num, by norm_num⟩
    ∃ (Φ : U × P9Pt → C(Segment, P9Pt)) (m : U × P9Pt → ℂ),
      let M := fun q => P.toPhysical i (Φ q endpoint)
      AnalyticAt ℂ Φ (p,z) ∧ AnalyticAt ℂ M (p,z) ∧ AnalyticAt ℂ m (p,z) ∧
      Φ (p,z) = ContinuousMap.const Segment z ∧
      HasFDerivAt (fun w => Φ (p,w) endpoint) (ContinuousLinearMap.id ℂ P9Pt) z ∧
      M (p,z) = generationFlatToPhysical z ∧
      fderiv ℂ (fun w => M (p,w)) z = fderiv ℂ generationFlatToPhysical z ∧
      (∀ᶠ q in 𝓝 (p,z), ∀ t : Segment, Φ q t = q.2 +
        (∫ s in (initial : ℝ)..(t : ℝ),
          let u := Set.projIcc (0 : ℝ) 1 zero_le_one s
          (3 : ℂ) • actualGenerationMoserField P i g F (q.1, 3 * ((u : ℝ) : ℂ) - 1, Φ q u))) ∧
      ∀ᶠ q in 𝓝 (p,z),
        m q = contactMoserMultiplier (initial : ℝ)
          (fun t => contactMoserRate (actualHilbertGap P (g q.1) (F q.1) i) (3 * (t : ℂ) - 1) 3
            (fun w => (3 : ℂ) • actualGenerationMoserField P i g F (q.1,3 * (t : ℂ) - 1,w))
            (Φ q (Set.projIcc 0 1 zero_le_one t))) (endpoint : ℝ) ∧ m q ≠ 0 ∧
        ∀ v : P9Pt, generationHilbertFrameSign i *
          hilbertForm (g q.1) (F q.1) P.physicalChart i (M q)
            (fderiv ℂ (fun w => M (q.1,w)) q.2 v) = m q * k5AlphaCLM q.2 v := by
  dsimp only
  let initial : Segment := ⟨(1 : ℝ) / 3, by norm_num, by norm_num⟩
  let endpoint : Segment := ⟨(2 : ℝ) / 3, by norm_num, by norm_num⟩
  let θ := fun s : ℂ => 3 * s - 1
  let ready := fun q : U × ℂ × P9Pt => (q.1,θ q.2.1,q.2.2)
  let field := actualGenerationMoserField P i g F
  let Y := fun q => (3 : ℂ) • field (ready q)
  let γ := fun u => actualHilbertGap P (g u) (F u) i
  have hPres := hP
  have hSky := hz
  obtain ⟨_, _, _, _, hto, _, δ, D, hδ, hD, hCharts⟩ := hPres
  obtain ⟨⟨hz0,hz1,hz3⟩,hz2,hz4⟩ := hSky
  have hTube : z ∈ k5Tube δ D :=
    ⟨by simpa [hz0] using hδ, by simpa [hz1] using hδ, by simpa [hz3] using hδ,
      hz2.trans_lt hD,hz4.trans_lt hD⟩
  have hχ := (hCharts i).1 z hTube
  have hBase : hitBase (P.physicalChart i) (P.toPhysical i z) = 0 := by
    rw [hto]
    funext b
    unfold hitBase
    split_ifs <;> simp [generationFlatToPhysical, hz0, hz1, hz3]
  have hγ : AnalyticAt ℂ (fun q : U × P9Pt => γ q.1 q.2) (p,z) :=
    analyticAt_actualHilbertGap_joint P i g F (p,z) hχ
      (fun a b => by simpa only [hBase] using hG a b)
      (fun a b => by simpa only [hBase] using hF a b)
  have hγ0 : γ p z = 0 := (actualHilbertGap_firstJet_on_compactSky hP hNormal hR hRadial i z hz).1
  have hθ (s : ℂ) : AnalyticAt ℂ θ s :=
    (analyticAt_const.fun_mul analyticAt_id).fun_sub analyticAt_const
  have hθ0 : θ ((initial : ℝ) : ℂ) = 0 := by norm_num [θ,initial]
  have hθ1 : θ ((endpoint : ℝ) : ℂ) = 1 := by norm_num [θ,endpoint]
  have hClock (s : ℝ) : HasDerivAt (fun t : ℝ => θ (t : ℂ)) (3 : ℂ) s := by
    have hc : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) s := by
      exact Complex.ofRealCLM.hasDerivAt
    simpa only [θ, mul_one] using! (hc.const_mul (3 : ℂ)).sub_const 1
  have hData (t : ℂ) := actualGenerationMoserField_near_compactSky P hP i g F p t z hz
    hNormal hR hRadial hG hF
  have hReady (q : U × ℂ × P9Pt) : AnalyticAt ℂ ready q := by
    have ht : AnalyticAt ℂ (fun v : U × ℂ × P9Pt => v.2.1) q := analyticAt_fst.comp analyticAt_snd
    have hs : AnalyticAt ℂ (fun v : U × ℂ × P9Pt => v.2.2) q := analyticAt_snd.comp analyticAt_snd
    have hTime : AnalyticAt ℂ (fun v : U × ℂ × P9Pt => θ v.2.1) q :=
      (hθ q.2.1).comp (f := fun v : U × ℂ × P9Pt => v.2.1) (x := q) ht
    exact analyticAt_fst.prod (hTime.prod hs)
  have hY (t : Segment) : AnalyticAt ℂ Y (p,((t : ℝ) : ℂ),z) :=
    ((hData (θ ((t : ℝ) : ℂ))).1.comp (f := ready) (x := (p,((t : ℝ) : ℂ),z))
      (hReady (p,((t : ℝ) : ℂ),z))).fun_const_smul (c := (3 : ℂ))
  have h0 (t : Segment) : Y (p,((t : ℝ) : ℂ),z) = 0 := by
    change (3 : ℂ) • field (p,θ ((t : ℝ) : ℂ),z) = 0
    have hfield : field (p,θ ((t : ℝ) : ℂ),z) = 0 := (hData (θ ((t : ℝ) : ℂ))).2.2.1
    rw [hfield]
    simp
  have hYd (t : Segment) :
      HasFDerivAt (fun w => Y (p,((t : ℝ) : ℂ),w)) (0 : P9Pt →L[ℂ] P9Pt) z := by
    have h := ((hData (θ ((t : ℝ) : ℂ))).2.2.2).fun_const_smul (c := (3 : ℂ))
    have he : (3 : ℂ) • (0 : P9Pt →L[ℂ] P9Pt) = 0 := by ext v j; simp
    rwa [he] at h
  have hContact (t : Segment) : ∀ᶠ q in 𝓝 (p,((t : ℝ) : ℂ),z),
      let α := generationMoserPathForm (γ q.1) (θ q.2.1)
      α q.2.2 (Y q) = 0 ∧ ∀ w, α q.2.2 w = 0 →
        formDeriv α q.2.2 (Y q) w = -((3 : ℂ) * γ q.1 q.2.2 w) := by
    have hc : ContinuousAt ready (p,((t : ℝ) : ℂ),z) := (hReady _).continuousAt
    filter_upwards [hc.tendsto.eventually ((hData (θ ((t : ℝ) : ℂ))).2.1)] with q hq
    let α := generationMoserPathForm (γ q.1) (θ q.2.1)
    let u := field (ready q)
    have hh : α q.2.2 u = 0 := hq.1
    refine ⟨?_,?_⟩
    · change α q.2.2 ((3 : ℂ) • u) = 0
      simp [map_smul, hh]
    · intro w hw
      have ho : formDeriv α q.2.2 u w = -γ q.1 q.2.2 w := hq.2 w hw
      change formDeriv α q.2.2 ((3 : ℂ) • u) w = -((3 : ℂ) * γ q.1 q.2.2 w)
      simp only [formDeriv, map_smul, _root_.smul_apply, smul_eq_mul] at ho ⊢
      rw [← mul_sub, ho]
      ring
  obtain ⟨Φ,m,hΦ,hΦ0,hJet,hI,hm,hPull⟩ := analyticMoserTrajectory_contactMultiplier lift γ θ
    (3 : ℂ) Y p z initial endpoint (by norm_num [initial]) (by norm_num [endpoint])
    (by norm_num [initial,endpoint]) hθ0 hθ hClock hγ hγ0 hY h0 hYd hContact
  let read := fun q => Φ q endpoint
  let M := fun q => P.toPhysical i (read q)
  have hRead0 : read (p,z) = z :=
    congrArg (fun f : C(Segment, P9Pt) => f endpoint) hΦ0
  have hReadAnalytic : AnalyticAt ℂ read (p,z) := by
    have hEval : AnalyticAt ℂ (fun f : C(Segment, P9Pt) => f endpoint) (Φ (p,z)) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := C(Segment, P9Pt)) (F := P9Pt)
        (ContinuousMap.evalCLM ℂ endpoint) _
    exact hEval.comp (f := Φ) (x := (p,z)) hΦ
  have hMAnalytic : AnalyticAt ℂ M (p,z) := by
    have hA : AnalyticAt ℂ (P.toPhysical i) (read (p,z)) := hRead0.symm ▸ hχ
    exact hA.comp (f := read) (x := (p,z)) hReadAnalytic
  obtain ⟨hValue,hDeriv⟩ := physicalMoserEndpoint_firstJet hP i z hz
    (fun w => read (p,w)) hRead0 (hJet endpoint)
  refine ⟨Φ,m,hΦ,hMAnalytic,hm,hΦ0,hJet endpoint,hValue,hDeriv,hI,?_⟩
  have hChartNear : ∀ᶠ q in 𝓝 (p,z), AnalyticAt ℂ (P.toPhysical i) (read q) := by
    have h := hReadAnalytic.continuousAt.tendsto
    rw [hRead0] at h
    exact h.eventually hχ.eventually_analyticAt
  filter_upwards [hPull,hChartNear,hReadAnalytic.eventually_analyticAt] with q hq hqχ hqA
  refine ⟨hq.1,hq.2.1,?_⟩
  intro v
  have hSlice : AnalyticAt ℂ (fun w => read (q.1,w)) q.2 :=
    hqA.comp (f := fun w : P9Pt => (q.1,w)) (x := q.2) (analyticAt_const.prod analyticAt_id)
  have hd := (hqχ.differentiableAt.hasFDerivAt.comp q.2 hSlice.differentiableAt.hasFDerivAt).fderiv
  have hdM : fderiv ℂ (fun w => M (q.1,w)) q.2 =
       (fderiv ℂ (P.toPhysical i) (read q)).comp
         (fderiv ℂ (fun w => read (q.1,w)) q.2) := hd
  have hSign : generationMoserPathForm (γ q.1) 1 (read q) =
      (generationHilbertFrameSign i • hilbertForm (g q.1) (F q.1) P.physicalChart i (M q)).comp
        (fderiv ℂ (P.toPhysical i) (read q)) := by
    unfold generationMoserPathForm γ actualHilbertGap
    rw [one_smul]
    abel
  have hEq := hq.2.2 v
  change generationMoserPathForm (γ q.1) (θ ((endpoint : ℝ) : ℂ))
    (read q) (fderiv ℂ (fun w => read (q.1,w)) q.2 v) = _ at hEq
  rw [hθ1,hSign] at hEq
  rw [hdM]
  simpa only [ContinuousLinearMap.comp_apply, _root_.smul_apply, smul_eq_mul] using hEq

/-- The card `T_6_3_actual_moser_contact_multiplier_from_marked_metric`. -/
theorem S_6_3_actual_moser_contact_multiplier_from_marked_metric_v1
    (card_h1 : T_6_3_actual_generation_moser_field_near_compact_sky)
    (card_h2 : T_6_3_actual_hilbert_gap_first_jet_on_compact_sky)
    (card_h3 : T_6_3_analytic_at_actual_hilbert_gap_joint)
    (card_h4 : T_6_3_analytic_moser_trajectory_contact_multiplier)
    (card_h5 : T_6_3_physical_moser_endpoint_first_jet)
    (card_h6 : T_holo_segment_lift) :
    T_6_3_actual_moser_contact_multiplier_from_marked_metric := by
  unfold T_6_3_actual_moser_contact_multiplier_from_marked_metric
  intro U x_3 x_4 x_5 P hP i g F p z hz Λ ρ R hNormal hR hRadial hG hF
  exact @actualMoserContactMultiplier_from_markedMetric card_h1 card_h2 card_h3 (fun _ => card_h4) card_h5 card_h6 U x_3 x_4 x_5 P hP i g F p z hz Λ ρ R hNormal hR hRadial hG hF

end ProjectiveTwistorEinsteinGerms.Cards
