module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_patch_from_marked_metric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_generation_moser_field_near_compact_sky_with_uniqueness
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_moser_contact_multiplier_from_marked_metric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_eventually_actual_moser_path_in_open
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_is_open_model_tube
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_moser_path_solves_of_integral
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

open FixedTangent PlaneWaves CoordinateFields AnalyticRadialLift Set Filter

open scoped Topology Interval

local notation "MoserPath" => C(Segment, P9Pt)

set_option maxHeartbeats 1100000 in
/-- Recover the real trajectory and its chart equations from the same
local path and multiplier already constructed at the physical endpoint. -/
private theorem actualMoserPatch_from_markedMetric (actualGenerationMoserField_near_compactSky_with_uniqueness : T_6_3_actual_generation_moser_field_near_compact_sky_with_uniqueness) (actualMoserContactMultiplier_from_markedMetric : T_holo_segment_lift → T_6_3_actual_moser_contact_multiplier_from_marked_metric) (eventually_actualMoser_path_in_open : T_6_3_eventually_actual_moser_path_in_open) (isOpen_modelTube : T_6_3_is_open_model_tube) (moserPathSolves_of_integral : T_6_3_moser_path_solves_of_integral) (lift : T_holo_segment_lift)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℂ U] [CompleteSpace U]
    (P : GenerationPresentation) (hP : IsGenerationPresentation P) (i : K5Chart)
    (g : U → MetricField) (F : U → Point → Matrix Index Index ℂ)
    (p : U) (z : P9Pt) (hz : CompactModelSky z) {Λ : ℂ} {ρ R : ℝ}
    (hNormal : IsMarkedNormalEinsteinOn Λ (g p) ρ) (hR : 0 < R)
    (hRadial : IsRadialFrameOn (g p) R (F p))
    (hG : ∀ a b, AnalyticAt ℂ (fun q : U × Point => g q.1 q.2 a b) (p, 0))
    (hF : ∀ a b, AnalyticAt ℂ (fun q : U × Point => F q.1 q.2 a b) (p, 0)) :
    ∃ (Φ : U × P9Pt → MoserPath) (m : U × P9Pt → ℂ),
      let M := fun q => P.toPhysical i (Φ q moserFinalTime)
      AnalyticAt ℂ Φ (p,z) ∧ AnalyticAt ℂ M (p,z) ∧ AnalyticAt ℂ m (p,z) ∧
      Φ (p,z) = ContinuousMap.const Segment z ∧ M (p,z) = generationFlatToPhysical z ∧
      fderiv ℂ (fun w => M (p,w)) z = fderiv ℂ generationFlatToPhysical z ∧
      ∀ᶠ q in 𝓝 (p,z), ActualMoserPathData P i g F q (Φ q) (m q) ∧
        actualMoserPullback P i g F M m q := by
  obtain ⟨Φ,m,hΦ,hM,hm,hΦ0,_,hM0,hMd,hIntegral,hPull⟩ :=
    actualMoserContactMultiplier_from_markedMetric lift P hP i g F p z hz
      hNormal hR hRadial hG hF
  have hPres := hP
  obtain ⟨_,_,_,_,_,_,δ,D,hδ,hD,hCharts⟩ := hPres
  obtain ⟨⟨hz0,hz1,hz3⟩,hz2,hz4⟩ := hz
  have hTube : z ∈ k5Tube δ D :=
    ⟨by simpa [hz0] using hδ, by simpa [hz1] using hδ, by simpa [hz3] using hδ,
      hz2.trans_lt hD,hz4.trans_lt hD⟩
  let clock := fun s : ℂ => 3 * s - 1
  let source := fun v : U × ℂ × P9Pt => (v.1,clock v.2.1,v.2.2)
  let Y := actualMoserRescaledField P i g F
  let O := {v : U × ℂ × P9Pt | AnalyticAt ℂ Y v ∧ v.2.2 ∈ k5Tube δ D ∧
    ActualMoserRegularAt P i g F (source v)}
  have hSource (v : U × ℂ × P9Pt) : AnalyticAt ℂ source v := by
    have ht : AnalyticAt ℂ (fun q : U × ℂ × P9Pt => q.2.1) v :=
      analyticAt_fst.comp analyticAt_snd
    have hx : AnalyticAt ℂ (fun q : U × ℂ × P9Pt => q.2.2) v :=
      analyticAt_snd.comp analyticAt_snd
    exact analyticAt_fst.prod (((analyticAt_const.fun_mul ht).fun_sub analyticAt_const).prod hx)
  have hO (s : Segment) : (p,((s : ℝ) : ℂ),z) ∈ interior O := by
    let v : U × ℂ × P9Pt := (p,((s : ℝ) : ℂ),z)
    have h := actualGenerationMoserField_near_compactSky_with_uniqueness P hP i g F p (clock ((s : ℝ) : ℂ)) z
      ⟨⟨hz0,hz1,hz3⟩,hz2,hz4⟩ hNormal hR hRadial hG hF
    have hA : AnalyticAt ℂ Y v :=
      (h.1.1.comp (f := source) (x := v) (hSource v)).fun_const_smul (c := (3 : ℂ))
    have hTubeN : ∀ᶠ w : U × ℂ × P9Pt in 𝓝 v, w.2.2 ∈ k5Tube δ D :=
      (continuous_snd.comp continuous_snd).continuousAt ((isOpen_modelTube δ D).mem_nhds hTube)
    have hReg : ∀ᶠ w in 𝓝 (source v), ActualMoserRegularAt P i g F w :=
      h.1.1.eventually_analyticAt.and h.2.eventually_nhds
    exact mem_interior_iff_mem_nhds.mpr
      (hA.eventually_analyticAt.and
        (hTubeN.and ((hSource v).continuousAt.tendsto.eventually hReg)))
  have hTrack := eventually_actualMoser_path_in_open p z Φ hΦ.continuousAt hΦ0
    (interior O) isOpen_interior hO
  refine ⟨Φ,m,hΦ,hM,hm,hΦ0,hM0,hMd,?_⟩
  filter_upwards [hIntegral,hPull,hTrack] with q hqI hqPull hqTrack
  have hAll (s : Segment) : (q.1,((s : ℝ) : ℂ),Φ q s) ∈ O :=
    interior_subset (hqTrack s)
  have hAlong (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      let u := actualMoserRealFlow (Φ q) t
      P.fromPhysical i (P.toPhysical i u) = u ∧ ActualMoserRegularAt P i g F (q.1,(t : ℂ),u) := by
    let s := Set.projIcc (0 : ℝ) 1 zero_le_one ((t + 1) / 3)
    have htime : (s : ℝ) = (t + 1) / 3 :=
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (by constructor <;> linarith [ht.1,ht.2]))
    have hClock : clock ((s : ℝ) : ℂ) = (t : ℂ) := by
      rw [htime]
      push_cast [clock]
      ring
    have ha := (hAll s).2
    have he : P.fromPhysical i (P.toPhysical i (Φ q s)) = Φ q s :=
      ((hCharts i).2 _ ha.1).2.1
    refine ⟨he,?_⟩
    have h := ha.2
    change ActualMoserRegularAt P i g F (q.1,clock ((s : ℝ) : ℂ),Φ q s) at h
    rwa [hClock] at h
  refine ⟨⟨moserPathSolves_of_integral Y q (Φ q) (fun s => (hAll s).1) hqI,
    hqPull.1,hqPull.2.1,?_,fun t ht => (hAlong t ht).2⟩,hqPull.2.2⟩
  intro t ht
  have h := hAlong t ht
  exact ⟨h.1,(h.2.2.self_of_nhds _).mp rfl⟩

/-- The card `T_6_3_actual_moser_patch_from_marked_metric`. -/
theorem S_6_3_actual_moser_patch_from_marked_metric_v1
    (card_h1 : T_6_3_actual_generation_moser_field_near_compact_sky_with_uniqueness)
    (card_h2 : T_6_3_actual_moser_contact_multiplier_from_marked_metric)
    (card_h3 : T_6_3_eventually_actual_moser_path_in_open)
    (card_h4 : T_6_3_is_open_model_tube)
    (card_h5 : T_6_3_moser_path_solves_of_integral)
    (card_h6 : T_holo_segment_lift) :
    T_6_3_actual_moser_patch_from_marked_metric := by
  unfold T_6_3_actual_moser_patch_from_marked_metric
  intro U x_3 x_4 x_5 P hP i g F p z hz Λ ρ R hNormal hR hRadial hG hF
  exact @actualMoserPatch_from_markedMetric card_h1 (fun _ => card_h2) card_h3 card_h4 card_h5 card_h6 U x_3 x_4 x_5 P hP i g F p z hz Λ ρ R hNormal hR hRadial hG hF

end ProjectiveTwistorEinsteinGerms.Cards
