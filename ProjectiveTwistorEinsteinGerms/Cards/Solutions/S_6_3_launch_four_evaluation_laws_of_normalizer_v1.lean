module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_four_evaluation_laws_of_normalizer
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

/-- The four-evaluation laws of a stored family that satisfies the successor chart
normalization for amplitudes near zero. -/
private theorem launchFourEvaluationLawsOfNormalizer
    {k : ℕ} (base : Set (GenerationParam k)) (p : GenerationParam k) (hp : p ∈ base)
    (Tc : ℝ) (hTc : 0 ≤ Tc) (P : GenerationPresentation) (D : GenerationDomains)
    (W : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (physical normalized : ℂ → RayTuple K5Chart)
    (dom : HasCommonSkyBuffer D) (reg : ∀ s, StoredRayAnalyticOn base Tc D W s)
    (center : IsActualCentralStorage D (W p 0) (normalized 0))
    (charts : ∀ᶠ ε in 𝓝 (0 : ℂ),
      IsLaunchChartNormalization P D (W p ε) (physical ε) (normalized ε)) :
    StoredFourEvaluationLaws (W p) := by
  obtain ⟨hr,hd,_,_,_,_,_,core,_,_,parent⟩ := dom
  have at0 := core 0 (Metric.mem_ball_self hr)
  have amp : (0:ℂ) ∈ Metric.closedBall 0 Tc := by simpa using hTc
  have ea (inv) : AnalyticAt ℂ (storedEvalFamily (W p) inv) (0,0) := by
    apply analyticAt_pi_iff.mpr
    intro j
    have mem := (parent (.evaluation inv j)).2.2.1 (at0.1 inv j)
    exact ((reg (.evaluation inv j)) (p,0,0) ⟨hp,amp,mem⟩).comp
      (f := fun z : ℂ × MPt => (p,z)) (analyticAt_const.prod analyticAt_id)
  have ga (i q) (hq : ‖q‖ ≤ 1) : AnalyticAt ℂ (preEvalGraph (W p) i q) (0,0) := by
    have mem := (parent (.graphBeforeEvaluation i)).2.2.1 (at0.2.2 i q (hq.trans_lt hd)).2.1
    exact ((reg (.graphBeforeEvaluation i)) (p,0,(0,q)) ⟨hp,amp,mem⟩).comp
      (f := fun z : ℂ × MPt => (p,z.1,z.2,q)) (x := ((0:ℂ),(0:MPt))) (analyticAt_const.prod (analyticAt_fst.prod
        (analyticAt_snd.prod analyticAt_const)))
  have init : storedEval (W p 0) true 0 = 0 ∧
      HasFDerivAt (storedEval (W p 0) false) (ContinuousLinearMap.id ℂ MPt) 0 := by
    generalize normalized 0 = S at center
    rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
    exact ⟨center.2.1,center.2.2.1⟩
  have laws (x) (hx : x ∈ Metric.ball (0 : MPt) D.pointRadius) :
      ∀ᶠ s in 𝓝 (0 : ℂ),
        storedEval (W p s) false (storedEval (W p s) true x) = x ∧
        storedEval (W p s) false x = generationEvaluation (fun q => preEvalGraph (W p) (false,false) q (s,x)) ∧
        ∀ i q, ‖q‖ ≤ 1 → W p s (.graph i) (x,q) =
          preEvalGraph (W p) i q (s,storedEval (W p s) true x) := by
    filter_upwards [charts] with s h
    generalize physical s = Q at h
    generalize normalized s = S at h
    rcases Q with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
    rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
    have a := h.2.2 x hx
    exact ⟨a.1,a.2.1,fun i q hq => (a.2.2.2.2 i q (hq.trans_lt hd)).2.2.2.2.2.1⟩
  have ball := Metric.ball_mem_nhds (0 : MPt) hr
  refine ⟨ea,ga,init.1,init.2,?_,?_,?_⟩
  · filter_upwards [ball] with x hx
    exact (laws x hx).mono fun _ h => h.1
  · filter_upwards [ball] with x hx
    exact (laws x hx).mono fun _ h => h.2.1
  · intro i q hq
    filter_upwards [ball] with x hx
    exact (laws x hx).mono fun _ h => h.2.2 i q hq

/-- The card `T_6_3_launch_four_evaluation_laws_of_normalizer`. -/
theorem S_6_3_launch_four_evaluation_laws_of_normalizer_v1 :
    T_6_3_launch_four_evaluation_laws_of_normalizer := by
  unfold T_6_3_launch_four_evaluation_laws_of_normalizer
  intro k base p hp Tc hTc P D W physical normalized dom reg center charts
  exact @launchFourEvaluationLawsOfNormalizer k base p hp Tc hTc P D W physical normalized dom reg center charts

end ProjectiveTwistorEinsteinGerms.Cards
