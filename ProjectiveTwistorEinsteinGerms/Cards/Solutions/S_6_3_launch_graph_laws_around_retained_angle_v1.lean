module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_launch_graph_laws_around_retained_angle
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter

open scoped Topology

/-- The sixth graph conjunct of the successor chart normalization, as a joint germ in
position and angle around a retained angle, with the joint analyticity of the
pre-evaluation graph. -/
private theorem launchGraphLawsAroundRetainedAngle
    {k : ℕ} (base : Set (GenerationParam k)) (p : GenerationParam k) (hp : p ∈ base)
    (Tc : ℝ) (hTc : 0 ≤ Tc) (P : GenerationPresentation) (D : GenerationDomains)
    (W : GenerationParam k → ℂ → StoredRayTuple ℂ) (physical normalized : ℂ → RayTuple K5Chart)
    (dom : HasCommonSkyBuffer D) (reg : ∀ s, StoredRayAnalyticOn base Tc D W s)
    (charts : ∀ᶠ s in 𝓝 (0:ℂ),
      IsLaunchChartNormalization P D (W p s) (physical s) (normalized s))
    (i : K5Chart) (q : K5Dir) (hq : ‖q‖ ≤ 1) :
    AnalyticAt ℂ (fun z : ℂ × (MPt × K5Dir) => W p z.1 (.graphBeforeEvaluation i) z.2) (0,0,q) ∧
    ∀ᶠ z : MPt × K5Dir in 𝓝 (0,q), ∀ᶠ s in 𝓝 (0:ℂ),
      W p s (.graph i) z = W p s (.graphBeforeEvaluation i) (storedEval (W p s) true z.1,z.2) := by
  obtain ⟨hr,hd,_,_,_,_,_,core,_,_,parent⟩ := dom
  have mem := (parent (.graphBeforeEvaluation i)).2.2.1
    ((core 0 (Metric.mem_ball_self hr)).2.2 i q (hq.trans_lt hd)).2.1
  refine ⟨((reg (.graphBeforeEvaluation i)) (p,0,(0,q))
    ⟨hp,Metric.mem_closedBall_self hTc,mem⟩).comp
      (f := fun z : ℂ × (MPt × K5Dir) => (p,z)) (x := ((0:ℂ),(0:MPt),q))
      (analyticAt_const.prod analyticAt_id),?_⟩
  have domain := ((Metric.isOpen_ball (x := (0:MPt)) (ε := D.pointRadius)).prod
    (isOpen_lt continuous_norm continuous_const : IsOpen {v : K5Dir | ‖v‖ < D.directionRadius})).mem_nhds
    (show ((0:MPt),q) ∈ Metric.ball 0 D.pointRadius ×ˢ {v : K5Dir | ‖v‖ < D.directionRadius}
      from ⟨Metric.mem_ball_self hr,hq.trans_lt hd⟩)
  filter_upwards [domain] with z hz
  filter_upwards [charts] with s h
  generalize physical s = Q at h
  generalize normalized s = S at h
  rcases Q with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  rcases S with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  exact ((h.2.2 z.1 hz.1).2.2.2.2 i z.2 hz.2).2.2.2.2.2.1

/-- The card `T_6_3_launch_graph_laws_around_retained_angle`. -/
theorem S_6_3_launch_graph_laws_around_retained_angle_v1 :
    T_6_3_launch_graph_laws_around_retained_angle := by
  unfold T_6_3_launch_graph_laws_around_retained_angle
  intro k base p hp Tc hTc P D W physical normalized dom reg charts i q hq
  exact @launchGraphLawsAroundRetainedAngle k base p hp Tc hTc P D W physical normalized dom reg charts i q hq

end ProjectiveTwistorEinsteinGerms.Cards
