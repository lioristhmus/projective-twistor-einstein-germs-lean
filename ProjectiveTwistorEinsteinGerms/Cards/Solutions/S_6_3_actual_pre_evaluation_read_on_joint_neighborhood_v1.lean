module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_actual_pre_evaluation_read_on_joint_neighborhood
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_physical_launch_round_trip
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_stored_pre_evaluation_from_actual_material_hit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Tactic.LinearCombination

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set

open scoped Topology

/-- All angles near a retained direction and all launches near the mark
share an open neighborhood in which the stored scalar is read at the
actual material hit. Joint analyticity of the stored tuple supplies all
continuity conditions, including that of the direction at E4(x). -/
private theorem actualPreEvaluationReadOnJointNeighborhood (storedPhysicalLaunchRoundTrip : T_6_3_stored_physical_launch_round_trip) (storedPreEvaluationFromActualMaterialHit : T_4_2_sky_glue → T_6_3_stored_pre_evaluation_from_actual_material_hit)
    {k : ℕ} (base : Set (GenerationParam k)) (p : GenerationParam k) (hp : p ∈ base)
    (r : ℝ) (hr : 0 ≤ r) (W : GenerationParam k → ℂ → StoredRayTuple ℂ)
    (glue : T_4_2_sky_glue) (P : GenerationPresentation) (label : ℂ → ℂ)
    (g : ℂ → MetricField) (F : ℂ → Point → Matrix Index Index ℂ)
    (γ : ℂ → Point → Point → ℂ → Point) (A : ℂ → Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ)
    (ρ R K T : ℝ) (D : GenerationDomains) (S : ℂ → RayTuple K5Chart)
    (dom : HasCommonSkyBuffer D) (reg : ∀ c, StoredRayAnalyticOn base r D W c)
    (center : IsActualCentralStorage D (W p 0) (S 0))
    (data : ∀ᶠ s in 𝓝 (0:ℂ), IsHitFlowData (g s) (F s) (γ s) ρ R K T ∧
      IsHitTransition (F s) (γ s) T R P.physicalChart (hitTransition (F s) (γ s) T R P.physicalChart))
    (charts : ∀ᶠ s in 𝓝 (0:ℂ), IsLaunchChartNormalization P D (W p s)
      (generationRayTupleWithFrame P (label s) (g s) (F s) (γ s) (A s) R T) (S s))
    (i : K5Chart) (q : K5Dir) (hq : ‖q‖ ≤ 1)
    (angular : ‖preEvaluationOldAngle (W p 0) i 0 q‖ < 5/4) :
    let b := ((0:ℂ),(0:MPt),q)
    let u := fun t : ℂ × (MPt × K5Dir) => preEvaluationOldAngle (W p t.1) i t.2.1 t.2.2
    AnalyticAt ℂ u b ∧ ∀ᶠ t in 𝓝 b,
      let v := u t
      let H := (skyBranch (F t.1) (γ t.1) T R t.2.1 (P.physicalChart i) (v 0,v 1)).1
      let Z := storedMoser (W p t.1) i true H
      Z 2 = t.2.2 0 ∧ Z 4 = t.2.2 1 ∧ W p t.1 (.graphBeforeEvaluation i) t.2 = k5GraphU Z := by
  intro b u
  have buffer := dom
  obtain ⟨hR,hD,_,_,_,_,_,core,_,_,ranges⟩ := buffer
  have co := core 0 (Metric.mem_ball_self hR)
  have amp := Metric.mem_closedBall_self (x := (0:ℂ)) hr
  have ev (inv : Bool) : AnalyticAt ℂ (fun t : ℂ × MPt => storedEval (W p t.1) inv t.2) (0,0) := by
    apply analyticAt_pi_iff.mpr
    intro j
    exact ((reg (.evaluation inv j)) (p,0,0) ⟨hp,amp,(ranges _).2.2.1 (co.1 inv j)⟩).comp
      (f := fun t : ℂ × MPt => (p,t)) (analyticAt_const.prod analyticAt_id)
  have zero := center
  generalize S 0 = Q at zero
  rcases Q with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  have launch : AnalyticAt ℂ (fun t : ℂ × (MPt × K5Dir) => (t.1,t.2.1)) b :=
    analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)
  have e := (ev false).comp (f := fun t : ℂ × (MPt × K5Dir) => (t.1,t.2.1)) launch
  have readArg : AnalyticAt ℂ (fun t : ℂ × (MPt × K5Dir) => (p,t.1,storedEval (W p t.1) false t.2.1,t.2.2)) b :=
    analyticAt_const.prod (analyticAt_fst.prod (e.prod (analyticAt_snd.comp analyticAt_snd)))
  have au : AnalyticAt ℂ u b := by
    apply analyticAt_pi_iff.mpr
    intro j
    have h := (reg (.graphDirectionInverse i j)) (p,0,(0,q))
      ⟨hp,amp,(ranges _).2.2.1 ((co.2.2 i q (hq.trans_lt hD)).2.2 j)⟩
    rw [← zero.1] at h
    exact h.comp (f := fun t : ℂ × (MPt × K5Dir) => (p,t.1,storedEval (W p t.1) false t.2.1,t.2.2)) readArg
  refine ⟨au,?_⟩
  have lands : ∀ᶠ t in 𝓝 b, storedEval (W p t.1) false t.2.1 ∈ Metric.ball (0:MPt) D.pointRadius := by
    apply e.continuousAt.preimage_mem_nhds
    change Metric.ball (0:MPt) D.pointRadius ∈ 𝓝 (storedEval (W p 0) false 0)
    rw [zero.1]
    exact Metric.ball_mem_nhds _ hR
  have dir := au.continuousAt.norm.eventually_lt continuousAt_const angular
  have rt := storedPhysicalLaunchRoundTrip P D (W p) _ S dom center charts (ev false) (ev true).continuousAt
  have rad := data.self_of_nhds.1.1
  have pt : ContinuousAt (fun t : ℂ × (MPt × K5Dir) => t.2.1) b := continuous_fst.continuousAt.comp continuous_snd.continuousAt
  have qt : ContinuousAt (fun t : ℂ × (MPt × K5Dir) => t.2.2) b := continuous_snd.continuousAt.comp continuous_snd.continuousAt
  have small := pt.norm.eventually_lt continuousAt_const (show ‖(0:MPt)‖ < R/5 by rw [norm_zero]; linarith)
  have angle := qt.norm.eventually_lt continuousAt_const (hq.trans_lt hD)
  have st := (continuous_fst.continuousAt (x := b)).tendsto
  filter_upwards [st.eventually charts,st.eventually data,lands,dir,small,angle,launch.continuousAt.tendsto.eventually rt]
    with t hc hd hl hu hx hq' back
  exact storedPreEvaluationFromActualMaterialHit glue P (label t.1) (g t.1) (F t.1) (γ t.1) (A t.1)
    ρ R K T hd.1 hd.2 D (W p t.1) (S t.1) hc i t.2.2 hq' t.2.1 hx hl back
    ((norm_le_pi_norm _ 0).trans_lt hu) ((norm_le_pi_norm _ 1).trans_lt hu)

/-- The card `T_6_3_actual_pre_evaluation_read_on_joint_neighborhood`. -/
theorem S_6_3_actual_pre_evaluation_read_on_joint_neighborhood_v1
    (h1 : T_6_3_stored_physical_launch_round_trip)
    (h2 : T_6_3_stored_pre_evaluation_from_actual_material_hit)
    (h3 : T_4_2_sky_glue) :
    T_6_3_actual_pre_evaluation_read_on_joint_neighborhood := by
  unfold T_6_3_actual_pre_evaluation_read_on_joint_neighborhood
  intro k base p hp r hr W P label g F γ A ρ R K T D S dom reg center data charts i q hq angular
  exact @actualPreEvaluationReadOnJointNeighborhood h1 (fun _ => h2) k base p hp r hr W h3 P label g F γ A ρ R K T D S dom reg center data charts i q hq angular

end ProjectiveTwistorEinsteinGerms.Cards
