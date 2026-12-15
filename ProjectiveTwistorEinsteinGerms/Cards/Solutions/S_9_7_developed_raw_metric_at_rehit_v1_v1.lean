module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_7_developed_raw_metric_at_rehit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_ft14_step_jet_calculus_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Set Filter Matrix
open scoped Topology

private theorem jointNormalJacobianAnalytic (χ : ℂ → MPt → MPt) (p : ℂ × MPt)
    (hχ : AnalyticAt ℂ (fun q : ℂ × MPt => χ q.1 q.2) p) (a b : Index) :
    AnalyticAt ℂ (fun q : ℂ × MPt => ActualNonlinearMetricPullback.jacobian (χ q.1) q.2 a b) p := by
  let v := (Pi.single b (1 : ℂ) : MPt)
  let pr : MPt →L[ℂ] ℂ := ContinuousLinearMap.proj a
  let form := pr.comp (ContinuousLinearMap.apply ℂ MPt ((0 : ℂ), v))
  have hD : AnalyticAt ℂ (fun q : ℂ × MPt => form (fderiv ℂ (fun y : ℂ × MPt => χ y.1 y.2) q)) p :=
    (form.analyticAt _).comp_of_eq hχ.fderiv rfl
  refine hD.congr ?_
  filter_upwards [hχ.eventually_analyticAt] with q hq
  have hs : HasFDerivAt (fun x : MPt => (q.1, x))
      ((0 : MPt →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ MPt)) q.2 :=
    (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
  have h := (hq.differentiableAt.hasFDerivAt.comp q.2 hs).fderiv
  rw [ActualNonlinearMetricPullback.jacobian_apply]
  change fderiv ℂ (fun y : ℂ × MPt => χ y.1 y.2) q (0, v) a =
    fderiv ℂ (χ q.1) q.2 v a
  exact (congrArg (fun d : MPt →L[ℂ] MPt => d v a) h).symm

theorem S_9_7_developed_raw_metric_at_rehit_v1_v1
    (hCal : T_5_ft14_step_jet_calculus_v1) : T_9_7_developed_raw_metric_at_rehit_v1 := by
  intro N P Λ C D L A R hTr hRead hR hRadius i z hz X χ hX0 hX hχ hMetric a b
  let G := fun p : ℂ × MPt => L.rawMetric p.1 p.2 a b
  let H := fun p : ℂ × MPt => ActualNonlinearMetricPullback.pullback
    (L.toNormal p.1) (L.metric p.1) p.2 a b
  let J := fun p : ℂ × MPt => ActualNonlinearMetricPullback.jacobian (L.toNormal p.1) p.2
  have hG : AnalyticAt ℂ G (0, X 0) := by
    change AnalyticAt ℂ (fun p : ℂ × MPt => L.toRawSourceOpticalLift.rawMetric p.1 p.2 a b) (0, X 0)
    rw [hR]
    exact (hRead.2.2.2.1 (X 0) (ball_subset_ball hRadius hX0)).2 a b
  have hJ (a b : Index) : AnalyticAt ℂ (fun p => J p a b) (0, X 0) :=
    jointNormalJacobianAnalytic L.toNormal (0, X 0) hχ a b
  have hM (a b : Index) :
      AnalyticAt ℂ (fun p : ℂ × MPt => L.metric p.1 (χ p) a b) (0, X 0) :=
    (hMetric a b).comp_of_eq (analyticAt_fst.prod hχ) rfl
  have hH : AnalyticAt ℂ H (0, X 0) := by
    change AnalyticAt ℂ (fun p => ∑ t : Index, (∑ s : Index, J p s a * L.metric p.1 (χ p) s t) *
      J p t b) (0, X 0)
    exact Finset.analyticAt_fun_sum Finset.univ fun t _ =>
      (Finset.analyticAt_fun_sum Finset.univ fun s _ => (hJ s a).fun_mul (hM s t)).fun_mul (hJ t b)
  have hLine : ContinuousAt (fun x : MPt => ((0 : ℂ), x)) (X 0) :=
    continuousAt_const.prodMk continuousAt_id
  have hWindow : ∀ᶠ x in 𝓝 (X 0), x ∈ ball (0 : MPt) D.pointRadius :=
    isOpen_ball.mem_nhds hX0
  let E := fun p : ℂ × MPt => G p - H p
  have hE : AnalyticAt ℂ E (0, X 0) := hG.fun_sub hH
  have hSub := hCal.1.2.2.2.2.2.2.2.2.1
  have hEz : ∀ᶠ x in 𝓝 (X 0), jetTrunc N (fun ε => E (ε, x)) = 0 := by
    filter_upwards [hWindow, hLine.eventually hG.eventually_analyticAt,
      hLine.eventually hH.eventually_analyticAt] with x hx hg hh
    have hL : AnalyticAt ℂ (fun ε : ℂ => (ε, x)) 0 := analyticAt_id.prod analyticAt_const
    have hGx : AnalyticAt ℂ (fun ε => G (ε, x)) 0 := hg.comp_of_eq hL rfl
    have hHx : AnalyticAt ℂ (fun ε => H (ε, x)) 0 := hh.comp_of_eq hL rfl
    change jetTrunc N (fun ε => G (ε, x) - H (ε, x)) = 0
    have ht : jetTrunc N (fun ε => G (ε, x)) = jetTrunc N (fun ε => H (ε, x)) :=
      hTr.2.2.1 x hx a b
    rw [hSub N hGx hHx, ht, sub_self]
  have hArg : AnalyticAt ℂ (fun ε => (ε, X ε)) 0 := analyticAt_id.prod hX
  have hGx : AnalyticAt ℂ (fun ε => G (ε, X ε)) 0 := hG.comp_of_eq hArg rfl
  have hHx : AnalyticAt ℂ (fun ε => H (ε, X ε)) 0 := hH.comp_of_eq hArg rfl
  have h := hCal.2.1.2.2.2.2.2.2.2.1 N E X hE
    (fun c => ((ContinuousLinearMap.proj (R := ℂ) c : MPt →L[ℂ] ℂ).analyticAt _).comp hX) hEz
  change jetTrunc N (fun ε => G (ε, X ε) - H (ε, X ε)) = 0 at h
  rw [hSub N hGx hHx] at h
  exact sub_eq_zero.mp h

end ProjectiveTwistorEinsteinGerms.Cards

end
