module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_selected_physical_jacobi_graph
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_parallel_sky_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_metric_tidal_regularity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_screen_tidal_symmetric
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_metric_screen_ricci
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_normalized_jacobi_ode
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_normalized_jacobi_graph
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

theorem S_5_3_selected_physical_jacobi_graph_v1
    (parallel : T_5_3_parallel_sky_frame) (regular : T_5_3_metric_tidal_regularity)
    (symmetric : T_5_3_screen_tidal_symmetric) (trace : T_5_3_metric_screen_ricci)
    (solve : T_5_3_normalized_jacobi_ode) (graph : T_5_3_normalized_jacobi_graph) : T_5_3_selected_physical_jacobi_graph := by
  intro g F γ ρ R K T flow c w retained η
  let b := hitBase c w
  let k := canonDir F c w
  have ⟨rPos,buffer,hρ,_,metric,_,geod,speed,stay,flowA,_,_,_⟩ := flow
  have nr : ‖b‖ < R := retained.1
  have nk : ‖k‖ < K := speed c b (hitDir w) nr retained.2.1 retained.2.2
  have tPos : 0 < T := (mul_pos (by norm_num : (0 : ℝ) < 3) rPos).trans_le buffer
  obtain ⟨H,frame⟩ := parallel g F γ ρ R K T flow b c (hitDir w) nr retained.2.1 retained.2.2
  let E := fun t : ℂ => fun j : Fin 2 => (H t).col (1,j)
  let Rκ := fun t => opticalScreenCurvature g (η t) (deriv η t) (E t)
  have inMetric (t : ℂ) (ht : ‖t‖ < T) : ‖η t‖ < ρ := stay b k t nr nk ht
  have gSymm (t : ℂ) (ht : ‖t‖ < T) :
      ∀ᶠ y in 𝓝 (η t), ∀ i j, g y i j = g y j i := by
    have whereG : ∀ᶠ y : Point in 𝓝 (η t), ‖y‖ < ρ :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds (inMetric t ht)
    exact whereG.mono fun y hy => (metric y hy).2.1
  have atη (t : ℂ) (ht : ‖t‖ < T) : AnalyticAt ℂ η t :=
    (flowA (b,k,t) ⟨nr,nk,ht⟩).comp (f := fun t : ℂ => (b,k,t))
      (analyticAt_const.prod (analyticAt_const.prod analyticAt_id))
  have forR (i j : Fin 2) : DifferentiableOn ℂ (fun t => Rκ t i j) (Metric.ball (0 : ℂ) T) := by
    intro t ht
    have short : ‖t‖ < T := by simpa only [Metric.mem_ball,dist_zero_right] using ht
    have actual := metric (η t) (inMetric t short)
    exact (regular g η (deriv η) E t actual.1 actual.2.2 (atη t short).differentiableAt
      ((geod.2 b k nr nk).2.2 t short).differentiableAt
      (fun l => ((frame t short).2.2.2 (1,l)).differentiableAt) i j).differentiableWithinAt
  obtain ⟨Y,V,Z,W,pair⟩ := solve T Rκ tPos forR
  have sym (t : ℂ) (ht : ‖t‖ < T) : (Rκ t).transpose = Rκ t :=
    symmetric g (η t) (deriv η t) (E t) (metric _ (inMetric t ht)).1
      (metric _ (inMetric t ht)).2.2 (gSymm t ht)
  obtain ⟨δ,hδ,within,read⟩ := graph T Rκ Y V Z W tPos sym pair
  refine ⟨H,Y,V,Z,W,δ,frame,pair,forR,hδ,within,?_⟩
  intro t ht
  let M := fun s => (Y s)⁻¹ * Z s
  have short := ht.trans_le within
  have atBall : t ∈ Metric.ball (0 : ℂ) T := by simpa only [Metric.mem_ball,dist_zero_right] using short
  have Yh (i j : Fin 2) : AnalyticAt ℂ (fun s => Y s i j) t := by
    apply DifferentiableOn.analyticAt (s := Metric.ball (0 : ℂ) T) _ (Metric.isOpen_ball.mem_nhds atBall)
    intro s hs
    have h : ‖s‖ < T := by simpa only [Metric.mem_ball,dist_zero_right] using hs
    exact ((pair.2.2.2.2 s h i j).1).differentiableAt.differentiableWithinAt
  have Zh (i j : Fin 2) : AnalyticAt ℂ (fun s => Z s i j) t := by
    apply DifferentiableOn.analyticAt (s := Metric.ball (0 : ℂ) T) _ (Metric.isOpen_ball.mem_nhds atBall)
    intro s hs
    have h : ‖s‖ < T := by simpa only [Metric.mem_ball,dist_zero_right] using hs
    exact ((pair.2.2.2.2 s h i j).2.2.1).differentiableAt.differentiableWithinAt
  have output := read t ht
  have analytic : AnalyticAt ℂ (fun s i j => M s i j) t := by
    apply analyticAt_pi_iff.mpr
    intro i
    apply analyticAt_pi_iff.mpr
    intro j
    change AnalyticAt ℂ (fun s => ((Y s)⁻¹ * Z s) i j) t
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum Finset.univ fun a _ =>
      (AnalyticMatrixInverse.analyticAt_inverse_component Y Yh output.1 i a).fun_mul (Zh a j)
  have sameRicci := trace g (η t) (H t) (metric _ (inMetric t short)).1
    (metric _ (inMetric t short)).2.2 (gSymm t short) (frame t short).2.1 (frame t short).2.2.1
  change (opticalScreenCurvature g (η t) ((H t).col (0,0)) (E t)).trace =
    metricPair (Matrix.of (WaveMetricGeometry.ricci g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (η t)))
      ((H t).col (0,0)) ((H t).col (0,0)) at sameRicci
  rw [(frame t short).1] at sameRicci
  exact ⟨analytic,output.2.2.1,output.2.2.2.1,
    output.2.2.2.2.2.trans (congrArg (fun a : ℂ => (1/2 : ℂ) * a) sameRicci)⟩

#print axioms S_5_3_selected_physical_jacobi_graph_v1

end ProjectiveTwistorEinsteinGerms.Cards
