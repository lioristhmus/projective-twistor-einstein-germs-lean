module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_graph_partial_analytic
public import Mathlib.Analysis.Analytic.Linear

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

theorem S_6_3_finite_graph_partial_analytic_v1.main {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : ℂ × E → ℂ} {z : ℂ × E} (hF : AnalyticAt ℂ F z) (v : E) :
    AnalyticAt ℂ (fun w : ℂ × E => fderiv ℂ (fun p => F (w.1,p)) w.2 v) z := by
  have joint : AnalyticAt ℂ (fun w => fderiv ℂ F w ((0 : ℂ),v)) z :=
    ((ContinuousLinearMap.apply ℂ ℂ ((0 : ℂ),v)).analyticAt _).comp hF.fderiv
  refine joint.congr ?_
  filter_upwards [hF.eventually_analyticAt] with w hw
  have spatialDerivative := hw.differentiableAt.hasFDerivAt.comp w.2
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) w.1 w.2)
  exact (congrArg (fun L : E →L[ℂ] ℂ => L v) spatialDerivative.fderiv).symm

theorem S_6_3_finite_graph_partial_analytic_v1 : T_6_3_finite_graph_partial_analytic := by
  unfold T_6_3_finite_graph_partial_analytic
  exact S_6_3_finite_graph_partial_analytic_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
