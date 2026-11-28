module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_tr_analytic_at_partial_fderiv
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent CoordinateFields

open scoped Topology

private theorem tr_analyticAt_partial_fderiv {P E : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {f : P × E → ℂ} {y₀ : P × E}
    (hf : AnalyticAt ℂ f y₀) (v : E) :
    AnalyticAt ℂ (fun y : P × E => fderiv ℂ (fun x => f (y.1, x)) y.2 v) y₀ := by
  have h1 : AnalyticAt ℂ (fun y : P × E => fderiv ℂ f y ((0 : P), v)) y₀ :=
    AnalyticAt.comp (g := fun L : P × E →L[ℂ] ℂ => L ((0 : P), v)) (f := fderiv ℂ f)
      ((ContinuousLinearMap.apply ℂ ℂ ((0 : P), v)).analyticAt _) hf.fderiv
  refine h1.congr ?_
  filter_upwards [hf.eventually_analyticAt] with y hy
  have hd : HasFDerivAt (fun x => f (y.1, x))
      ((fderiv ℂ f y).comp (ContinuousLinearMap.inr ℂ P E)) y.2 :=
    hy.differentiableAt.hasFDerivAt.comp y.2 (hasFDerivAt_prodMk_right y.1 y.2)
  rw [hd.fderiv]
  rfl

/-- The card `T_6_3_tr_analytic_at_partial_fderiv`. -/
theorem S_6_3_tr_analytic_at_partial_fderiv_v1 :
    T_6_3_tr_analytic_at_partial_fderiv := by
  unfold T_6_3_tr_analytic_at_partial_fderiv
  intro P E x_3 x_4 x_5 x_6 f y₀ hf v
  exact @tr_analyticAt_partial_fderiv P E x_3 x_4 x_5 x_6 f y₀ hf v

end ProjectiveTwistorEinsteinGerms.Cards
