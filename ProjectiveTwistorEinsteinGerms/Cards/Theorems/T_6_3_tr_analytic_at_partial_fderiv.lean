module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_group_interfaces_v1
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

/-- Statement of `tr_analyticAt_partial_fderiv`. -/
def T_6_3_tr_analytic_at_partial_fderiv : Prop :=
  ∀ {P : Type}, ∀ {E : Type}, ∀ [NormedAddCommGroup P], ∀ [NormedSpace ℂ P], ∀ [NormedAddCommGroup E], ∀ [NormedSpace ℂ E], ∀ {f : P × E → ℂ}, ∀ {y₀ : P × E}, (AnalyticAt ℂ f y₀) → ∀ (v : E), AnalyticAt ℂ (fun y : P × E => fderiv ℂ (fun x => f (y.1, x)) y.2 v) y₀

end ProjectiveTwistorEinsteinGerms.Cards
