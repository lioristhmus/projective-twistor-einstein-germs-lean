module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Internal auxiliary card (§6.3): if `F : ℂ × E → ℂ` is analytic at `z`, then for every fixed
spatial direction `v` the spatial directional derivative `w ↦ D(p ↦ F (w.1, p))(w.2) v` is
analytic at `z`. -/
def T_6_3_finite_graph_partial_analytic : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : ℂ × E → ℂ} {z : ℂ × E},
    AnalyticAt ℂ F z → ∀ (v : E),
    AnalyticAt ℂ (fun w : ℂ × E => fderiv ℂ (fun p => F (w.1,p)) w.2 v) z

end ProjectiveTwistorEinsteinGerms.Cards
