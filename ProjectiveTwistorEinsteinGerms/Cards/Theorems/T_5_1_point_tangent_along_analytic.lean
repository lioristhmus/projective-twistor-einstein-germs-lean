module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_incidence_charts
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Internal auxiliary card (Lemma 5.1). -/
def T_5_1_point_tangent_along_analytic : Prop :=
  ∀ (F : ℂ × P9Pt → P9Pt) (Z V : ℂ → P9Pt),
    (AnalyticAt ℂ Z 0) →
    (AnalyticAt ℂ V 0) →
    (AnalyticAt ℂ F (0,Z 0)) →
    (AnalyticAt ℂ (fun p : ℂ × ℂ => fderiv ℂ (fun y => F (p.1,y)) (Z p.2) (V p.2)) (0,0))

end ProjectiveTwistorEinsteinGerms.Cards
