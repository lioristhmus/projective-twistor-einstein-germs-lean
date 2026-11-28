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

/-- Internal auxiliary card (Lemma 5.1). The contact row of the composite is obtained by advancing the actual
spatial tangent along the two analytic maps. The identity holds as a germ
in amplitude, at a moving point based on the genuine overlap. -/
def T_5_1_point_composite_pullback_germ : Prop :=
  ∀ (F G : ℂ × P9Pt → P9Pt) (Z V : ℂ → P9Pt),
    (AnalyticAt ℂ Z 0) →
    (AnalyticAt ℂ G (0,Z 0)) →
    (AnalyticAt ℂ F (0,G (0,Z 0))) →
    (let Y := fun e => G (e,Z e)
    let W := fun e => fderiv ℂ (fun y => G (e,y)) (Z e) (V e)
    let H := fun p : ℂ × P9Pt => F (p.1,G p)
    (fun e => k5Alpha (H (e,Z e)) (fderiv ℂ (fun y => H (e,y)) (Z e) (V e)))
      =ᶠ[𝓝 0] (fun e => k5Alpha (F (e,Y e)) (fderiv ℂ (fun y => F (e,y)) (Y e) (W e))))

end ProjectiveTwistorEinsteinGerms.Cards
