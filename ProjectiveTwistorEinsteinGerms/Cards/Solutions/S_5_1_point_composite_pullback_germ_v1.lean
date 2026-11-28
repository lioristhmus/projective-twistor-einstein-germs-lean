module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_point_composite_pullback_germ
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

theorem S_5_1_point_composite_pullback_germ_v1.main (F G : ℂ × P9Pt → P9Pt) (Z V : ℂ → P9Pt)
    (az : AnalyticAt ℂ Z 0) (ag : AnalyticAt ℂ G (0,Z 0))
    (af : AnalyticAt ℂ F (0,G (0,Z 0))) :
    let Y := fun e => G (e,Z e)
    let W := fun e => fderiv ℂ (fun y => G (e,y)) (Z e) (V e)
    let H := fun p : ℂ × P9Pt => F (p.1,G p)
    (fun e => k5Alpha (H (e,Z e)) (fderiv ℂ (fun y => H (e,y)) (Z e) (V e)))
      =ᶠ[𝓝 0] (fun e => k5Alpha (F (e,Y e)) (fderiv ℂ (fun y => F (e,y)) (Y e) (W e))) := by
  intro Y W H
  have atG : AnalyticAt ℂ (fun e : ℂ => (e,Z e)) 0 := analyticAt_id.prod az
  have yA : AnalyticAt ℂ Y 0 := by
    change AnalyticAt ℂ (G ∘ fun e => (e,Z e)) 0
    exact ag.comp (f := fun e => (e,Z e)) atG
  have atF : AnalyticAt ℂ (fun e : ℂ => (e,Y e)) 0 := analyticAt_id.prod yA
  filter_upwards [atG.continuousAt.tendsto.eventually ag.eventually_analyticAt,
    atF.continuousAt.tendsto.eventually af.eventually_analyticAt] with e hg hf
  have gRow : DifferentiableAt ℂ (fun y => G (e,y)) (Z e) :=
    (hg.comp (f := fun y : P9Pt => (e,y)) (analyticAt_const.prod analyticAt_id)).differentiableAt
  have fRow : DifferentiableAt ℂ (fun y => F (e,y)) (Y e) :=
    (hf.comp (f := fun y : P9Pt => (e,y)) (analyticAt_const.prod analyticAt_id)).differentiableAt
  apply congrArg (k5Alpha (H (e,Z e)))
  exact congrArg (fun D : P9Pt →L[ℂ] P9Pt => D (V e))
    (fRow.hasFDerivAt.comp (Z e) gRow.hasFDerivAt).fderiv

theorem S_5_1_point_composite_pullback_germ_v1 : T_5_1_point_composite_pullback_germ :=
  @S_5_1_point_composite_pullback_germ_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
