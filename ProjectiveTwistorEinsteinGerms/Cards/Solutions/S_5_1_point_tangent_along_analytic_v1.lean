module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_1_point_tangent_along_analytic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

theorem S_5_1_point_tangent_along_analytic_v1.main (F : ℂ × P9Pt → P9Pt) (Z V : ℂ → P9Pt)
    (az : AnalyticAt ℂ Z 0) (av : AnalyticAt ℂ V 0) (aF : AnalyticAt ℂ F (0,Z 0)) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => fderiv ℂ (fun y => F (p.1,y)) (Z p.2) (V p.2)) (0,0) := by
  let s := fun p : ℂ × ℂ => (p.1,Z p.2)
  have aS : AnalyticAt ℂ s (0,0) :=
    analyticAt_fst.prod (az.comp (f := fun p : ℂ × ℂ => p.2) (x := ((0,0) : ℂ × ℂ)) analyticAt_snd)
  have aV : AnalyticAt ℂ (fun p : ℂ × ℂ => ((0:ℂ),V p.2)) (0,0) :=
    analyticAt_const.prod (av.comp (f := fun p : ℂ × ℂ => p.2) (x := ((0,0) : ℂ × ℂ)) analyticAt_snd)
  have full := ((ContinuousLinearMap.id ℂ ((ℂ × P9Pt) →L[ℂ] P9Pt)).analyticAt_bilinear _).comp
    ((aF.fderiv.comp (f := s) aS).prod aV)
  apply full.congr
  filter_upwards [aS.continuousAt.tendsto.eventually aF.eventually_analyticAt] with p hp
  have pair := (hasFDerivAt_const (𝕜 := ℂ) p.1 (Z p.2)).prodMk
    (hasFDerivAt_id (𝕜 := ℂ) (Z p.2))
  exact (congrArg (fun L : P9Pt →L[ℂ] P9Pt => L (V p.2))
    (hp.differentiableAt.hasFDerivAt.comp (Z p.2) pair).fderiv).symm

theorem S_5_1_point_tangent_along_analytic_v1 : T_5_1_point_tangent_along_analytic :=
  @S_5_1_point_tangent_along_analytic_v1.main

end ProjectiveTwistorEinsteinGerms.Cards
