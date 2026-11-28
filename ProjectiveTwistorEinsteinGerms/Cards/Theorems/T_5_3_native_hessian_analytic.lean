module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_native_angle_hessian
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

def T_5_3_native_hessian_analytic : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (G : E × K5Dir → ℂ) (p : E × K5Dir),
    (AnalyticAt ℂ G p) →
    ∀ (a b : Fin 2),
    (AnalyticAt ℂ (fun u : E × K5Dir => nativeAngleHessian (fun q => G (u.1,q)) u.2 a b) p)

end ProjectiveTwistorEinsteinGerms.Cards
