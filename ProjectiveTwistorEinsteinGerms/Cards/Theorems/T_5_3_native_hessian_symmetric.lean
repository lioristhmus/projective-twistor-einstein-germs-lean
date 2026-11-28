module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_native_angle_hessian
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

@[expose] public section
noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology BigOperators

def T_5_3_native_hessian_symmetric : Prop :=
  ∀ (f : K5Dir → ℂ) (q : K5Dir),
    (AnalyticAt ℂ f q) →
    ∀ (a b : Fin 2),
    (nativeAngleHessian f q a b = nativeAngleHessian f q b a)

end ProjectiveTwistorEinsteinGerms.Cards
