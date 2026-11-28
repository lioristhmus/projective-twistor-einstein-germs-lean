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

def T_5_3_native_hessian_congr : Prop :=
  ∀ {F G : K5Dir → ℂ} {q : K5Dir},
    (F =ᶠ[𝓝 q] G) →
    ∀ (a b : Fin 2),
    (nativeAngleHessian F q a b = nativeAngleHessian G q a b)

end ProjectiveTwistorEinsteinGerms.Cards
