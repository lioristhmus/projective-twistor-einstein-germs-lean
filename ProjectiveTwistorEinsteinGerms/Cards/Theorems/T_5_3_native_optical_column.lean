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

/-- The tangent column of the actual Legendrian jet in the fixed Darboux
frame is the corresponding row of the scalar generating function's Hessian. -/
def T_5_3_native_optical_column : Prop :=
  ∀ (f : K5Dir → ℂ) (q : K5Dir) (z : P9Pt),
    (AnalyticAt ℂ f q) →
    (k5Jet1 f q = z) →
    ∀ (a : Fin 2),
    (fderiv ℂ (k5Jet1 f) q (Pi.single a 1) = nativeOpticalE z a +
    ∑ b : Fin 2, nativeAngleHessian f q a b • nativeOpticalF z b)

end ProjectiveTwistorEinsteinGerms.Cards
