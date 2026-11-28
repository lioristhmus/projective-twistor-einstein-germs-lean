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

def T_5_3_native_hessian_joint_partial : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (G : E × K5Dir → ℂ) (p : E × K5Dir),
    (AnalyticAt ℂ G p) →
    ∀ (a b : Fin 2),
    (nativeAngleHessian (fun q => G (p.1,q)) p.2 a b =
    fderiv ℂ (fun u => fderiv ℂ G u (jointAngleVector b)) p (jointAngleVector a))

end ProjectiveTwistorEinsteinGerms.Cards
