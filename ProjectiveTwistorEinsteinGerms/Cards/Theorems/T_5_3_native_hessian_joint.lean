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

/-- Restrict the second derivative of the actual scalar graph to the two
angular coordinate vectors. The other coordinates remain fixed. -/
def T_5_3_native_hessian_joint : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (G : E × K5Dir → ℂ) (p : E × K5Dir),
    (AnalyticAt ℂ G p) →
    ∀ (a b : Fin 2),
    (nativeAngleHessian (fun q => G (p.1,q)) p.2 a b =
    iteratedFDeriv ℂ 2 G p ![jointAngleVector a,jointAngleVector b])

end ProjectiveTwistorEinsteinGerms.Cards
