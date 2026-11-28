module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_2_angular_graph_jet
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Filter
open scoped Topology BigOperators

/-- Internal auxiliary card (§5.2). The angular components of the graph determine the vertical change
of coordinates. A lift of the launch direction in the kernel of the
physical sky derivative then kills the entire spatial graph one-jet. -/
def T_5_2_graph_jet_spatial_kernel : Prop :=
  ∀ (f : MPt × K5Dir → ℂ) (X : MPt → MPt) (U : MPt × K5Dir → ℂ × ℂ) (w : MPt × (ℂ × ℂ) → P9Pt) (J : P9Pt → P9Pt) (q : K5Dir) (k : MPt),
    (X 0 = 0) →
    (HasFDerivAt X (ContinuousLinearMap.id ℂ MPt) 0) →
    (DifferentiableAt ℂ U (0,q)) →
    (DifferentiableAt ℂ w (0,U (0,q))) →
    (DifferentiableAt ℂ J (w (0,U (0,q)))) →
    (angularGraphJet f =ᶠ[𝓝 (0,q)] fun p => J (w (X p.1,U p))) →
    (∃ s : ℂ × ℂ, fderiv ℂ w (0,U (0,q)) (k,s) = 0) →
    (DifferentiableAt ℂ (fun x => angularGraphJet f (x,q)) 0 ∧
    fderiv ℂ (fun x => angularGraphJet f (x,q)) 0 k = 0 ∧
    Function.Surjective (fderiv ℂ (fun v => U (0,v)) q))

end ProjectiveTwistorEinsteinGerms.Cards
