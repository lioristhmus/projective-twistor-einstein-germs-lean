module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Topology

/-- Differentiating the solder vector of a curve with varying velocity adds the solder of its ordinary acceleration to the base derivative with its velocity frozen. -/
def T_4_3_curve_solder_derivative : Prop :=
  ∀ (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ξ : MPt → Fin 6 → ℂ)
    (γ V : ℂ → MPt) (d : MPt) (s : ℂ),
    HasDerivAt γ (V s) s → HasDerivAt V d s →
    (∀ u, DifferentiableAt ℂ (fun x => rayTheta A ξ x u) (γ s)) →
    HasDerivAt (fun r => rayTheta A ξ (γ r) (V r))
      (fderiv ℂ (fun x => rayTheta A ξ x (V s)) (γ s) (V s) + rayTheta A ξ (γ s) d) s

end ProjectiveTwistorEinsteinGerms.Cards
