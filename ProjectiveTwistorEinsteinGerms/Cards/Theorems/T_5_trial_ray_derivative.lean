module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_trial_ray_jet

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent MvPolynomial

/-- The polynomial ray derivation in the Čech resolution is the actual complex
time derivative at every point of a flat affine null ray (also true for general k). -/
def T_5_trial_ray_derivative : Prop :=
  ∀ (p : D5Poly) (k x : Index → ℂ) (u : ℂ),
    HasDerivAt (fun t => eval (wHitPoint x k t) p) (eval (wHitPoint x k u) (wRayD k p)) u

end ProjectiveTwistorEinsteinGerms.Cards
