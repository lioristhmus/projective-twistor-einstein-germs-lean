module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_cech

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent

/-- The untwisted polynomial D² has symbol Hess₀ on the actual null quadric;
the contraction of the trace term vanishes identically. -/
def T_5_weighted_hessian_eval : Prop :=
  ∀ (u v : Fin 2 → ℂ) (f : D5Poly),
    let k : Index → ℂ := fun i => u i.1 * v i.2
    wRayD k (wRayD k f) = wTensorValue (d5Hess0 f) k

end ProjectiveTwistorEinsteinGerms.Cards
