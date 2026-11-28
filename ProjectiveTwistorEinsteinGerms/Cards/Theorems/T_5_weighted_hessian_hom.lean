module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_weighted_cech

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The actual trace-free Hessian takes homogeneous polynomials of degree n+2
to symmetric trace-free tensors with homogeneous coefficients of degree n. -/
def T_5_weighted_hessian_hom : Prop :=
  ∀ n f, f ∈ d5Hom (n+2) → d5Hess0 f ∈ d5SymTF n

end ProjectiveTwistorEinsteinGerms.Cards
