module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_cauchy

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Two actual optical solutions with the same coefficient, over one connected
time domain, have the same Wronskian at any two points of that domain. -/
def T_5_3_mixed_wronskian : Prop :=
  ∀ (A : Type) [NormedCommRing A] [NormedAlgebra ℂ A] (D : Set ℂ)
    (κ y dy z dz : ℂ → A), IsOpen D → IsPreconnected D →
    (∀ u ∈ D, HasDerivAt y (dy u) u ∧ HasDerivAt dy (-(κ u * y u)) u) →
    (∀ u ∈ D, HasDerivAt z (dz u) u ∧ HasDerivAt dz (-(κ u * z u)) u) →
    ∀ s ∈ D, ∀ t ∈ D, y s * dz s - z s * dy s = y t * dz t - z t * dy t

end ProjectiveTwistorEinsteinGerms.Cards
