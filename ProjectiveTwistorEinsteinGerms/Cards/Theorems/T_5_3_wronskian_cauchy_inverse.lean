module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_3_optical_potential

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The three normalized Wronskians invert the map from four scalar
Cauchy data to the observed position and velocity, at arbitrary time. -/
def T_5_3_wronskian_cauchy_inverse : Prop :=
  ∀ Y V Z W : Matrix (Fin 2) (Fin 2) ℂ,
    Y.transpose*W - V.transpose*Z = 1 → Y.transpose*V = V.transpose*Y →
    Z.transpose*W = W.transpose*Z → ∀ j p a b : Fin 2 → ℂ,
    Y.transpose.mulVec p - V.transpose.mulVec j = b →
    Z.transpose.mulVec p - W.transpose.mulVec j = -a →
    j = Y.mulVec a + Z.mulVec b ∧ p = V.mulVec a + W.mulVec b

end ProjectiveTwistorEinsteinGerms.Cards
