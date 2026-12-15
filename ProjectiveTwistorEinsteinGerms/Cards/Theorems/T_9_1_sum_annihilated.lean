module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Every sum of a positive and a negative lift on an open set `U` satisfies
`T ∂_s h = 0` on `U`, where `T = ∂_b − r ∂_a` (proof of Proposition 9.1, 1727–1730). -/
def T_9_1_sum_annihilated : Prop :=
  ∀ (U : Set P9Pt), IsOpen U → ∀ h ∈ p9LiftSum U, ∀ x ∈ U, p9Obstruction h x = 0

end ProjectiveTwistorEinsteinGerms.Cards
