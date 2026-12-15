module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_1_contact_lifts

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Locality of the contact bracket and of `T ∂_s`: on an open set `U`, functions that agree
on `U` have the same bracket and the same obstruction on `U`. -/
def T_9_1_bracket_local : Prop :=
  ∀ (U : Set P9Pt) (h h' k k' : P9Pt → ℂ), IsOpen U → Set.EqOn h h' U → Set.EqOn k k' U →
    Set.EqOn (p9Bracket h k) (p9Bracket h' k') U ∧
      Set.EqOn (p9Obstruction h) (p9Obstruction h') U

end ProjectiveTwistorEinsteinGerms.Cards
