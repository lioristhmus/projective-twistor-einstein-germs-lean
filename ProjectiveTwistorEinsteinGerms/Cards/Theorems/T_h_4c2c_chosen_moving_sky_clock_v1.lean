module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_moving_sky_clock_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set

/-- Choose one exact finite chart restriction and retain the moving sky,
clock, and filtered module data wherever the same charts cover the sky. -/
def T_h_4c2c_chosen_moving_sky_clock_v1 : Prop :=
  ∀ (Lam : ℂ) (ι : Type) (n : ℕ) (O : IndependentOperatorTuple ι)
    (ref : Fin n → ι) (U : Fin n → Set P9Pt),
    IsIndependentOperatorObjectV2 Lam O → (∀ a, IsOpen (U a)) →
    (∀ a, U a ⊆ O.UY (ref a)) → h4c2c_chartsCoverSky O 0 ref U →
    ∃ R : H4C2cChosenRefinement Lam O ref U, h4ChosenMovingSkyClockV1 R

end ProjectiveTwistorEinsteinGerms.Cards

end
