module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1


@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Exact finite restriction to specified open chart sets retains the
independent operator object, order-zero law, two base-identity affine
comparisons and transport on each further covered moving sky. -/
def T_h_4c2c_chosen_chart_restriction_v1 : Prop :=
  ∀ (Lam : ℂ) (ι : Type) (n : ℕ) (O : IndependentOperatorTuple ι)
    (ref : Fin n → ι) (U : Fin n → Set P9Pt),
    IsIndependentOperatorObjectV2 Lam O → (∀ a, IsOpen (U a)) →
    (∀ a, U a ⊆ O.UY (ref a)) → h4c2c_chartsCoverSky O 0 ref U →
    Nonempty (H4C2cChosenRefinement Lam O ref U)

end ProjectiveTwistorEinsteinGerms.Cards

end
