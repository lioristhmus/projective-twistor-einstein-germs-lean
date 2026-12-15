module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_3_origin_algebra_v4

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1


@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Finite restriction for a single central module on the derived supports. -/
def T_h_3_origin_chart_restriction_v4 : Prop :=
  ∀ (Lam : ℂ) (ι : Type) (n : ℕ) (O : IndependentOperatorTuple ι)
    (ref : Fin n → ι) (U : Fin n → Set P9Pt),
    H3OriginAlgebraV4 Lam O → (∀ a, IsOpen (U a)) →
    (∀ a, U a ⊆ O.UY (ref a)) → h4c2c_chartsCoverSky O 0 ref U →
    Nonempty (H3OriginRefinementV4 Lam O ref U)

end ProjectiveTwistorEinsteinGerms.Cards

end
