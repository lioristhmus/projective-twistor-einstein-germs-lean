module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_compact_sky_analytic_inverse_2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_compact_sky_analytic_inverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The card `T_6_3_compact_sky_analytic_inverse_2` has the same statement as the closed card
`T_6_3_compact_sky_analytic_inverse`. -/
theorem S_6_3_compact_sky_analytic_inverse_2_v1
    (h1 : T_6_3_compact_sky_analytic_inverse) :
    T_6_3_compact_sky_analytic_inverse_2 := by
  unfold T_6_3_compact_sky_analytic_inverse_2
  exact h1

end ProjectiveTwistorEinsteinGerms.Cards
