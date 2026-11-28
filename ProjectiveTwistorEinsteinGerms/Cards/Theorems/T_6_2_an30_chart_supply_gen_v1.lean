module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_gen_defs_v1

/-!
# Statement Card: Generalized-Radius Chart-Side Supply (Track 6.2-U)

Generalized-radius (`1 < Tm < Tb < Tin`) counterpart of `T_6_2_an30_chart_supply_v2`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 Proposition 6.2 (L1240–1268).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Chart-side supply with domain margins and uniform biholomorphic evaluation ball at arbitrary
radii `1 < Tm < Tb < Tin`. -/
def T_6_2_an30_chart_supply_gen_v1 : Prop :=
  ∀ (Tm Tb Tin : ℝ), AN30ChartSupplyGen Tm Tb Tin

end ProjectiveTwistorEinsteinGerms.Cards

end
