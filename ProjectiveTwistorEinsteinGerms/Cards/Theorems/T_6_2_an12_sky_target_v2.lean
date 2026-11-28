module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_chart_defs_v2

/-!
# Statement card: physical sky branches lie in inverse Moser targets (Section 6.2, AN12)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1240, L1242.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Sky targets property: physical sky branch hits at normalized labels lie in the inverse Moser
targets on a product neighborhood of the compact parameter set and the mark. -/
def T_6_2_an12_sky_target_v2 : Prop :=
  AN12SkyTargetProp

end ProjectiveTwistorEinsteinGerms.Cards
