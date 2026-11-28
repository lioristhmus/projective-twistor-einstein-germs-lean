module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_chart_defs_v2

/-!
# Statement card: stored supply on `an11Domains` with quantitative nearness (Section 6.2, AN38)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1226–1247, L1249–1277.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Stored supply on `an11Domains` with contact/multiplier components, domain margins, uniform
biholomorphic evaluation ball, and quantitative nearness bounds (block AN38). -/
def T_6_2_an38_stored_supply_v2 : Prop :=
  AN38StoredSupplyOnM an11Domains

end ProjectiveTwistorEinsteinGerms.Cards
