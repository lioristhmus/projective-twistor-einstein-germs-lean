module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_core_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an12_domains_v1

/-!
# Statement card: core construction on `an11Domains` (Section 6.2, block AN49, supplier #1)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1226–1277.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Supplier #1 of `FNCAnalyticSupply`: core Cartan witness and Moser/chart/stored construction
on `an11Domains` with uniform biholomorphic evaluation ball and quantitative nearness bounds. -/
def T_6_2_an49_core_construction_v2 : Prop :=
  AN49CoreConstructionOnM an11Domains

end ProjectiveTwistorEinsteinGerms.Cards
