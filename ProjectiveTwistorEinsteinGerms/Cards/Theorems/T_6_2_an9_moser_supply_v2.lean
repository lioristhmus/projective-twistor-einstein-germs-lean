module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_original_family_defs_v2

/-!
# Statement card: real-time Moser flow supply for original physical families (Section 6.2, AN9)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 L1240–1247, L1252–1260.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Real-time Moser flow supply for original physical families with `Tb = 2`, `Tin = 3`. -/
def T_6_2_an9_moser_supply_v2 : Prop :=
  AN9MoserSupply 2 3

end ProjectiveTwistorEinsteinGerms.Cards
