module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an_original_family_defs_v2

/-!
# Statement card: original Cartan physical family for `Tb = 2`, `Tin = 3` (Section 6.2, block AN9)

Manuscript: `source/paper-v1.0/manuscript.md`, §6.1–§6.2 Proposition 6.2 (L1226–1277).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Existence of an original Cartan physical family with `Tb = 2` and `Tin = 3`. -/
def T_6_2_an9_original_family_v2 : Prop :=
  ∃ Wfn : ConstructedPhysicalFamily, IsOriginalPhysicalFamily Wfn 2 3

end ProjectiveTwistorEinsteinGerms.Cards
