module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_gen_defs_v1

/-!
# Statement Card: Universal-Witness, Arbitrary-Radius Core Construction (Track 6.2-U)

Universal-witness (`∀ W, IsProp61AnalyticWitness P a Tb Tin W`), arbitrary-radius
(`1 < Tc < Tb < Tin`) counterpart of `T_6_2_an49_core_construction_v2`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 Proposition 6.2 (L1226–1276).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Universal-witness, arbitrary-radius core construction on `an11Domains`. -/
def T_6_2_an49_core_construction_gen_v1 : Prop :=
  AN49CoreConstructionGen an11Domains

end ProjectiveTwistorEinsteinGerms.Cards

end
