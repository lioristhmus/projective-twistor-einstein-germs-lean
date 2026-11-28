module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_an49_gen_defs_v1

/-!
# Statement Card: Generalized-Radius Stored Supply on `an11Domains` (Track 6.2-U)

Generalized-radius (`1 < Tc < Tm < Tb < Tin`) counterpart of `T_6_2_an38_stored_supply_v2`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 Proposition 6.2 (L1226–1276).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Stored supply on `an11Domains` at arbitrary amplitude radii `1 < Tc < Tm < Tb < Tin`. -/
def T_6_2_an38_stored_supply_gen_v1 : Prop :=
  ∀ (Tc Tm Tb Tin : ℝ), AN38StoredSupplyGen Tc Tm Tb Tin an11Domains

end ProjectiveTwistorEinsteinGerms.Cards

end
