module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Transfer completeness of all sky sections, even if the new atlas
only retains a proper open subcover of each original quadric. -/
def T_h_1_native_sky_incidence_from_local_agreement_v1 : Prop :=
  ∀ {ι : Type} (C : CalibratedAffineTuple ι)
    (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    IsSkyIncidence C.U C.O C.phi C.alpha C.c C.Q →
    IsHoloAtlas 5 U O C.phi → IsHoloContact U O C.phi C.alpha C.c →
    (∃ W ∈ 𝓝 (0 : MPt), ∀ a b, IsAtlasHolOn O C.phi (W ×ˢ univ)
      (fun y : MPt × (ℂ × ℂ) => Q y.1 a b y.2)) →
    (∀ᶠ x in 𝓝 (0 : MPt), IsSkyChartCompatible O C.phi (Q x) ∧
      (∀ b d z i, AtlasInChart O (Q x b d z) i →
        AtlasInChart C.O (C.Q x b d z) i ∧
        atlasCoord C.phi (Q x b d z) i = atlasCoord C.phi (C.Q x b d z) i)) →
    IsSkyIncidence U O C.phi C.alpha C.c Q

end ProjectiveTwistorEinsteinGerms.Cards
end
