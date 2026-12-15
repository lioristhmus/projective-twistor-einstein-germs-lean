module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_d_7_raw_central_density
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_normal_on
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_open_space

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_tangent_fields_on

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards


open Filter Topology

/-- At the original marked member of a moving quadric, Kodaira
injectivity suffices for full incidence rank. No persistence of the
Legendrian condition away from the original member is assumed. -/
def T_h_3_raw_joint_submersion_v4 : Prop :=
  ∀ (ι : Type) (s : RawCentralContactSeed ι)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    Q 0 = s.sky →
    (∃ W ∈ 𝓝 (0 : MPt), ∀ a b, IsAtlasHolOn s.O s.phi (W ×ˢ Set.univ)
      (fun y : MPt × (ℂ × ℂ) => Q y.1 a b y.2)) →
    (∀ᶠ x in 𝓝 (0 : MPt), IsSkyChartCompatible s.O s.phi (Q x)) →
    (∀ v : MPt, (∀ a b z i, AtlasInChart s.O (s.sky a b z) i →
      skyKod s.phi s.alpha Q 0 v a b z i = 0) → v = 0) →
    ∀ a b z i, AtlasInChart s.O (s.sky a b z) i →
      Function.Surjective (fderiv ℂ
        (fun y : MPt × (ℂ × ℂ) => atlasCoord s.phi (Q y.1 a b y.2) i) (0,z))

end ProjectiveTwistorEinsteinGerms.Cards
end
