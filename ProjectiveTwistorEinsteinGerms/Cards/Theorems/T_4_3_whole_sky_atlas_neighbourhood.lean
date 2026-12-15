module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

/-- The same given open atlas region that contains the whole central sky
contains every actual sky over one common base neighbourhood, including
all representatives at the poles in the two factors. -/
def T_4_3_whole_sky_atlas_neighbourhood : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (V : ι → Set (Fin 5 → ℂ)),
    IsSkyIncidence U O φ α c Q →
    IsAtlasNbhd U O φ V {p | ∃ a b z, p = Q 0 a b z} →
    ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b z, AtlasIn O φ V (Q x a b z)

end ProjectiveTwistorEinsteinGerms.Cards
