module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter
open scoped Topology

/-- Changing the chart in which an atlas-valued map is read (abstract, for any holomorphic atlas
presentation). If `IsHoloAtlas n U O φ`, the map `f` from a normed space into the atlas is
holomorphic at `y` read in the chart `j` (`IsAtlasHolAt`), and `f y` lies in the chart `i`
(`AtlasInChart`), then `f` is holomorphic at `y` read in the chart `i`, and near `y` its
chart-`i` coordinates are the transition `φ j i` of its chart-`j` coordinates. -/
def T_4_2_ray_atlas_chart : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (ι : Type) (n : ℕ)
    (U : ι → Set (Fin n → ℂ)) (O : ι → ι → Set (Fin n → ℂ))
    (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)) (f : E → ι × (Fin n → ℂ)) (y : E) (i j : ι),
    IsHoloAtlas n U O φ → IsAtlasHolAt O φ f y j → AtlasInChart O (f y) i →
      IsAtlasHolAt O φ f y i ∧
      ∀ᶠ y' in 𝓝 y, atlasCoord φ (f y') i = φ j i (atlasCoord φ (f y') j)

end ProjectiveTwistorEinsteinGerms.Cards
