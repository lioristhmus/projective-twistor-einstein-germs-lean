module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

/-- The same maps into the actual ray atlas which coincide on an open
part of a full source angular chart coincide on that whole chart.
All comparisons are independent of the target chart representatives. -/
def T_4_3_sky_chart_identity : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHoloAtlas 5 U O φ →
    ∀ (f g : ℂ × ℂ → ι × (Fin 5 → ℂ)),
      (∀ x, ∃ j, IsAtlasHolAt O φ f x j) → (∀ x, ∃ j, IsAtlasHolAt O φ g x j) →
      (∃ x, ∀ᶠ y in 𝓝 x, AtlasSame O φ (f y) (g y)) →
      ∀ z, AtlasSame O φ (f z) (g z)

end ProjectiveTwistorEinsteinGerms.Cards
