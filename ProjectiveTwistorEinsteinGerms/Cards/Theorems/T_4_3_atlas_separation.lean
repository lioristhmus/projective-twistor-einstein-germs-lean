module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped Topology

/-- Distinct images of two holomorphic germs into a presented atlas stay distinct for
all sufficiently near pairs of inputs. Equality of images is the atlas transition
relation, including when the two germs are represented in different charts. -/
def T_4_3_atlas_separation : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (F : Type) [NormedAddCommGroup F] [NormedSpace ℂ F]
    (ι : Type) (n : ℕ) (U : ι → Set (Fin n → ℂ)) (O : ι → ι → Set (Fin n → ℂ))
    (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ)), IsHoloAtlas n U O φ →
    ∀ (f : E → ι × (Fin n → ℂ)) (g : F → ι × (Fin n → ℂ))
      (x : E) (y : F) (j k : ι), IsAtlasHolAt O φ f x j → IsAtlasHolAt O φ g y k →
      ¬ AtlasSame O φ (f x) (g y) →
      ∀ᶠ w in 𝓝 (x, y), ¬ AtlasSame O φ (f w.1) (g w.2)

end ProjectiveTwistorEinsteinGerms.Cards
