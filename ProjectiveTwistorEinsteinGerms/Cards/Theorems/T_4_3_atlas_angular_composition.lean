module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_comparison

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

/-- Holomorphy of the angular maps in an actual atlas is invariant
under changing their representatives and under composition with
the specified neighbourhood comparison. -/
def T_4_3_atlas_angular_composition : Prop :=
  (∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)), IsHoloAtlas 5 U O φ →
    ∀ (q s : ℂ × ℂ → ι × (Fin 5 → ℂ)) (z : ℂ × ℂ) (j : ι),
      IsAtlasHolAt O φ q z j → (∀ᶠ w in 𝓝 z, AtlasSame O φ (s w) (q w)) →
      IsAtlasHolAt O φ s z j) ∧
  ∀ (ι κ : Type) (U V : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHoloAtlas 5 U O φ → IsHoloAtlas 5 U' O' φ' →
    (∀ i, IsOpen (V i)) →
    ∀ (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)), IsAtlasMapOn O φ O' φ' V f →
      ∀ (q : ℂ × ℂ → ι × (Fin 5 → ℂ)) (s : ℂ × ℂ → κ × (Fin 5 → ℂ)) (z : ℂ × ℂ),
        (∃ j, IsAtlasHolAt O φ q z j) →
        (∀ᶠ w in 𝓝 z, AtlasMapsTo O φ O' φ' V f (q w) (s w)) →
        ∃ k, IsAtlasHolAt O' φ' s z k

end ProjectiveTwistorEinsteinGerms.Cards
