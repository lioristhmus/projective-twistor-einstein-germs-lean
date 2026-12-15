module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_ray_bundle_map

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Restrict an atlas comparison to open patch domains covering the
marked source set. Use the same representative maps on the two
restricted neighborhoods. Their graph is precisely the original
graph with the source restricted to the patches. -/
def T_4_3_restrict_comparison_to_patches : Prop :=
  ∀ (ι κ A : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (V : ι → Set (Fin 5 → ℂ)) (W : κ → Set (Fin 5 → ℂ))
    (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)) (bk : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ))
    (i : A → ι) (D : A → Set (Fin 5 → ℂ))
    (S : Set (ι × (Fin 5 → ℂ))) (S' : Set (κ × (Fin 5 → ℂ))),
    IsHoloAtlas 5 U O φ → IsHoloAtlas 5 U' O' φ' →
    IsAtlasNbhd U O φ V S → IsAtlasNbhd U' O' φ' W S' →
    IsAtlasMapOn O φ O' φ' V f → IsAtlasMapOn O' φ' O φ W bk →
    (∀ p q, AtlasMapsTo O φ O' φ' V f p q ↔ AtlasMapsTo O' φ' O φ W bk q p) →
    (∀ a, IsOpen (D a)) →
    (∀ p ∈ S, ∃ a, AtlasPatchContains O φ i D a p) →
    (∀ q ∈ S', ∃ p ∈ S, AtlasMapsTo O φ O' φ' V f p q) →
    let V₀ := fun t => {y | y ∈ V t ∧ ∃ a, AtlasPatchContains O φ i D a (t,y)}
    let W₀ := fun t => {y | y ∈ W t ∧ AtlasIn O φ V₀ (bk (t,y))}
    IsAtlasNbhd U O φ V₀ S ∧ IsAtlasNbhd U' O' φ' W₀ S' ∧
    IsAtlasMapOn O φ O' φ' V₀ f ∧ IsAtlasMapOn O' φ' O φ W₀ bk ∧
    (∀ p q, AtlasMapsTo O φ O' φ' V₀ f p q ↔ AtlasMapsTo O' φ' O φ W₀ bk q p) ∧
    ∀ p q, AtlasMapsTo O φ O' φ' V₀ f p q ↔
      AtlasMapsTo O φ O' φ' V f p q ∧ ∃ a, AtlasPatchContains O φ i D a p

end ProjectiveTwistorEinsteinGerms.Cards
