module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_comparison

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- An atlas of compatible local biholomorphisms produces inverse
holomorphic maps on the actual open unions of the patches. The forward
and reverse relations use the full AtlasMapsTo convention for arbitrary
representatives. -/
def T_4_3_atlas_patch_inverse : Prop :=
  ∀ (ι κ A : Type) (_i₀ : ι) (_j₀ : κ)
    (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (i : A → ι) (j : A → κ)
    (D D' : A → Set (Fin 5 → ℂ)) (h k : A → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHoloAtlas 5 U O φ → IsHoloAtlas 5 U' O' φ' →
    (∀ a, IsOpen (D a) ∧ D a ⊆ U (i a) ∧ DifferentiableOn ℂ (h a) (D a) ∧
            IsOpen (D' a) ∧ D' a ⊆ U' (j a) ∧ DifferentiableOn ℂ (k a) (D' a)) →
    (∀ a y, y ∈ D a → h a y ∈ D' a ∧ k a (h a y) = y) →
    (∀ a z, z ∈ D' a → k a z ∈ D a ∧ h a (k a z) = z) →
    (∀ a b x y, x ∈ D a → y ∈ D b →
      (AtlasSame O φ (i a,x) (i b,y) ↔ AtlasSame O' φ' (j a,h a x) (j b,h b y))) →
    let V := fun t => ⋃ a : {a : A // i a = t}, D a.val
    let W := fun t => ⋃ a : {a : A // j a = t}, D' a.val
    ∃ (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)) (g : κ × (Fin 5 → ℂ) → ι × (Fin 5 → ℂ)),
      (∀ t, IsOpen (V t) ∧ V t ⊆ U t) ∧ (∀ t, IsOpen (W t) ∧ W t ⊆ U' t) ∧
      IsAtlasMapOn O φ O' φ' V f ∧ IsAtlasMapOn O' φ' O φ W g ∧
      (∀ a x, x ∈ D a → AtlasSame O' φ' (f (i a,x)) (j a,h a x)) ∧
      (∀ a z, z ∈ D' a → AtlasSame O φ (g (j a,z)) (i a,k a z)) ∧
      ∀ p q, AtlasMapsTo O φ O' φ' V f p q ↔ AtlasMapsTo O' φ' O φ W g q p

end ProjectiveTwistorEinsteinGerms.Cards
