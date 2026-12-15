module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Compatible local expressions in honest target charts glue to one
holomorphic map on the union of their source charts. Its value in
every original target chart is preserved even if the selected chart
index itself jumps. -/
def T_4_3_atlas_sections_glue : Prop :=
  ∀ (ι κ : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (O' : κ → κ → Set (Fin 5 → ℂ)) (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHoloAtlas 5 U O φ → ∀ (_j₀ : κ) (A : ι → Type)
      (D : ∀ i, A i → Set (Fin 5 → ℂ)) (j : ∀ i, A i → κ)
      (h : ∀ i, A i → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
      (∀ i a, IsOpen (D i a) ∧ D i a ⊆ U i ∧ DifferentiableOn ℂ (h i a) (D i a)) →
      (∀ i i' a a' y y', y ∈ D i a → y' ∈ D i' a' → AtlasSame O φ (i,y) (i',y') →
        AtlasSame O' φ' (j i a,h i a y) (j i' a',h i' a' y')) →
      let V := fun i => ⋃ a, D i a
      ∃ f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ),
        (∀ i, IsOpen (V i) ∧ V i ⊆ U i) ∧ IsAtlasMapOn O φ O' φ' V f ∧
        ∀ i a y, y ∈ D i a → AtlasSame O' φ' (f (i,y)) (j i a,h i a y)

end ProjectiveTwistorEinsteinGerms.Cards

