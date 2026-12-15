module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

/-- At equivalent centers a forward overlap identity between two maps
to honest target charts and the second local inverse imply the reverse
overlap identity for every nearby pair of source representatives. -/
def T_4_3_plaque_inverse_overlap : Prop :=
  ∀ (ι κ : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (i j : ι) (k l : κ)
    (x₀ z₀ : Fin 5 → ℂ) (f h bk : (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHoloAtlas 5 U O φ → AtlasSame O φ (i,x₀) (j,z₀) →
    (∀ᶠ u in 𝓝 (x₀,z₀), AtlasSame O φ (i,u.1) (j,u.2) →
      AtlasSame O' φ' (k,f u.1) (l,h u.2)) →
    (∀ᶠ z in 𝓝 z₀, bk (h z) = z) →
    ∀ᶠ u in 𝓝 (x₀,z₀), AtlasSame O' φ' (k,f u.1) (l,h u.2) →
      AtlasSame O φ (i,u.1) (j,u.2)

end ProjectiveTwistorEinsteinGerms.Cards
