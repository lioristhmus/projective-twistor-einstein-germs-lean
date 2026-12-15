module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

/-- Distinct source and target centers remain distinct for all pairs
in an open product neighbourhood in the given charts. -/
def T_4_3_distinct_plaque_centers : Prop :=
  ∀ (ι κ : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (U' : κ → Set (Fin 5 → ℂ))
    (O' : κ → κ → Set (Fin 5 → ℂ)) (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (i j : ι) (k l : κ) (x y : Fin 5 → ℂ) (f h : (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHoloAtlas 5 U O φ → IsHoloAtlas 5 U' O' φ' →
    x ∈ U i → y ∈ U j → f x ∈ U' k → h y ∈ U' l → DifferentiableAt ℂ f x → DifferentiableAt ℂ h y →
    ¬ AtlasSame O φ (i,x) (j,y) → ¬ AtlasSame O' φ' (k,f x) (l,h y) →
    ∀ᶠ u in 𝓝 (x,y), ¬ AtlasSame O φ (i,u.1) (j,u.2) ∧ ¬ AtlasSame O' φ' (k,f u.1) (l,h u.2)

end ProjectiveTwistorEinsteinGerms.Cards
