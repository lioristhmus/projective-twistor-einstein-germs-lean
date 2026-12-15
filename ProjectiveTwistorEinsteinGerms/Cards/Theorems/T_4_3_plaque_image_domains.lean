module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

/-- When the forward patch is trimmed to a smaller open set, its
actual image is an open domain of the same inverse map. -/
def T_4_3_plaque_image_domains : Prop :=
  ∀ (D : Set (Fin 5 → ℂ)) (f k : (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsOpen D → (∀ x ∈ D, k (f x) = x ∧ DifferentiableAt ℂ k (f x) ∧
      ∀ᶠ z in 𝓝 (f x), f (k z) = z) →
    IsOpen (f '' D) ∧ DifferentiableOn ℂ k (f '' D) ∧
      ∀ z ∈ f '' D, k z ∈ D ∧ f (k z) = z

end ProjectiveTwistorEinsteinGerms.Cards
