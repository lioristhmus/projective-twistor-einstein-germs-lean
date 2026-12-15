module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_contact_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

/-- Contact preservation established in one geometric target hit chart
holds in every chart containing the image of the same ray. -/
def T_4_3_contact_change_target_chart : Prop :=
  ∀ (κ : Type) (U : κ → Set (Fin 5 → ℂ)) (O : κ → κ → Set (Fin 5 → ℂ))
    (φ : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (c : κ → κ → (Fin 5 → ℂ) → ℂ),
    IsHoloAtlas 5 U O φ → IsHoloContact U O φ α c →
    ∀ (f : (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)) (h : (Fin 5 → ℂ) → (Fin 5 → ℂ))
      (y : Fin 5 → ℂ) (j : κ) (A : (Fin 5 → ℂ) →L[ℂ] ℂ) (μ : ℂ),
      DifferentiableAt ℂ h y → (∀ᶠ u in 𝓝 y, AtlasSame O φ (f u) (j,h u)) → μ ≠ 0 →
      (∀ v, α j (h y) (fderiv ℂ h y v) = μ * A v) →
      ∀ k, AtlasInChart O (f y) k → IsAtlasHolAt O φ f y k ∧
        c j k (h y) * μ ≠ 0 ∧ ∀ v, α k (atlasCoord φ (f y) k)
          (fderiv ℂ (fun u => atlasCoord φ (f u) k) y v) = (c j k (h y) * μ) * A v

end ProjectiveTwistorEinsteinGerms.Cards

