module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_contact_atlas
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The contact multiplier of a comparison on genuine atlas charts
is a unique nowhere zero holomorphic function on every whole open
source-target overlap. The chart indices of chosen representatives
may vary across the overlap. -/
def T_4_3_ray_contact_scalars : Prop :=
  ∀ (ι κ : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α' : κ → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c' : κ → κ → (Fin 5 → ℂ) → ℂ) (V : ι → Set (Fin 5 → ℂ))
    (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)),
    IsHoloAtlas 5 U O φ → IsHoloContact U O φ α c → IsHoloAtlas 5 U' O' φ' → IsHoloContact U' O' φ' α' c' →
    (∀ i, IsOpen (V i) ∧ V i ⊆ U i) → IsAtlasMapOn O φ O' φ' V f →
    (∀ i y j, y ∈ V i → AtlasInChart O' (f (i,y)) j → ∃ t : ℂ, t ≠ 0 ∧ ∀ v,
      α' j (atlasCoord φ' (f (i,y)) j) (fderiv ℂ (fun w => atlasCoord φ' (f (i,w)) j) y v) = t * α i y v) →
    ∀ i j, let D := {y | y ∈ V i ∧ AtlasInChart O' (f (i,y)) j}
      let h := fun y => atlasCoord φ' (f (i,y)) j
      IsOpen D ∧ ∃ m : (Fin 5 → ℂ) → ℂ, DifferentiableOn ℂ m D ∧
        (∀ x ∈ D, m x ≠ 0 ∧ ∀ v, α' j (h x) (fderiv ℂ h x v) = m x * α i x v) ∧
        ∀ m' : (Fin 5 → ℂ) → ℂ,
          (∀ x ∈ D, ∀ v, α' j (h x) (fderiv ℂ h x v) = m' x * α i x v) → Set.EqOn m' m D

end ProjectiveTwistorEinsteinGerms.Cards
