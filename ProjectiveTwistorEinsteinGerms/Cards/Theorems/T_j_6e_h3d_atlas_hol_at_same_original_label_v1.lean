module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas_germ

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

/-- A holomorphic inverse read into the original atlas can be evaluated at
the already designated label whenever that label contains the same
center. This does not replace the physical inverse or its source label. -/
def T_j_6e_h3d_atlas_hol_at_same_original_label_v1 : Prop :=
  ∀ {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}
    (U : ι → Set (Fin n → ℂ)) (O : ι → ι → Set (Fin n → ℂ))
    (φ : ι → ι → (Fin n → ℂ) → (Fin n → ℂ))
    (f : E → ι × (Fin n → ℂ)) (y : E) (i j : ι),
    IsHoloAtlas n U O φ →
    IsAtlasHolAt O φ f y i →
    AtlasInChart O (f y) j →
    IsAtlasHolAt O φ f y j

end ProjectiveTwistorEinsteinGerms.Cards
end
