module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_atlas
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Topology

/-- Identity and composition of ambient tangent transports on the open
domains of the atlas itself. The middle derivative is evaluated at the
image in the middle chart; these equalities apply to every vector lift. -/
def T_4_2_actual_atlas_derivative_cocycle : Prop :=
  ∀ {ι : Type} (U : ι → Set (Fin 5 → ℂ)) O φ, IsHoloAtlas 5 U O φ →
    (∀ i p, p ∈ U i → ∀ v, fderiv ℂ (φ i i) p v = v) ∧
    ∀ i j k p, p ∈ O i j → φ i j p ∈ O j k → ∀ v,
      fderiv ℂ (φ i k) p v = fderiv ℂ (φ j k) (φ i j p) (fderiv ℂ (φ i j) p v)
end ProjectiveTwistorEinsteinGerms.Cards
