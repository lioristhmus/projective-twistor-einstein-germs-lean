module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_contact_atlas
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

/-- On the contact planes the Levi form transforms with the contact line. -/
def T_4_2_contact_levi_transition : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) O φ α c,
    IsHoloAtlas 5 U O φ → IsHoloContact U O φ α c →
    ∀ i j p, p ∈ O i j → ∀ u v, α i p u = 0 → α i p v = 0 →
      formDeriv (α j) (φ i j p) (fderiv ℂ (φ i j) p u) (fderiv ℂ (φ i j) p v) =
        c i j p * formDeriv (α i) p u v
end ProjectiveTwistorEinsteinGerms.Cards
