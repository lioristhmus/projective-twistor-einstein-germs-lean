module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The projective contact Kodaira covector on a complete independently supplied sky
determines its point, also across the four affine charts of the two rulings
(manuscript 613–615, 644). -/
def T_4_3_projective_kodaira_injective : Prop :=
  ∀ (ι : Type) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (x : MPt), IsSkyAt O φ α c Q x →
    ∀ a b z a' b' z' j j', AtlasInChart O (Q x a b z) j → AtlasInChart O (Q x a' b' z') j' →
      ∀ μ : ℂ, (∀ v, skyKod φ α Q x v a b z j = μ * skyKod φ α Q x v a' b' z' j') →
        AtlasSame O φ (Q x a b z) (Q x a' b' z')

end ProjectiveTwistorEinsteinGerms.Cards
