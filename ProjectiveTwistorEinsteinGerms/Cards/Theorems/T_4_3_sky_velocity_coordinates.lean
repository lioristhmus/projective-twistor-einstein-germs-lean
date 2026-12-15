module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- On every one of the four source sky charts, recover both sky
coordinates from the projected line killed by the first-jet evaluation.
The linear map at x is chosen once for that entire chart. -/
def T_4_3_sky_velocity_coordinates : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    IsSkyIncidence U O φ α c Q →
    ∀ᶠ x in nhds (0 : MPt), ∀ a b : Bool, ∃ Φ : MPt →ₗ[ℂ] (Fin 4 → ℂ), Function.Injective Φ ∧
      ∀ (v : MPt) (p : ℂ × ℂ) (j : ι),
        v ≠ 0 → (∀ᶠ z' in nhds p, AtlasInChart O (Q x a b z') j) →
        skyKod φ α Q x v a b p j = 0 →
        (∀ w : ℂ × ℂ, fderiv ℂ (fun z' => skyKod φ α Q x v a b z' j) p w = 0) →
        Φ v 3 ≠ 0 ∧ p.1 = -(Φ v 2) / Φ v 3 ∧ p.2 = -(Φ v 1) / Φ v 3

end ProjectiveTwistorEinsteinGerms.Cards
