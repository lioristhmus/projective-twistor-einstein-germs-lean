module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent
open scoped BigOperators

/-- Completeness of one independently supplied sky produces a single
linear frame for all four product charts. In this frame its actual
contact Kodaira covectors are the standard Segre evaluation covectors
times the same nowhere vanishing twisted section. -/
def T_4_3_sky_segre_frame : Prop :=
  ∀ (ι : Type) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (x : MPt), IsSkyAt O φ α c Q x →
    ∃ (L : MPt ≃ₗ[ℂ] MPt) (s : Bool → Bool → ℂ × ℂ → ι → ℂ),
      IsSkyLineSection O φ c (Q x) (-1) (-1) s ∧ SkyNowhereZero O (Q x) s ∧
        ∀ u a b z j, AtlasInChart O (Q x a b z) j →
          skyKod φ α Q x (L u) a b z j = s a b z j * ∑ p, nullDir (a,b) z p * u p

end ProjectiveTwistorEinsteinGerms.Cards
