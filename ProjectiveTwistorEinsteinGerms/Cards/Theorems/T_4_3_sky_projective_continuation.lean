module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_comparison

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent Filter
open scoped Topology

/-- For one fixed base point, continue the agreement of the same
contact comparison and the metric projective identification from an
open angular set to the two complete skies. -/
def T_4_3_sky_projective_continuation : Prop :=
  ∀ (ι κ : Type) (U V : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (U' : κ → Set (Fin 5 → ℂ)) (O' : κ → κ → Set (Fin 5 → ℂ))
    (φ' : κ → κ → (Fin 5 → ℂ) → (Fin 5 → ℂ)),
    IsHoloAtlas 5 U O φ → IsHoloAtlas 5 U' O' φ' →
    (∀ i, IsOpen (V i)) →
    ∀ (f : ι × (Fin 5 → ℂ) → κ × (Fin 5 → ℂ)), IsAtlasMapOn O φ O' φ' V f →
    ∀ (Q : Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
      (Q' : Bool → Bool → ℂ × ℂ → κ × (Fin 5 → ℂ)),
      IsSkyChartCompatible O φ Q → IsSkyChartCompatible O' φ' Q' →
      (∀ a b z, ∃ i, IsAtlasHolAt O φ (Q a b) z i) →
      (∀ a b z, ∃ i, IsAtlasHolAt O' φ' (Q' a b) z i) →
      (∀ a b z, AtlasIn O φ V (Q a b z)) →
      ∀ B : MPt ≃ₗ[ℂ] MPt,
        let R := fun (s : Bool × Bool) (z : ℂ × ℂ) (d : Bool × Bool) (w : ℂ × ℂ) =>
          ∃ t : ℂ, t ≠ 0 ∧ B (nullDir s z) = t • nullDir d w
        (∀ s z, ∃ d w, R s z d w) →
        (∃ (s : Bool × Bool) (z₀ : ℂ × ℂ), ∀ᶠ z in 𝓝 z₀,
          ∃ (d : Bool × Bool) (w : ℂ × ℂ), R s z d w ∧
            AtlasMapsTo O φ O' φ' V f (Q s.1 s.2 z) (Q' d.1 d.2 w)) →
        ∀ s z d w, R s z d w →
          AtlasMapsTo O φ O' φ' V f (Q s.1 s.2 z) (Q' d.1 d.2 w)

end ProjectiveTwistorEinsteinGerms.Cards
