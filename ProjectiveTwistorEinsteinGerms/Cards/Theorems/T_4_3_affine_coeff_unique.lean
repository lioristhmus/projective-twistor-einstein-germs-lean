module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_data

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Uniqueness of the section `X` (manuscript 611, R6: the affine torsor on a sky has
translation `𝒪(-1,-1)` and `H⁰(𝒪(-1,-1)) = 0`): for ray data, for `x` near the mark, if `E` is
a frame of `𝒱` along the sky `Q_x` (six untwisted sky sections, independent at every point)
and the constant coefficient vectors `ζ`, `ζ'` both give sections `Σ ζ_k E_k`,
`Σ ζ'_k E_k` lying in the affine line subbundle `{Y + t T}` at every point of `Q_x` (in every
chart containing it), then `ζ = ζ'`. -/
def T_4_3_affine_coeff_unique : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (H : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ) (I Y T : ι → (Fin 5 → ℂ) → (Fin 6 → ℂ)),
    IsRayData Λ U O φ α c Q G H I Y T →
    ∀ᶠ x in nhds (0 : MPt), ∀ E : Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ),
      (∀ k, IsSkyVecSection O φ G (Q x) 0 0 (E k)) →
      (∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O (Q x a b z) i →
        LinearIndependent ℂ (fun k => E k a b z i)) →
      ∀ ζ ζ' : Fin 6 → ℂ,
      (∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O (Q x a b z) i → ∃ t : ℂ,
        ∑ k, ζ k • E k a b z i =
          Y i (atlasCoord φ (Q x a b z) i) + t • T i (atlasCoord φ (Q x a b z) i)) →
      (∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O (Q x a b z) i → ∃ t : ℂ,
        ∑ k, ζ' k • E k a b z i =
          Y i (atlasCoord φ (Q x a b z) i) + t • T i (atlasCoord φ (Q x a b z) i)) →
      ζ = ζ'

end ProjectiveTwistorEinsteinGerms.Cards
