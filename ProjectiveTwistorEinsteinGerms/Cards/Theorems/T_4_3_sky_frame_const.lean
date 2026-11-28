module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_holo_sky_sections

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Two frames of a bundle along a sky differ by a constant matrix (`H⁰(ℙ¹ × ℙ¹, 𝒪) = ℂ`,
manuscript 609–611): let `σ` be a well-defined map of `ℙ¹ × ℙ¹` into a 5-dimensional
holomorphic atlas such that every point has a chart containing the images of a whole
neighborhood. If `E` and `E'` are families of six untwisted sections of the rank-6 bundle `G`
along `σ`, with `E` independent at every point (in every chart containing it), then there is a
constant matrix `M` with `E'_k = Σ_l M_{lk} E_l` at every point in every chart containing it. -/
def T_4_3_sky_frame_const : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (G : ι → ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ)
    (σ : Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ))
    (E E' : Fin 6 → Bool → Bool → ℂ × ℂ → ι → (Fin 6 → ℂ)),
    IsHoloAtlas 5 U O φ → IsSkyChartCompatible O φ σ →
    (∀ (a b : Bool) (z : ℂ × ℂ), ∃ j : ι, ∀ᶠ z' in nhds z, AtlasInChart O (σ a b z') j) →
    (∀ k, IsSkyVecSection O φ G σ 0 0 (E k)) → (∀ k, IsSkyVecSection O φ G σ 0 0 (E' k)) →
    (∀ (a b : Bool) (z : ℂ × ℂ) (i : ι), AtlasInChart O (σ a b z) i →
      LinearIndependent ℂ (fun k => E k a b z i)) →
    ∃ M : Matrix (Fin 6) (Fin 6) ℂ, ∀ (a b : Bool) (z : ℂ × ℂ) (i : ι),
      AtlasInChart O (σ a b z) i → ∀ k, E' k a b z i = ∑ l, M l k • E l a b z i

end ProjectiveTwistorEinsteinGerms.Cards
