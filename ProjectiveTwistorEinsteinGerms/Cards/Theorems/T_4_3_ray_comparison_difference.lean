module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_tuple

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Over an open part of the original source atlas where two comparisons have the same
point image, their quotient is a holomorphic bundle endomorphism over the identity.
The quotient respects transitions and preserves the actual selected section and the
affine lines. Its equation holds through any representatives of each comparison
and in every chart containing their common target point (manuscript 644). -/
def T_4_3_ray_comparison_difference : Prop :=
  ∀ (Λ : ℂ) (ι κ : Type) (S : RayTuple ι) (S' : RayTuple κ) (h₁ h₂ : RayHom ι κ),
    IsRayObjectT Λ S → IsRayObjectT Λ S' →
    IsRayComparisonT S S' h₁ → IsRayComparisonT S S' h₂ →
    match S, S', h₁, h₂ with
    | (U,O,φ,_,_,_,G,_,I,Y,T), (_,O',φ',_,_,_,_,_,_,_,_),
      (_,V₁,_,f₁,_,B₁), (_,V₂,_,f₂,_,B₂) =>
      ∀ (W : ι → Set (Fin 5 → ℂ)), (∀ i, IsOpen (W i) ∧ W i ⊆ U i) →
        (∀ p : ι × (Fin 5 → ℂ), p.2 ∈ W p.1 →
          ∃ p₁ p₂, AtlasSame O φ p p₁ ∧ p₁.2 ∈ V₁ p₁.1 ∧
            AtlasSame O φ p p₂ ∧ p₂.2 ∈ V₂ p₂.1 ∧ AtlasSame O' φ' (f₁ p₁) (f₂ p₂)) →
        ∃ K : ι → (Fin 5 → ℂ) → Matrix (Fin 6) (Fin 6) ℂ,
          (∀ i a b, DifferentiableOn ℂ (fun y => K i y a b) (W i)) ∧
          (∀ i j y, y ∈ O i j → y ∈ W i → φ i j y ∈ W j →
            K j (φ i j y) * G i j y = G i j y * K i y) ∧
          (∀ i y, y ∈ W i → (K i y).mulVec (I i y) = I i y ∧
            (∃ u : ℂ, (K i y).mulVec (T i y) = u • T i y) ∧
            (∃ t : ℂ, (K i y).mulVec (Y i y) = Y i y + t • T i y)) ∧
          (∀ (p p₁ p₂ : ι × (Fin 5 → ℂ)) (j : κ), p.2 ∈ W p.1 →
            p₁.2 ∈ V₁ p₁.1 → p₂.2 ∈ V₂ p₂.1 → AtlasSame O φ p p₁ → AtlasSame O φ p p₂ →
            AtlasInChart O' (f₁ p₁) j →
              (B₁ p₁.1 j p₁.2 * G p.1 p₁.1 p.2) * K p.1 p.2 = B₂ p₂.1 j p₂.2 * G p.1 p₂.1 p.2)

end ProjectiveTwistorEinsteinGerms.Cards
