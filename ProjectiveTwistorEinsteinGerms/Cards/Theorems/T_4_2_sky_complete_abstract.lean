module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Completeness of a sky from its Kodaira formula (Proposition 4.2, manuscript 598: the
point-family derivative is `v ↦ [k ↦ g(k, v)]`). Abstract form, for any holomorphic atlas
of dimension `5`, any one-forms `α`, line transitions `c` and map `Q`: if the sky `Q x` takes
values in the chart domains, is holomorphic in `z`, is well defined on `ℙ¹ × ℙ¹`, carries a
nowhere vanishing section `t` of `𝓛 ⊗ 𝒪(-1,-1)`, and its contact Kodaira map is
`skyKod(v) = t · G(A (λ ⊗ π), v)` with `Aᵀ G A = η`, then the Kodaira map is injective and
every section of `𝓛` along the sky is `skyKod(v)` for some `v`. -/
def T_4_2_sky_complete_abstract : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ)) (c : ι → ι → (Fin 5 → ℂ) → ℂ)
    (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)) (x : MPt)
    (G A : Matrix FixedTangent.Index FixedTangent.Index ℂ)
    (t : Bool → Bool → ℂ × ℂ → ι → ℂ),
    IsHoloAtlas 5 U O φ →
    (∀ a b z, (Q x a b z).2 ∈ U (Q x a b z).1) →
    (∀ a b z, ∃ j, IsAtlasHolAt O φ (Q x a b) z j) →
    IsSkyChartCompatible O φ (Q x) →
    IsSkyLineSection O φ c (Q x) (-1) (-1) t → SkyNowhereZero O (Q x) t →
    A.transpose * G * A = FixedTangent.metric →
    (∀ (v : MPt) a b z j, AtlasInChart O (Q x a b z) j →
      skyKod φ α Q x v a b z j = t a b z j * metricPair G (A.mulVec (nullDir (a, b) z)) v) →
    (∀ v : MPt, (∀ a b z j, AtlasInChart O (Q x a b z) j → skyKod φ α Q x v a b z j = 0) →
      v = 0) ∧
    (∀ s, IsSkyLineSection O φ c (Q x) 0 0 s → ∃ v : MPt,
      ∀ a b z j, AtlasInChart O (Q x a b z) j → s a b z j = skyKod φ α Q x v a b z j)

end ProjectiveTwistorEinsteinGerms.Cards
