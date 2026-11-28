module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The contact Kodaira map lands in the sections of the contact line along the sky
(manuscript 613, "the point-family tangent is `H⁰(Q, 𝒪(1,1))`"): for a sky incidence and every
`x` near the mark and every `v ∈ T_x M`, the chartwise functions `skyKod φ α Q x v` form an
untwisted holomorphic section of the contact line `c` along the sky `Q_x`. -/
def T_4_3_kodaira_line_section : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    IsSkyIncidence U O φ α c Q →
    ∀ᶠ x in nhds (0 : MPt), ∀ v : MPt,
      IsSkyLineSection O φ c (Q x) 0 0 (fun a b z j => skyKod φ α Q x v a b z j)

end ProjectiveTwistorEinsteinGerms.Cards
