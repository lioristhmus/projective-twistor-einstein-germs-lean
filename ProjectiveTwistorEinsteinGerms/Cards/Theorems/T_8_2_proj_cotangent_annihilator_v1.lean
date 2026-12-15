module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_8_2_proj_cotangent_v1

/-!
# Theorem 8.2 (Block CL-B1): Projectivized Cotangent Contact 5-Fold & Annihilator Local Biholomorphism (`T_8_2_proj_cotangent_annihilator_v1`)

Pure statement card (zero `T_*`, `C_*`, or `S_*` imports) covering Clauses (1) and (2) of
`T_8_2_cotangent_contact_comparison_v1`:
1. `projCotangent` of any 3D holomorphic atlas is an `IsHoloAtlas 5` carrying an `IsHoloContact`
   structure `(projCotAlpha, projCotC)`.
2. For any 5D contact manifold, 3D complex manifold, and alpha-submersion `IsAlphaSubmersion`,
   the annihilator map `C(z) = Ann(dρ(𝒟_z))` is uniquely determined, holomorphic, covers `ρ`,
   pulls back the tautological contact form with nonzero multiplier intertwining the contact line
   bundles, has bijective differential (hence local holomorphic inverses) via the contact Levi
   pairing, and sends Legendrian curves projecting to a 3-fold curve into its conormal locus.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology BigOperators

/-- Clauses (1) and (2) of Theorem 8.2 Block CL-B: `ℙ(T^* Z)` contact 5-fold atlas and
annihilator map `C(z) = Ann(dρ(𝒟_z))` local biholomorphism & conormal landing. -/
def T_8_2_proj_cotangent_annihilator_v1 : Prop :=
  (∀ (ι : Type) (U : ι → Set (Fin 3 → ℂ)) (O : ι → ι → Set (Fin 3 → ℂ))
    (φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)),
    IsHoloAtlas 3 U O φ →
    IsHoloAtlas 5 (projCotU U) (projCotO O φ) (projCotPhi φ) ∧
    IsHoloContact (projCotU U) (projCotO O φ) (projCotPhi φ) projCotAlpha (projCotC φ)) ∧
  (∀ (ι κ : Type)
    (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ))
    (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ)
    (U3 : κ → Set (Fin 3 → ℂ)) (O3 : κ → κ → Set (Fin 3 → ℂ))
    (φ3 : κ → κ → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (V : ι → Set (Fin 5 → ℂ)) (ρ : ι × (Fin 5 → ℂ) → κ × (Fin 3 → ℂ)),
    IsHoloAtlas 5 U O φ → IsHoloContact U O φ α c → IsHoloAtlas 3 U3 O3 φ3 →
    IsAlphaSubmersion U O φ α U3 O3 φ3 V ρ →
    let C := annihilatorMap α φ3 ρ
    (∀ (i : ι) (y : Fin 5 → ℂ) (j : κ), y ∈ V i → AtlasInChart O3 (ρ (i, y)) j →
      let ξ := annihilatorCovector α φ3 ρ i y j
      ξ ≠ 0 ∧ IsAnnihilatorCovector α φ3 ρ i y j ξ ∧
      ∀ ξ' : Fin 3 → ℂ, IsAnnihilatorCovector α φ3 ρ i y j ξ' → ξ' = ξ) ∧
    IsAtlasMapOn O φ (projCotO O3 φ3) (projCotPhi φ3) V C ∧
    (∀ (i : ι) (y : Fin 5 → ℂ), y ∈ V i →
      (C (i, y)).2 ∈ projCotU U3 (C (i, y)).1 ∧
      projCotProj (C (i, y)) = ρ (i, y)) ∧
    (∀ (i : ι) (y : Fin 5 → ℂ) (jl : κ × Fin 3), y ∈ V i →
      AtlasInChart (projCotO O3 φ3) (C (i, y)) jl →
      let ξ := annihilatorCovector α φ3 ρ i y jl.1
      ξ jl.2 ≠ 0 ∧
      (∀ v : Fin 5 → ℂ,
        projCotAlpha jl (atlasCoord (projCotPhi φ3) (C (i, y)) jl)
          (fderiv ℂ (fun y' => atlasCoord (projCotPhi φ3) (C (i, y')) jl) y v) =
          (ξ jl.2)⁻¹ * α i y v)) ∧
    (∀ (i₁ i₂ : ι) (jl₁ jl₂ : κ × Fin 3) (y₁ y₂ : Fin 5 → ℂ),
      y₁ ∈ V i₁ → y₂ ∈ V i₂ → AtlasSame O φ (i₁, y₁) (i₂, y₂) →
      AtlasInChart (projCotO O3 φ3) (C (i₁, y₁)) jl₁ →
      AtlasInChart (projCotO O3 φ3) (C (i₂, y₂)) jl₂ →
      (annihilatorCovector α φ3 ρ i₂ y₂ jl₂.1 jl₂.2)⁻¹ * c i₁ i₂ y₁ =
        projCotC φ3 jl₁ jl₂ (atlasCoord (projCotPhi φ3) (C (i₁, y₁)) jl₁) *
          (annihilatorCovector α φ3 ρ i₁ y₁ jl₁.1 jl₁.2)⁻¹) ∧
    (∀ (i : ι) (y : Fin 5 → ℂ) (jl : κ × Fin 3), y ∈ V i →
      AtlasInChart (projCotO O3 φ3) (C (i, y)) jl →
      let f_loc : (Fin 5 → ℂ) → (Fin 5 → ℂ) :=
        fun y' => atlasCoord (projCotPhi φ3) (C (i, y')) jl
      Function.Bijective (fderiv ℂ f_loc y) ∧
      ∃ (W_src W_tgt : Set (Fin 5 → ℂ)) (g_loc : (Fin 5 → ℂ) → (Fin 5 → ℂ)),
        IsOpen W_src ∧ IsOpen W_tgt ∧ y ∈ W_src ∧ f_loc y ∈ W_tgt ∧
        W_src ⊆ V i ∧ W_tgt ⊆ projCotU U3 jl ∧
        (∀ y' ∈ W_src, AtlasInChart (projCotO O3 φ3) (C (i, y')) jl ∧ f_loc y' ∈ W_tgt) ∧
        DifferentiableOn ℂ f_loc W_src ∧ DifferentiableOn ℂ g_loc W_tgt ∧
        (∀ y' ∈ W_src, g_loc (f_loc y') = y') ∧
        (∀ w' ∈ W_tgt, g_loc w' ∈ W_src ∧ f_loc (g_loc w') = w')) ∧
    (∀ (i : ι) (σ : ℂ → Fin 5 → ℂ) (γ : ℂ → κ × (Fin 3 → ℂ)) (ζ : ℂ),
      σ ζ ∈ V i → DifferentiableAt ℂ σ ζ →
      α i (σ ζ) (deriv σ ζ) = 0 →
      (∀ᶠ ζ' in 𝓝 ζ, AtlasSame O3 φ3 (ρ (i, σ ζ')) (γ ζ')) →
      IsConormalToCurve φ3 γ ζ (C (i, σ ζ))))

end ProjectiveTwistorEinsteinGerms.Cards

end