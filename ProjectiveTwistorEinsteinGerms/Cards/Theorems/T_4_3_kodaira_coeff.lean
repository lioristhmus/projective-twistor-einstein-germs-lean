module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_sky_incidence

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The Kodaira map in bilinear coordinates (manuscript 613, `T_x M ≅ H⁰(Q, 𝒪(1,1))`): for a
sky incidence and every `x` near the mark there is an injective linear map `Φ : MPt → ℂ⁴`
(the coefficients `(u₀, u₁, u₂, u₃)` of the section `skyKod(v) / s`, `s` a nowhere vanishing
section of `𝓛 ⊗ 𝒪(-1,-1)`, in the north chart `u₀ + u₁ p₁ + u₂ p₂ + u₃ p₁ p₂`) such that, if the
Kodaira function of `v` vanishes together with its derivative at a point `p` of the north chart
(read in a chart containing a neighborhood), then `Φ v` satisfies the corresponding first-jet
equations at `p`. -/
def T_4_3_kodaira_coeff : Prop :=
  ∀ (ι : Type) (U : ι → Set (Fin 5 → ℂ)) (O : ι → ι → Set (Fin 5 → ℂ))
    (φ : ι → ι → (Fin 5 → ℂ) → (Fin 5 → ℂ)) (α : ι → (Fin 5 → ℂ) → ((Fin 5 → ℂ) →L[ℂ] ℂ))
    (c : ι → ι → (Fin 5 → ℂ) → ℂ) (Q : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)),
    IsSkyIncidence U O φ α c Q →
    ∀ᶠ x in nhds (0 : MPt), ∃ Φ : MPt →ₗ[ℂ] (Fin 4 → ℂ), Function.Injective Φ ∧
      ∀ (v : MPt) (p : ℂ × ℂ) (j : ι),
        (∀ᶠ z' in nhds p, AtlasInChart O (Q x false false z') j) →
        skyKod φ α Q x v false false p j = 0 →
        (∀ w : ℂ × ℂ, fderiv ℂ (fun z' => skyKod φ α Q x v false false z' j) p w = 0) →
        Φ v 0 + Φ v 1 * p.1 + Φ v 2 * p.2 + Φ v 3 * (p.1 * p.2) = 0 ∧
          Φ v 1 + Φ v 3 * p.2 = 0 ∧ Φ v 2 + Φ v 3 * p.1 = 0

end ProjectiveTwistorEinsteinGerms.Cards
