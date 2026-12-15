module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison

/-!
# Proposition 7.1 (part c): comparison naturality and unique root comparison `f_L`

For any two unlabeled ordinary objects (`IsOrdinaryUnlabeled`, with no label hypothesis and no
contactness hypothesis on `τ`):
1. **Naturality of physical scale**: any comparison `(ψ, V, V', f, f', E_L)` preserving lines,
   `aK`, and `τ` pulls back the physical scale `g₂` to `g₁` (`pullback ψ g₂ =ᶠ[𝓝 0] g₁`). In
   particular, `OrdinaryComparable` implies `FixedMarkIsometric g₁ g₂`.
2. **Existence and uniqueness of root- and `κ`-calibrated `f_L` (`E`)**: given a biholomorphic
   threefold germ `(ψ, V, V', f, f')` (`ψ 0 = 0`, `Dψ 0 = id`) mapping `ℓ₁ x ↦ ℓ₂ (ψ x)` near `0`
   and `ℓ₁ 0 ↦ ℓ₂ 0` identically, there exists a holomorphic bundle isomorphism `E` on a shrunken
   atlas neighborhood `W` of `ℓ₁ 0` preserving transitions, `aK` (`E^4`), and `κ` along `ℓ₁ 0`,
   and any two such bundle isomorphisms agree as germs along `ℓ₁ 0`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open CoordinateFields Filter
open scoped Topology

/-- Naturality of the physical scale under ordinary comparisons and existence/uniqueness of the
root- and `κ`-calibrated line-bundle lift `f_L` (`E`). -/
def T_7_1_comparison_naturality_and_root_lift : Prop :=
  (∀ {ι κ' : Type}
    {U₁ : ι → Set (Fin 3 → ℂ)} {O₁ : ι → ι → Set (Fin 3 → ℂ)}
    {φ₁ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₁ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam₁ : ι → ι → (Fin 3 → ℂ) → ℂ} {aK₁ : ι → (Fin 3 → ℂ) → ℂ}
    {τ₁ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₁ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ₁ : Bool → ℂ → ι → ℂ}
    {U₂ : κ' → Set (Fin 3 → ℂ)} {O₂ : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ₂ : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₂ : MPt → Bool → ℂ → κ' × (Fin 3 → ℂ)}
    {lam₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ} {aK₂ : κ' → (Fin 3 → ℂ) → ℂ}
    {τ₂ : κ' → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ}
    {κ₂ : Bool → ℂ → κ' → ℂ}
    {g₁ g₂ : MetricField}
    {ψ : MPt → MPt} {V : ι → Set (Fin 3 → ℂ)} {V' : κ' → Set (Fin 3 → ℂ)}
    {f : ι × (Fin 3 → ℂ) → κ' × (Fin 3 → ℂ)} {f' : κ' × (Fin 3 → ℂ) → ι × (Fin 3 → ℂ)}
    {E : ι → κ' → (Fin 3 → ℂ) → ℂ},
    IsOrdinaryUnlabeled U₁ O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ β₁ κ₁ →
    IsOrdinaryUnlabeled U₂ O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ β₂ κ₂ →
    IsOrdinaryPhysicalScale O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ g₁ →
    IsOrdinaryPhysicalScale O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ g₂ →
    AnalyticAt ℂ ψ 0 → ψ 0 = 0 → HasFDerivAt ψ (ContinuousLinearMap.id ℂ MPt) 0 →
    IsAtlasNbhd U₁ O₁ φ₁ V {p | ∃ a ζ, p = ℓ₁ 0 a ζ} →
    IsAtlasNbhd U₂ O₂ φ₂ V' {q | ∃ a ζ, q = ℓ₂ 0 a ζ} →
    IsAtlasMapOn O₁ φ₁ O₂ φ₂ V f → IsAtlasMapOn O₂ φ₂ O₁ φ₁ V' f' →
    (∀ p q, AtlasMapsTo O₁ φ₁ O₂ φ₂ V f p q → AtlasMapsTo O₂ φ₂ O₁ φ₁ V' f' q p) →
    (∀ p q, AtlasMapsTo O₂ φ₂ O₁ φ₁ V' f' q p → AtlasMapsTo O₁ φ₁ O₂ φ₂ V f p q) →
    (∀ᶠ x in 𝓝 (0 : MPt), ∃ r : Bool → ℂ → Bool × ℂ, ∀ a ζ,
      AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (ℓ₁ x a ζ) (ℓ₂ (ψ x) (r a ζ).1 (r a ζ).2)) →
    (∀ a ζ, AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (ℓ₁ 0 a ζ) (ℓ₂ 0 a ζ)) →
    (∀ (i : ι) (i' : κ'), DifferentiableOn ℂ (fun y => E i i' y)
      {y | y ∈ V i ∧ AtlasInChart O₂ (f (i, y)) i'}) →
    (∀ (i i₂ : ι) (i' i₂' : κ') (y y₂ : Fin 3 → ℂ), y ∈ V i → y₂ ∈ V i₂ →
      AtlasSame O₁ φ₁ (i, y) (i₂, y₂) → AtlasInChart O₂ (f (i, y)) i' →
      AtlasInChart O₂ (f (i₂, y₂)) i₂' →
      E i₂ i₂' y₂ * lam₁ i i₂ y = lam₂ i' i₂' (atlasCoord φ₂ (f (i, y)) i') * E i i' y) →
    (∀ (i : ι) (i' : κ') (y : Fin 3 → ℂ), y ∈ V i → AtlasInChart O₂ (f (i, y)) i' →
      E i i' y ≠ 0 ∧
      aK₂ i' (atlasCoord φ₂ (f (i, y)) i') *
          (transJac (fun y' => atlasCoord φ₂ (f (i, y')) i') y).det =
        E i i' y ^ 4 * aK₁ i y ∧
      ∀ w, τ₂ i' (atlasCoord φ₂ (f (i, y)) i')
          (fderiv ℂ (fun y' => atlasCoord φ₂ (f (i, y')) i') y w) = E i i' y ^ 2 * τ₁ i y w) →
    ActualNonlinearMetricPullback.pullback ψ g₂ =ᶠ[𝓝 (0 : MPt)] g₁) ∧
  (∀ {ι κ' : Type}
    {U₁ : ι → Set (Fin 3 → ℂ)} {O₁ : ι → ι → Set (Fin 3 → ℂ)}
    {φ₁ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₁ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam₁ : ι → ι → (Fin 3 → ℂ) → ℂ} {aK₁ : ι → (Fin 3 → ℂ) → ℂ}
    {τ₁ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₁ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ₁ : Bool → ℂ → ι → ℂ}
    {U₂ : κ' → Set (Fin 3 → ℂ)} {O₂ : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ₂ : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₂ : MPt → Bool → ℂ → κ' × (Fin 3 → ℂ)}
    {lam₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ} {aK₂ : κ' → (Fin 3 → ℂ) → ℂ}
    {τ₂ : κ' → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ}
    {κ₂ : Bool → ℂ → κ' → ℂ}
    {g₁ g₂ : MetricField},
    IsOrdinaryUnlabeled U₁ O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ β₁ κ₁ →
    IsOrdinaryUnlabeled U₂ O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ β₂ κ₂ →
    IsOrdinaryPhysicalScale O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ g₁ →
    IsOrdinaryPhysicalScale O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ g₂ →
    OrdinaryComparable U₁ O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ β₁ κ₁ U₂ O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ β₂ κ₂ →
    FixedMarkIsometric g₁ g₂) ∧
  (∀ {ι κ' : Type}
    {U₁ : ι → Set (Fin 3 → ℂ)} {O₁ : ι → ι → Set (Fin 3 → ℂ)}
    {φ₁ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₁ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam₁ : ι → ι → (Fin 3 → ℂ) → ℂ} {aK₁ : ι → (Fin 3 → ℂ) → ℂ}
    {τ₁ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₁ : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ₁ : Bool → ℂ → ι → ℂ}
    {U₂ : κ' → Set (Fin 3 → ℂ)} {O₂ : κ' → κ' → Set (Fin 3 → ℂ)}
    {φ₂ : κ' → κ' → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ₂ : MPt → Bool → ℂ → κ' × (Fin 3 → ℂ)}
    {lam₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ} {aK₂ : κ' → (Fin 3 → ℂ) → ℂ}
    {τ₂ : κ' → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β₂ : κ' → κ' → (Fin 3 → ℂ) → ℂ}
    {κ₂ : Bool → ℂ → κ' → ℂ}
    {ψ : MPt → MPt} {V : ι → Set (Fin 3 → ℂ)} {V' : κ' → Set (Fin 3 → ℂ)}
    {f : ι × (Fin 3 → ℂ) → κ' × (Fin 3 → ℂ)} {f' : κ' × (Fin 3 → ℂ) → ι × (Fin 3 → ℂ)},
    IsOrdinaryUnlabeled U₁ O₁ φ₁ ℓ₁ lam₁ aK₁ τ₁ β₁ κ₁ →
    IsOrdinaryUnlabeled U₂ O₂ φ₂ ℓ₂ lam₂ aK₂ τ₂ β₂ κ₂ →
    AnalyticAt ℂ ψ 0 → ψ 0 = 0 → HasFDerivAt ψ (ContinuousLinearMap.id ℂ MPt) 0 →
    IsAtlasNbhd U₁ O₁ φ₁ V {p | ∃ a ζ, p = ℓ₁ 0 a ζ} →
    IsAtlasNbhd U₂ O₂ φ₂ V' {q | ∃ a ζ, q = ℓ₂ 0 a ζ} →
    IsAtlasMapOn O₁ φ₁ O₂ φ₂ V f → IsAtlasMapOn O₂ φ₂ O₁ φ₁ V' f' →
    (∀ p q, AtlasMapsTo O₁ φ₁ O₂ φ₂ V f p q → AtlasMapsTo O₂ φ₂ O₁ φ₁ V' f' q p) →
    (∀ p q, AtlasMapsTo O₂ φ₂ O₁ φ₁ V' f' q p → AtlasMapsTo O₁ φ₁ O₂ φ₂ V f p q) →
    (∀ᶠ x in 𝓝 (0 : MPt), ∃ r : Bool → ℂ → Bool × ℂ, ∀ a ζ,
      AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (ℓ₁ x a ζ) (ℓ₂ (ψ x) (r a ζ).1 (r a ζ).2)) →
    (∀ a ζ, AtlasMapsTo O₁ φ₁ O₂ φ₂ V f (ℓ₁ 0 a ζ) (ℓ₂ 0 a ζ)) →
    (∃ (W : ι → Set (Fin 3 → ℂ)) (E : ι → κ' → (Fin 3 → ℂ) → ℂ),
      IsAtlasNbhd U₁ O₁ φ₁ W {p | ∃ a ζ, p = ℓ₁ 0 a ζ} ∧
      (∀ i, W i ⊆ V i) ∧
      (∀ (i : ι) (i' : κ'), DifferentiableOn ℂ (fun y => E i i' y)
        {y | y ∈ W i ∧ AtlasInChart O₂ (f (i, y)) i'}) ∧
      (∀ (i i₂ : ι) (i' i₂' : κ') (y y₂ : Fin 3 → ℂ), y ∈ W i → y₂ ∈ W i₂ →
        AtlasSame O₁ φ₁ (i, y) (i₂, y₂) → AtlasInChart O₂ (f (i, y)) i' →
        AtlasInChart O₂ (f (i₂, y₂)) i₂' →
        E i₂ i₂' y₂ * lam₁ i i₂ y = lam₂ i' i₂' (atlasCoord φ₂ (f (i, y)) i') * E i i' y) ∧
      (∀ (i : ι) (i' : κ') (y : Fin 3 → ℂ), y ∈ W i → AtlasInChart O₂ (f (i, y)) i' →
        E i i' y ≠ 0 ∧
        aK₂ i' (atlasCoord φ₂ (f (i, y)) i') *
            (transJac (fun y' => atlasCoord φ₂ (f (i, y')) i') y).det =
          E i i' y ^ 4 * aK₁ i y) ∧
      (∀ a ζ (i : ι) (i' : κ'), AtlasInChart O₁ (ℓ₁ 0 a ζ) i →
        atlasCoord φ₁ (ℓ₁ 0 a ζ) i ∈ W i →
        AtlasInChart O₂ (f (i, atlasCoord φ₁ (ℓ₁ 0 a ζ) i)) i' →
        AtlasInChart O₂ (ℓ₂ 0 a ζ) i' →
        κ₁ a ζ i = E i i' (atlasCoord φ₁ (ℓ₁ 0 a ζ) i) * κ₂ a ζ i')) ∧
    (∀ (W₁ W₂ : ι → Set (Fin 3 → ℂ)) (E₁ E₂ : ι → κ' → (Fin 3 → ℂ) → ℂ),
      IsAtlasNbhd U₁ O₁ φ₁ W₁ {p | ∃ a ζ, p = ℓ₁ 0 a ζ} →
      IsAtlasNbhd U₁ O₁ φ₁ W₂ {p | ∃ a ζ, p = ℓ₁ 0 a ζ} →
      (∀ i, W₁ i ⊆ V i) → (∀ i, W₂ i ⊆ V i) →
      (∀ i i', DifferentiableOn ℂ (E₁ i i') {y | y ∈ W₁ i ∧ AtlasInChart O₂ (f (i, y)) i'}) →
      (∀ i i', DifferentiableOn ℂ (E₂ i i') {y | y ∈ W₂ i ∧ AtlasInChart O₂ (f (i, y)) i'}) →
      (∀ i i₂ i' i₂' y y₂, y ∈ W₁ i → y₂ ∈ W₁ i₂ → AtlasSame O₁ φ₁ (i, y) (i₂, y₂) →
        AtlasInChart O₂ (f (i, y)) i' → AtlasInChart O₂ (f (i₂, y₂)) i₂' →
        E₁ i₂ i₂' y₂ * lam₁ i i₂ y = lam₂ i' i₂' (atlasCoord φ₂ (f (i, y)) i') * E₁ i i' y) →
      (∀ i i₂ i' i₂' y y₂, y ∈ W₂ i → y₂ ∈ W₂ i₂ → AtlasSame O₁ φ₁ (i, y) (i₂, y₂) →
        AtlasInChart O₂ (f (i, y)) i' → AtlasInChart O₂ (f (i₂, y₂)) i₂' →
        E₂ i₂ i₂' y₂ * lam₁ i i₂ y = lam₂ i' i₂' (atlasCoord φ₂ (f (i, y)) i') * E₂ i i' y) →
      (∀ i i' y, y ∈ W₁ i → AtlasInChart O₂ (f (i, y)) i' →
        E₁ i i' y ≠ 0 ∧
        aK₂ i' (atlasCoord φ₂ (f (i, y)) i') *
            (transJac (fun y' => atlasCoord φ₂ (f (i, y')) i') y).det =
          E₁ i i' y ^ 4 * aK₁ i y) →
      (∀ i i' y, y ∈ W₂ i → AtlasInChart O₂ (f (i, y)) i' →
        E₂ i i' y ≠ 0 ∧
        aK₂ i' (atlasCoord φ₂ (f (i, y)) i') *
            (transJac (fun y' => atlasCoord φ₂ (f (i, y')) i') y).det =
          E₂ i i' y ^ 4 * aK₁ i y) →
      (∀ a ζ i i', AtlasInChart O₁ (ℓ₁ 0 a ζ) i → atlasCoord φ₁ (ℓ₁ 0 a ζ) i ∈ W₁ i →
        AtlasInChart O₂ (f (i, atlasCoord φ₁ (ℓ₁ 0 a ζ) i)) i' → AtlasInChart O₂ (ℓ₂ 0 a ζ) i' →
        κ₁ a ζ i = E₁ i i' (atlasCoord φ₁ (ℓ₁ 0 a ζ) i) * κ₂ a ζ i') →
      (∀ a ζ i i', AtlasInChart O₁ (ℓ₁ 0 a ζ) i → atlasCoord φ₁ (ℓ₁ 0 a ζ) i ∈ W₂ i →
        AtlasInChart O₂ (f (i, atlasCoord φ₁ (ℓ₁ 0 a ζ) i)) i' → AtlasInChart O₂ (ℓ₂ 0 a ζ) i' →
        κ₁ a ζ i = E₂ i i' (atlasCoord φ₁ (ℓ₁ 0 a ζ) i) * κ₂ a ζ i') →
      ∃ W₀ : ι → Set (Fin 3 → ℂ),
        IsAtlasNbhd U₁ O₁ φ₁ W₀ {p | ∃ a ζ, p = ℓ₁ 0 a ζ} ∧
        (∀ i, W₀ i ⊆ W₁ i) ∧
        (∀ i i₂ i' i₂' y y₂, y ∈ W₁ i → y₂ ∈ W₂ i₂ →
          AtlasIn O₁ φ₁ W₀ (i, y) → AtlasSame O₁ φ₁ (i, y) (i₂, y₂) →
          AtlasInChart O₂ (f (i, y)) i' → AtlasInChart O₂ (f (i₂, y₂)) i₂' →
          E₂ i₂ i₂' y₂ * lam₁ i i₂ y = lam₂ i' i₂' (atlasCoord φ₂ (f (i, y)) i') * E₁ i i' y)))

end ProjectiveTwistorEinsteinGerms.Cards
