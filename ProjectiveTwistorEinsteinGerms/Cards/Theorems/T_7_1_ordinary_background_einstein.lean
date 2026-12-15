module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors

/-!
# Proposition 7.1 (full milestone): background Einstein metric, vanishing negative Weyl curvature,
# comparison naturality, and unique root-calibrated bundle lift

Assembles Block OBX (`T_7_1_physical_scale_exists`), physical scale and label uniqueness
(`T_7_1_physical_scale_unique`), the Einstein and vanishing negative Weyl / negative free curvature
record theorem (`T_7_1_background_einstein_weyl`), and comparison naturality plus unique root- and
`κ`-calibrated bundle lift `f_L` (`T_7_1_comparison_naturality_and_root_lift`) into the complete
Proposition 7.1 statement (manuscript L1326–1407) for arbitrary `Λ : ℂ` (including `Λ = 0`) with
no contactness hypothesis on `τ` and no membership in a generated image.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators Matrix

/-- Proposition 7.1 (manuscript L1326–1407) for any independent ordinary object (arbitrary `Λ : ℂ`,
including `Λ = 0`, without contactness on `τ`):
1. Unlabeled ordinary objects determine a unique physical scale germ `g` and unique numerical
   constant `Λ = markScalarCurvature g / 4` (`IsOrdinaryLabel`) with `g 0 = FixedTangent.metric`,
   `IsMarkedEinsteinGerm Λ g`, vanishing `negativeWeylSpinor Λ g E` in an analytic `g`-orthonormal
   frame `E` (`E 0 = 1`) on a positive ball, and vanishing negative free curvature record
   `∀ r, germMinusRecord Λ g r = 0`;
2. Labeled specialization for any `IsOrdinaryObject Λ U O φ ℓ lam aK τ β κ`: a physical scale
   exists, and every physical scale `g` is germ-unique and satisfies all conclusions in (1) with
   the prescribed label `Λ`;
3. Naturality of the physical scale under ordinary comparisons (`pullback ψ g₂ =ᶠ[𝓝 0] g₁` for any
   comparison preserving lines, `aK`, and `τ`; in particular `OrdinaryComparable` implies
   `FixedMarkIsometric g₁ g₂`);
4. Existence and germ uniqueness along `ℓ₁ 0` of the root- and `κ`-calibrated bundle isomorphism
   `f_L` (`E`) lifting any line-preserving biholomorphic threefold germ `(ψ, V, V', f, f')`. -/
def T_7_1_ordinary_background_einstein : Prop :=
  (∀ {ι : Type} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ : Bool → ℂ → ι → ℂ},
    IsOrdinaryUnlabeled U O φ ℓ lam aK τ β κ →
    ∃ (g : MetricField) (Λ : ℂ),
      IsOrdinaryPhysicalScale O φ ℓ lam aK τ g ∧
      IsOrdinaryLabel O φ ℓ lam aK τ Λ ∧
      Λ = markScalarCurvature g / 4 ∧
      g 0 = FixedTangent.metric ∧
      IsMarkedEinsteinGerm Λ g ∧
      (∀ g' : MetricField, IsOrdinaryPhysicalScale O φ ℓ lam aK τ g' →
        g' =ᶠ[𝓝 (0 : MPt)] g) ∧
      (∀ Λ' : ℂ, IsOrdinaryLabel O φ ℓ lam aK τ Λ' → Λ' = Λ) ∧
      (∃ (r : ℝ) (E : Point → Matrix Index Index ℂ),
        0 < r ∧ E 0 = 1 ∧
        (∀ i j, AnalyticOnNhd ℂ (fun x => E x i j) (Metric.ball (0 : Point) r)) ∧
        (∀ x ∈ Metric.ball (0 : Point) r,
          (E x)ᵀ * g x * E x = metric ∧
          ∀ A B C' D : SpinIndex, negativeWeylSpinor Λ g E x A B C' D = 0)) ∧
      (∀ r : ℕ, germMinusRecord Λ g r = 0)) ∧
  (∀ {ι : Type} {Λ : ℂ} {U : ι → Set (Fin 3 → ℂ)} {O : ι → ι → Set (Fin 3 → ℂ)}
    {φ : ι → ι → (Fin 3 → ℂ) → (Fin 3 → ℂ)} {ℓ : MPt → Bool → ℂ → ι × (Fin 3 → ℂ)}
    {lam : ι → ι → (Fin 3 → ℂ) → ℂ} {aK : ι → (Fin 3 → ℂ) → ℂ}
    {τ : ι → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)} {β : ι → ι → (Fin 3 → ℂ) → ℂ}
    {κ : Bool → ℂ → ι → ℂ},
    IsOrdinaryObject Λ U O φ ℓ lam aK τ β κ →
    (∃ g : MetricField, IsOrdinaryPhysicalScale O φ ℓ lam aK τ g) ∧
    (∀ g : MetricField, IsOrdinaryPhysicalScale O φ ℓ lam aK τ g →
      g 0 = FixedTangent.metric ∧
      Λ = markScalarCurvature g / 4 ∧
      IsMarkedEinsteinGerm Λ g ∧
      (∀ g' : MetricField, IsOrdinaryPhysicalScale O φ ℓ lam aK τ g' →
        g' =ᶠ[𝓝 (0 : MPt)] g) ∧
      (∃ (r : ℝ) (E : Point → Matrix Index Index ℂ),
        0 < r ∧ E 0 = 1 ∧
        (∀ i j, AnalyticOnNhd ℂ (fun x => E x i j) (Metric.ball (0 : Point) r)) ∧
        (∀ x ∈ Metric.ball (0 : Point) r,
          (E x)ᵀ * g x * E x = metric ∧
          ∀ A B C' D : SpinIndex, negativeWeylSpinor Λ g E x A B C' D = 0)) ∧
      (∀ r : ℕ, germMinusRecord Λ g r = 0))) ∧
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
