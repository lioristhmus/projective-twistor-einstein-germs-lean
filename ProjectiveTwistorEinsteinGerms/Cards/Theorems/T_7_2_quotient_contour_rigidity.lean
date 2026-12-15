module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_fields
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_1_penrose_inverse

/-!
# Two-quotient rigidity and curved Penrose contour equivalence (`§7.2–§7.3`)

For any two normalized short alpha-leaf quotients `(Z₁, β₁)` and `(Z₂, β₂)` (`IsE2ShortLeafData`,
`lam_i = e1TwoChartBundleTrans`, `ℓ_i = e1QuotientSkyLine H_i`, `τ_i ∘ dH_i = alphaThetaForm`
along `e1AlphaSection`, `IsOrdinaryObject Λ`, `IsOrdinaryPhysicalScale ... h_i`) over marked
normal Einstein backgrounds `(h₁, ρ₁, E₁)` and `(h₂, ρ₂, E₂)` with the same `Λ : ℂ` (including
`Λ = 0`):

1. **Forward (`OrdinaryComparable → equal background & curved Penrose contour`)**:
   if `OrdinaryComparable (Z₁, β₁) (Z₂, β₂)`, then `germPlusRecord Λ h₁ = germPlusRecord Λ h₂`,
   `h₁ =ᶠ[𝓝 0] h₂`, `E₁ =ᶠ[𝓝 0] E₂`, and there exists `0 < ε₀ ≤ min ε₁ ε₂` such that
   `e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (β₁ false true) x B =
      e1CurvedContour2Chart h₂ E₂ H₂ Γ₂ (β₂ false true) x B`
   for all `x ∈ ball 0 ε₀` and `B : Fin 4 → SpinIndex`.
2. **Backward (`equal positive record & curved Penrose contour → OrdinaryComparable`)**:
   if `germPlusRecord Λ h₁ = germPlusRecord Λ h₂` and the curved Penrose contours of `β₁ false true`
   and `β₂ false true` agree on some positive ball `ball 0 ε₀`, then `OrdinaryComparable` holds in
   both directions between `(Z₁, β₁)` and `(Z₂, β₂)`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators Matrix

/-- Two-quotient rigidity: `OrdinaryComparable` between two normalized `IsE2ShortLeafData`
ordinary quotients is equivalent to equality of their positive free curvature records
`germPlusRecord Λ h₁ = germPlusRecord Λ h₂` together with germ equality of their curved Penrose
contour fields `e1CurvedContour2Chart`. -/
def T_7_2_quotient_contour_rigidity : Prop :=
  ∀ (Λ : ℂ)
    (h₁ : MetricField) (ρ₁ R₀₁ r₁ ε₁ : ℝ) (E₁ : Point → Matrix Index Index ℂ)
    (U₁ : Bool → Set (Fin 3 → ℂ)) (O₁ : Bool → Bool → Set (Fin 3 → ℂ))
    (φ₁ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (H₁ : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ₁ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (lam₁ : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (aK₁ : Bool → (Fin 3 → ℂ) → ℂ)
    (τ₁ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (β₁ : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (κ₁ : Bool → ℂ → Bool → ℂ)
    (h₂ : MetricField) (ρ₂ R₀₂ r₂ ε₂ : ℝ) (E₂ : Point → Matrix Index Index ℂ)
    (U₂ : Bool → Set (Fin 3 → ℂ)) (O₂ : Bool → Bool → Set (Fin 3 → ℂ))
    (φ₂ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (H₂ : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ₂ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (lam₂ : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (aK₂ : Bool → (Fin 3 → ℂ) → ℂ)
    (τ₂ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ))
    (β₂ : Bool → Bool → (Fin 3 → ℂ) → ℂ)
    (κ₂ : Bool → ℂ → Bool → ℂ),
    IsMarkedNormalEinsteinOn Λ h₁ ρ₁ → IsRadialFrameOn h₁ ρ₁ E₁ → R₀₁ ≤ ρ₁ →
    IsMarkedNormalEinsteinOn Λ h₂ ρ₂ → IsRadialFrameOn h₂ ρ₂ E₂ → R₀₂ ≤ ρ₂ →
    IsE2ShortLeafData h₁ E₁ R₀₁ r₁ ε₁ U₁ O₁ φ₁ H₁ Γ₁ →
    IsE2ShortLeafData h₂ E₂ R₀₂ r₂ ε₂ U₂ O₂ φ₂ H₂ Γ₂ →
    (∀ a b, ∀ z ∈ O₁ a b, lam₁ a b z = e1TwoChartBundleTrans h₁ E₁ φ₁ Γ₁ a b z) →
    (∀ a b, ∀ z ∈ O₂ a b, lam₂ a b z = e1TwoChartBundleTrans h₂ E₂ φ₂ Γ₂ a b z) →
    (∀ a, ∀ z ∈ U₁ a, ∀ W : Point × ℂ,
      alphaThetaForm h₁ E₁ a (e1AlphaSection a z) W =
        τ₁ a z (fderiv ℂ (H₁ a) (e1AlphaSection a z) W)) →
    (∀ a, ∀ z ∈ U₂ a, ∀ W : Point × ℂ,
      alphaThetaForm h₂ E₂ a (e1AlphaSection a z) W =
        τ₂ a z (fderiv ℂ (H₂ a) (e1AlphaSection a z) W)) →
    IsOrdinaryObject Λ U₁ O₁ φ₁ (e1QuotientSkyLine H₁) lam₁ aK₁ τ₁ β₁ κ₁ →
    IsOrdinaryObject Λ U₂ O₂ φ₂ (e1QuotientSkyLine H₂) lam₂ aK₂ τ₂ β₂ κ₂ →
    IsOrdinaryPhysicalScale O₁ φ₁ (e1QuotientSkyLine H₁) lam₁ aK₁ τ₁ h₁ →
    IsOrdinaryPhysicalScale O₂ φ₂ (e1QuotientSkyLine H₂) lam₂ aK₂ τ₂ h₂ →
    -- (1) Forward: `OrdinaryComparable` implies equal records, equal germs `(h, E)`, and equal curved Penrose contour
    (OrdinaryComparable U₁ O₁ φ₁ (e1QuotientSkyLine H₁) lam₁ aK₁ τ₁ β₁ κ₁
        U₂ O₂ φ₂ (e1QuotientSkyLine H₂) lam₂ aK₂ τ₂ β₂ κ₂ →
      germPlusRecord Λ h₁ = germPlusRecord Λ h₂ ∧
      h₁ =ᶠ[𝓝 (0 : Point)] h₂ ∧
      E₁ =ᶠ[𝓝 (0 : Point)] E₂ ∧
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ min ε₁ ε₂ ∧
        ∀ x ∈ ball (0 : Point) ε₀, ∀ B : Fin 4 → SpinIndex,
          e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (β₁ false true) x B =
            e1CurvedContour2Chart h₂ E₂ H₂ Γ₂ (β₂ false true) x B) ∧
    -- (2) Backward: equal positive record and equal curved Penrose contour germ imply `OrdinaryComparable` both ways
    (germPlusRecord Λ h₁ = germPlusRecord Λ h₂ →
      (∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ x ∈ ball (0 : Point) ε₀, ∀ B : Fin 4 → SpinIndex,
          e1CurvedContour2Chart h₁ E₁ H₁ Γ₁ (β₁ false true) x B =
            e1CurvedContour2Chart h₂ E₂ H₂ Γ₂ (β₂ false true) x B) →
      OrdinaryComparable U₁ O₁ φ₁ (e1QuotientSkyLine H₁) lam₁ aK₁ τ₁ β₁ κ₁
        U₂ O₂ φ₂ (e1QuotientSkyLine H₂) lam₂ aK₂ τ₂ β₂ κ₂ ∧
      OrdinaryComparable U₂ O₂ φ₂ (e1QuotientSkyLine H₂) lam₂ aK₂ τ₂ β₂ κ₂
        U₁ O₁ φ₁ (e1QuotientSkyLine H₁) lam₁ aK₁ τ₁ β₁ κ₁)

end ProjectiveTwistorEinsteinGerms.Cards
