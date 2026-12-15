module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_fields
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_1_penrose_inverse



@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter
open scoped Topology BigOperators Matrix

/-- Compare the actual normalized charts and extract the same threefold
primitive and its two incidence reads, before taking contours. -/
def T_7_4_common_quotient_primitive_v4 : Prop :=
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
    OrdinaryComparable U₁ O₁ φ₁ (e1QuotientSkyLine H₁) lam₁ aK₁ τ₁ β₁ κ₁
        U₂ O₂ φ₂ (e1QuotientSkyLine H₂) lam₂ aK₂ τ₂ β₂ κ₂ →
    ∃ (δ P R : ℝ) (u : Bool → (Fin 3 → ℂ) → ℂ),
      0 < δ ∧ 1 < R ∧ R < P ∧ R ≤ 6/5 ∧
      (∀ a, e1QuotientBox δ P ⊆ U₁ a ∩ U₂ a ∧
        DifferentiableOn ℂ (u a) (e1QuotientBox δ P)) ∧
      (∀ y ∈ e1QuotientBox δ P, y ∈ O₁ false true → y ∈ O₂ false true →
        φ₁ false true y ∈ e1QuotientBox δ P →
        φ₁ false true y = φ₂ false true y ∧
        lam₁ false true y = lam₂ false true y ∧
        β₁ false true y - β₂ false true y =
          lam₁ false true y ^ 6 * u true (φ₁ false true y) - u false y) ∧
      ∀ᶠ x in 𝓝 (0 : Point),
        let B := fun a z => e1ParallelFactor6 h₁ E₁ Γ₁ a (e1AlphaFree a x) (H₁ a (x,z)) *
          u a (H₁ a (x,z))
        (∀ a, DifferentiableOn ℂ (B a) (ball 0 R)) ∧
        (∀ a z, ‖z‖ < R → H₁ a (x,z) = H₂ a (x,z)) ∧
        (∀ a z, ‖z‖ < R →
          e1ParallelFactor6 h₁ E₁ Γ₁ a (e1AlphaFree a x) (H₁ a (x,z)) =
          e1ParallelFactor6 h₂ E₂ Γ₂ a (e1AlphaFree a x) (H₂ a (x,z))) ∧
        ∀ z : ℂ, R⁻¹ < ‖z‖ → ‖z‖ < R →
          e1QuotientPullback h₁ E₁ H₁ Γ₁ (β₁ false true) (x,z) -
          e1QuotientPullback h₂ E₂ H₂ Γ₂ (β₂ false true) (x,z) =
            z ^ (-6 : ℤ) * B true z⁻¹ - B false z

end ProjectiveTwistorEinsteinGerms.Cards
end
