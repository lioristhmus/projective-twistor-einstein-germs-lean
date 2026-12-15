module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_short_leaf_quotient
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_alpha_descent_forms
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_data
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_3_ordinary_label
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_e_1_penrose_inverse

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric
open scoped BigOperators

/-- Fix the short-leaf quotient in Lemma 7.2 before descending the form.
The output retains the actual parallel factors, the two descent identities,
the complete family of lines with zero cocycle and the original physical scale.
This permits one parent and one incidence map in an entire family. -/
def T_7_2_fixed_quotient_descent_v1 : Prop :=
  ∀ (Λ : ℂ) (h : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ)
    (R₀ r : ℝ) (U : Bool → Set (Fin 3 → ℂ)) (O : Bool → Bool → Set (Fin 3 → ℂ))
    (φ : Bool → Bool → (Fin 3 → ℂ) → (Fin 3 → ℂ))
    (Ψ : Bool → (Fin 2 → ℂ) → Point × ℂ → Point × ℂ)
    (H : Bool → Point × ℂ → Fin 3 → ℂ)
    (Γ : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → Point × ℂ)
    (ℓ : Point → Bool → ℂ → Bool × (Fin 3 → ℂ)),
    IsMarkedNormalEinsteinOn Λ h ρ → IsRadialFrameOn h ρ E →
    (∀ x ∈ ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
      negativeWeylSpinor Λ h E x A B C D = 0) →
    R₀ ≤ ρ → HasFlatCommutingAlpha h E R₀ →
    IsShortLeafQuotient h E R₀ r U O φ Ψ H Γ ℓ →
    ∃ (tFactor : Bool → (Fin 2 → ℂ) → (Fin 3 → ℂ) → ℂ)
      (lam : Bool → Bool → (Fin 3 → ℂ) → ℂ)
      (aK : Bool → (Fin 3 → ℂ) → ℂ)
      (τ : Bool → (Fin 3 → ℂ) → ((Fin 3 → ℂ) →L[ℂ] ℂ)),
      -- Parallel transport factor `tFactor`
      (∀ a, DifferentiableOn ℂ (fun q : (Fin 2 → ℂ) × (Fin 3 → ℂ) => tFactor a q.1 q.2)
        (ball (0 : Fin 2 → ℂ) (2 * r) ×ˢ U a)) ∧
      (∀ a, ∀ z ∈ U a, tFactor a 0 z = 1 ∧
        ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), tFactor a lam₀ z ≠ 0) ∧
      -- Descended holomorphic line bundle `L`
      IsHoloLineBundle U O φ lam ∧
      (∀ a, ∀ z ∈ O a (!a), ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r),
        ‖(WithLp.toLp 2 (Γ a lam₀ z).1 : EuclideanSpace ℂ Index)‖ < r →
        lam a (!a) z =
          tFactor (!a) (alphaFree (!a) (Γ a lam₀ z).1) (φ a (!a) z) /
            (tFactor a lam₀ z * (Γ a lam₀ z).2)) ∧
      (∀ a, ∀ z ∈ U a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ W : Point × ℂ,
        tFactor a lam₀ z ^ 2 * alphaThetaForm h E a (Γ a lam₀ z) W =
          τ a z (fderiv ℂ (H a) (Γ a lam₀ z) W)) ∧
      (∀ a, ∀ z ∈ U a, ∀ lam₀ ∈ ball (0 : Fin 2 → ℂ) (2 * r), ∀ W₀ W₁ W₂ : Point × ℂ,
        tFactor a lam₀ z ^ 4 * alphaThreeForm h E a (Γ a lam₀ z) W₀ W₁ W₂ =
          aK a z * (Matrix.of ![fderiv ℂ (H a) (Γ a lam₀ z) W₀,
            fderiv ℂ (H a) (Γ a lam₀ z) W₁, fderiv ℂ (H a) (Γ a lam₀ z) W₂]).det) ∧
      ∃ κ : Bool → ℂ → Bool → ℂ,
        IsOrdinaryObject Λ U O φ ℓ lam aK τ (fun _ _ _ => 0) κ ∧
        IsOrdinaryPhysicalScale O φ ℓ lam aK τ h

end ProjectiveTwistorEinsteinGerms.Cards
