module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_fixed_lift_model

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section

open FixedTangent MvPolynomial Metric Set
open scoped NNReal

def T_c_1_local_primitive : Prop :=
  (∀ (P : GenerationPresentation) (R : ℝ≥0) (_hR : 0 < R) (δ : ℝ) (m : ℕ)
      (h₀ : d5SymTF m) (A : WChart0)
      (_hA : ∀ s e, ContinuousOn (fun q => (A s q).coeff e) (sphere (0 : ℂ) R ×ˢ sphere 0 R))
      (_dA : ∀ s, ∀ q ∈ p1p1ChartDomain R, wRayD (appendixCUnitChartRay P s q) (A s q) =
        ((m : ℂ) + 1) • appendixCUnitChartInput P m h₀ s q),
      let a := appendixCConstructedPrimitives P R m h₀ A
      WScalar0 R (m + 1) a ∧
      ∀ i, ∀ z ∈ k5Tube δ R, let k := generationFlatNull P i z
        wRayD k (a i.swap (z 2,z 4)) = (1 / 2 : ℂ) • wTensorValue h₀.1 k) ∧
  (∀ (R₁ R₂ : ℝ≥0) (m : ℕ) (i : Index)
      (k : ℂ × ℂ → Index → ℂ) (L A B b d : ℂ × ℂ → D5Poly) (α : ℂ)
      (_hA : ∀ e : Index →₀ ℕ, Continuous (fun z => (A z).coeff e))
      (_hB : ∀ e : Index →₀ ℕ, Continuous (fun z => (B z).coeff e))
      (q : ℂ × ℂ) (_hq : q ∈ ball (0 : ℂ) R₁ ×ˢ ball (0 : ℂ) R₂),
      appendixCCorrectedPrimitive R₁ R₂ m i k L (fun z => A z + α • B z) (fun z => b z + α • d z) q =
        appendixCCorrectedPrimitive R₁ R₂ m i k L A b q + α • appendixCCorrectedPrimitive R₁ R₂ m i k L B d q) ∧
  (∀ (R₁ R₂ : ℝ≥0) (_h₁ : 0 < R₁) (_h₂ : 0 < R₂) (m : ℕ) (i : Index)
      (k : ℂ × ℂ → Index → ℂ) (L A b : ℂ × ℂ → D5Poly)
      (_hA : ∀ e : Index →₀ ℕ, ContinuousOn (fun q => (A q).coeff e) (sphere 0 R₁ ×ˢ sphere 0 R₂)),
      let U : Set (ℂ × ℂ) := ball (0 : ℂ) R₁ ×ˢ ball (0 : ℂ) R₂
      (∀ j, DifferentiableOn ℂ (fun q => k q j) U) →
      appendixCAngularHolomorphic U L → appendixCAngularHolomorphic U b →
      (∀ q ∈ U, k q i = 1 ∧ L q ∈ d5Hom 1 ∧ wRayD (k q) (L q) = 1 ∧
        b q ∈ d5Hom m ∧ wRayD (k q) (A q) = ((m : ℂ) + 1) • b q) →
      let a := appendixCCorrectedPrimitive R₁ R₂ m i k L A b
      appendixCAngularHolomorphic U a ∧
      ∀ q ∈ U, a q ∈ d5Hom (m + 1) ∧ wRayD (k q) (a q) = ((m : ℂ) + 1) • b q ∧
        let w := A q - appendixCProjectPolynomial R₁ R₂ (m + 1) A q
        a q = A q - (w - c1FixedPrimitive m i (k q) (L q) (((m : ℂ) + 1)⁻¹ • wRayD (k q) w)))

end

end ProjectiveTwistorEinsteinGerms.Cards
