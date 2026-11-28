module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Cauchy integral formula on a closed annulus centered at `0`. If `g` is complex
differentiable on `{R₁ ≤ |z| ≤ R₂}` with `0 < R₁` and `R₁ < |ζ| < R₂`, then
`∮_{|z|=R₂} g(z)/(z-ζ) dz - ∮_{|z|=R₁} g(z)/(z-ζ) dz = 2πi g(ζ)`. -/
def T_holo_annulus_cauchy_integral : Prop :=
  ∀ (g : ℂ → ℂ) (R1 R2 : ℝ) (ζ : ℂ), 0 < R1 → R1 < ‖ζ‖ → ‖ζ‖ < R2 →
    DifferentiableOn ℂ g {z : ℂ | R1 ≤ ‖z‖ ∧ ‖z‖ ≤ R2} →
    circleIntegral (fun z : ℂ => (z - ζ)⁻¹ * g z) 0 R2 -
        circleIntegral (fun z : ℂ => (z - ζ)⁻¹ * g z) 0 R1 =
      2 * Real.pi * Complex.I * g ζ

end ProjectiveTwistorEinsteinGerms.Cards
