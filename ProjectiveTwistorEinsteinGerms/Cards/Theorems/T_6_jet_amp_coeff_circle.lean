module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The amplitude Taylor coefficient is its Cauchy integral on every positive circle
whose closed disk lies in the domain of complex differentiability. -/
def T_6_jet_amp_coeff_circle : Prop :=
  ∀ (f : ℂ → ℂ) (R : ℝ), 0 < R → DifferentiableOn ℂ f (Metric.closedBall 0 R) →
    ∀ n : ℕ, ampTaylorCoeff f n =
      circleIntegral (fun z => ((2 * Real.pi * Complex.I : ℂ)⁻¹ * (z ^ (n + 1))⁻¹) * f z) 0 R

end ProjectiveTwistorEinsteinGerms.Cards
