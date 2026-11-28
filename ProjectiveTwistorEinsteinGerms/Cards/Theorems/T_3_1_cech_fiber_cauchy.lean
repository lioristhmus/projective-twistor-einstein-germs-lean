module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_chart
public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Iterated Cauchy formula in the two fiber variables. Let `F` be holomorphic on the overlap
of `(δ, ρ)`, `1 < s < ρ`, `0 < r`, `r s < δ`. For `‖x‖ < r`, `1/s ≤ |z| ≤ s` and constants
`c, d`, the iterated integral over `|w¹| = r` (outer) and `|w⁰| = r` (inner) of
`(w⁰)⁻¹ (w¹)⁻¹ c (1 - x⁰/w⁰)⁻¹ (1 - x¹/w¹)⁻¹ d F(w, z)` equals `(2πi)² c d F(x, z)`. -/
def T_3_1_cech_fiber_cauchy : Prop :=
  ∀ (F : CechPt → ℂ) (δ ρ r s : ℝ), 1 < s → s < ρ → 0 < r → r * s < δ →
    DifferentiableOn ℂ F (cechOverlapDomain δ ρ) →
    ∀ (x : CechFiber) (z c d : ℂ), ‖x‖ < r → s⁻¹ ≤ ‖z‖ → ‖z‖ ≤ s →
      circleIntegral (fun w1 : ℂ => circleIntegral (fun w0 : ℂ =>
          w0⁻¹ * w1⁻¹ * c * ((1 - x 0 / w0)⁻¹ * ((1 - x 1 / w1)⁻¹ * (d * F (![w0, w1], z)))))
        0 r) 0 r =
        (2 * Real.pi * Complex.I) ^ 2 * (c * (d * F (x, z)))

end ProjectiveTwistorEinsteinGerms.Cards
