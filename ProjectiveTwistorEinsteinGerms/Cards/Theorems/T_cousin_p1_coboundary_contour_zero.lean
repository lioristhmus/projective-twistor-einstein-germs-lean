module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A two-chart coboundary of `𝒪(-(n+1))` on `ℙ¹` has vanishing contour coefficients: if
`A_N` and `A_S` are complex differentiable on `ball 0 R` with `1 < R`, then for every `j < n`,
`∮_{|ζ| = 1} ζ^j (ζ^{-(n+1)} A_S(ζ⁻¹) - A_N(ζ)) dζ = 0`. -/
def T_cousin_p1_coboundary_contour_zero : Prop :=
  ∀ (AN AS : ℂ → ℂ) (n : ℕ) (R : ℝ), 1 < R →
    DifferentiableOn ℂ AN (Metric.ball (0 : ℂ) R) →
    DifferentiableOn ℂ AS (Metric.ball (0 : ℂ) R) →
    ∀ j : ℕ, j < n →
      (∮ ζ in C(0, 1), ζ ^ j * (ζ ^ (-((n : ℤ) + 1)) * AS ζ⁻¹ - AN ζ)) = 0

end ProjectiveTwistorEinsteinGerms.Cards
