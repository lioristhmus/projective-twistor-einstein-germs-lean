module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A two-chart cocycle of `𝒪(-(n+1))` on `ℙ¹` with vanishing contour coefficients is a
two-chart coboundary, with a holomorphic parameter. Let `E` be a finite-dimensional complex
normed space, `P ⊆ E` open, `0 < ρ₁ < r₁ < 1 < r₂ < ρ₂`, and `F` complex differentiable on
`P × {ρ₁ < |ζ| < ρ₂}`. If `∮_{|ζ| = 1} ζ^j F(x, ζ) dζ = 0` for all `x ∈ P` and `j < n`, then
there are `A_N`, complex differentiable on `P × ball 0 r₂`, and `A_S`, complex differentiable
on `P × ball 0 r₁⁻¹`, with `F(x, ζ) = ζ^{-(n+1)} A_S(x, ζ⁻¹) - A_N(x, ζ)` for `x ∈ P`,
`r₁ < |ζ| < r₂` (the source orientation `ζ^m a_S(ζ⁻¹) - a_N(ζ)` with `m = -(n+1)`). -/
def T_cousin_p1_laurent_split : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (P : Set E) (F : E × ℂ → ℂ) (n : ℕ) (ρ₁ ρ₂ r₁ r₂ : ℝ),
    IsOpen P → 0 < ρ₁ → ρ₁ < r₁ → r₁ < 1 → 1 < r₂ → r₂ < ρ₂ →
    DifferentiableOn ℂ F (P ×ˢ {ζ : ℂ | ρ₁ < ‖ζ‖ ∧ ‖ζ‖ < ρ₂}) →
    (∀ x ∈ P, ∀ j : ℕ, j < n → (∮ ζ in C(0, 1), ζ ^ j * F (x, ζ)) = 0) →
    ∃ AN AS : E × ℂ → ℂ,
      DifferentiableOn ℂ AN (P ×ˢ Metric.ball (0 : ℂ) r₂) ∧
      DifferentiableOn ℂ AS (P ×ˢ Metric.ball (0 : ℂ) r₁⁻¹) ∧
      ∀ x ∈ P, ∀ ζ : ℂ, r₁ < ‖ζ‖ → ‖ζ‖ < r₂ →
        F (x, ζ) = ζ ^ (-((n : ℤ) + 1)) * AS (x, ζ⁻¹) - AN (x, ζ)

end ProjectiveTwistorEinsteinGerms.Cards
