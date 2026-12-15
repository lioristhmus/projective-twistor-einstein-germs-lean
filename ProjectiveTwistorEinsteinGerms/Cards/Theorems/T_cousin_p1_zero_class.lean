module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- If the two-chart cocycle of `T_cousin_p1_two_chart` is a two-chart coboundary, the
original cocycle is a coboundary on the original cover of `ℙ¹`. Setting: `ℙ¹` in the north
(`s = false`) and south (`s = true`) charts, parameters in a complex normed space `E`, open
sets `W s i ⊆ E × ℂ` with `(x, ζ) ∈ W false i ↔ (x, ζ⁻¹) ∈ W true i` for `ζ ≠ 0`, and a
cochain `c s i j` with the cocycle rule on triple overlaps in each chart. Let `F` with cochains
`b` satisfy the conclusion of `T_cousin_p1_two_chart` on `(r, R)`, and suppose
`F = ζ^m A_S (x, ζ⁻¹) - A_N (x, ζ)` on `ball x₀ r × {R⁻¹ < |ζ| < R}` with `A_N`, `A_S`
complex differentiable on `ball x₀ r × ball 0 R`. Then there are cochains `e s i`, complex
differentiable on `W s i ∩ (ball x₀ r × ball 0 R)`, with `c s i j = e s j - e s i` there and
compatible across the charts as sections of `𝒪(m)`:
`e false i (x, ζ) = ζ^m e true i (x, ζ⁻¹)` for `x ∈ ball x₀ r`, `R⁻¹ < |ζ| < R`,
`(x, ζ) ∈ W false i`. -/
def T_cousin_p1_zero_class : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ι : Type) (m : ℤ) (W : Bool → ι → Set (E × ℂ)) (c : Bool → ι → ι → E × ℂ → ℂ) (x₀ : E)
    (r R : ℝ) (F AN AS : E × ℂ → ℂ) (b : Bool → ι → E × ℂ → ℂ),
    (∀ i (x : E) (ζ : ℂ), ζ ≠ 0 → ((x, ζ) ∈ W false i ↔ (x, ζ⁻¹) ∈ W true i)) →
    (∀ s i j k, ∀ p ∈ W s i ∩ W s j ∩ W s k, c s i j p + c s j k p = c s i k p) →
    (∀ s i, DifferentiableOn ℂ (b s i) (W s i ∩ (Metric.ball x₀ r ×ˢ Metric.ball 0 R))) →
    (∀ s i j, ∀ p ∈ W s i ∩ W s j ∩ (Metric.ball x₀ r ×ˢ Metric.ball 0 R),
      c s i j p = b s j p - b s i p) →
    (∀ i j (x : E) (ζ : ℂ), x ∈ Metric.ball x₀ r → R⁻¹ < ‖ζ‖ → ‖ζ‖ < R →
      (x, ζ) ∈ W false i → (x, ζ⁻¹) ∈ W true j →
      c false i j (x, ζ) - F (x, ζ) = ζ ^ m * b true j (x, ζ⁻¹) - b false i (x, ζ)) →
    DifferentiableOn ℂ AN (Metric.ball x₀ r ×ˢ Metric.ball 0 R) →
    DifferentiableOn ℂ AS (Metric.ball x₀ r ×ˢ Metric.ball 0 R) →
    (∀ x ∈ Metric.ball x₀ r, ∀ ζ : ℂ, R⁻¹ < ‖ζ‖ → ‖ζ‖ < R →
      F (x, ζ) = ζ ^ m * AS (x, ζ⁻¹) - AN (x, ζ)) →
    ∃ e : Bool → ι → E × ℂ → ℂ,
      (∀ s i, DifferentiableOn ℂ (e s i) (W s i ∩ (Metric.ball x₀ r ×ˢ Metric.ball 0 R))) ∧
      (∀ s i j, ∀ p ∈ W s i ∩ W s j ∩ (Metric.ball x₀ r ×ˢ Metric.ball 0 R),
        c s i j p = e s j p - e s i p) ∧
      ∀ i (x : E) (ζ : ℂ), x ∈ Metric.ball x₀ r → R⁻¹ < ‖ζ‖ → ‖ζ‖ < R →
        (x, ζ) ∈ W false i → e false i (x, ζ) = ζ ^ m * e true i (x, ζ⁻¹)

end ProjectiveTwistorEinsteinGerms.Cards
