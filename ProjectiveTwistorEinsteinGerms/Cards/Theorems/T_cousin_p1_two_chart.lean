module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Moving a Čech cocycle of `𝒪(m)` on an arbitrary open cover of `ℙ¹` (with a holomorphic
parameter) to the standard two-chart cover. `ℙ¹` is read in the north chart `ζ` (`s = false`)
and the south chart `ξ = ζ⁻¹` (`s = true`); `E` is a finite-dimensional complex normed space
of parameters and `x₀ ∈ E`. The cover is given in both charts by open sets
`W s i ⊆ E × ℂ` with `(x, ζ) ∈ W false i ↔ (x, ζ⁻¹) ∈ W true i` for `ζ ≠ 0`, and
`{x₀} × ℂ ⊆ ⋃ i, W s i` in both charts. The cocycle is `c s i j`, complex differentiable on
`W s i ∩ W s j`, with `c s i j + c s j k = c s i k` on triple overlaps, written in the
trivialization of the chart `s` with the `𝒪(m)` rule `c false i j (x, ζ) = ζ^m c true i j
(x, ζ⁻¹)`. Then for every given radius `R > 1` there are `r > 0`, a function `F` complex
differentiable on `ball x₀ r × {R⁻¹ < |ζ| < R}`, and cochains `b s i`, complex differentiable on
`W s i ∩ (ball x₀ r × ball 0 R)`, such that the cover still covers `ball x₀ r × ball 0 R`
in both charts, `c s i j = b s j - b s i` inside one chart, and across the two charts
`c false i j (x, ζ) - F (x, ζ) = ζ^m b true j (x, ζ⁻¹) - b false i (x, ζ)` for
`x ∈ ball x₀ r`, `R⁻¹ < |ζ| < R`, `(x, ζ) ∈ W false i`, `(x, ζ⁻¹) ∈ W true j`: on the common
refinement of `{W i}` and the two discs, `c` and the two-chart cocycle `F` (with the source
orientation `ζ^m a_S(ζ⁻¹) - a_N(ζ)` of the north-to-south overlap) differ by the coboundary
of `b`. -/
def T_cousin_p1_two_chart : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (ι : Type) (m : ℤ) (W : Bool → ι → Set (E × ℂ)) (c : Bool → ι → ι → E × ℂ → ℂ) (x₀ : E),
    (∀ s i, IsOpen (W s i)) →
    (∀ i (x : E) (ζ : ℂ), ζ ≠ 0 → ((x, ζ) ∈ W false i ↔ (x, ζ⁻¹) ∈ W true i)) →
    (∀ (s : Bool) (ζ : ℂ), ∃ i, (x₀, ζ) ∈ W s i) →
    (∀ s i j, DifferentiableOn ℂ (c s i j) (W s i ∩ W s j)) →
    (∀ s i j k, ∀ p ∈ W s i ∩ W s j ∩ W s k, c s i j p + c s j k p = c s i k p) →
    (∀ i j (x : E) (ζ : ℂ), ζ ≠ 0 → (x, ζ) ∈ W false i → (x, ζ) ∈ W false j →
      c false i j (x, ζ) = ζ ^ m * c true i j (x, ζ⁻¹)) →
    ∀ R : ℝ, 1 < R →
    ∃ (r : ℝ) (F : E × ℂ → ℂ) (b : Bool → ι → E × ℂ → ℂ), 0 < r ∧
      (∀ (s : Bool), ∀ x ∈ Metric.ball x₀ r, ∀ ζ : ℂ, ‖ζ‖ < R → ∃ i, (x, ζ) ∈ W s i) ∧
      DifferentiableOn ℂ F (Metric.ball x₀ r ×ˢ {ζ : ℂ | R⁻¹ < ‖ζ‖ ∧ ‖ζ‖ < R}) ∧
      (∀ s i, DifferentiableOn ℂ (b s i) (W s i ∩ (Metric.ball x₀ r ×ˢ Metric.ball 0 R))) ∧
      (∀ s i j, ∀ p ∈ W s i ∩ W s j ∩ (Metric.ball x₀ r ×ˢ Metric.ball 0 R),
        c s i j p = b s j p - b s i p) ∧
      (∀ i j (x : E) (ζ : ℂ), x ∈ Metric.ball x₀ r → R⁻¹ < ‖ζ‖ → ‖ζ‖ < R →
        (x, ζ) ∈ W false i → (x, ζ⁻¹) ∈ W true j →
        c false i j (x, ζ) - F (x, ζ) = ζ ^ m * b true j (x, ζ⁻¹) - b false i (x, ζ))

end ProjectiveTwistorEinsteinGerms.Cards
