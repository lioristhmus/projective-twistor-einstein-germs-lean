module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech_split
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Joint holomorphy of the splitting operators in a parameter: let `E` be a finite-dimensional
complex normed space, `P ⊆ E` open, `1 < r < R`, and `(t, w) ↦ F t w` complex differentiable on
`P × {R⁻¹ < |w| < R}`. Then `(t, ζ) ↦ p1LaurentNorth r (F t) ζ` and
`(t, ξ) ↦ p1LaurentSouth r (F t) ξ` are complex differentiable on `P × {|·| < r}`. -/
def T_p1p1_cech_laurent_split_holo : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (P : Set E) (F : E → ℂ → ℂ) (r R : ℝ), IsOpen P → 1 < r → r < R →
    DifferentiableOn ℂ (fun q : E × ℂ => F q.1 q.2) (P ×ˢ {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R}) →
      DifferentiableOn ℂ (fun q : E × ℂ => p1LaurentNorth r (F q.1) q.2)
          (P ×ˢ Metric.ball (0 : ℂ) r) ∧
        DifferentiableOn ℂ (fun q : E × ℂ => p1LaurentSouth r (F q.1) q.2)
          (P ×ˢ Metric.ball (0 : ℂ) r)

end ProjectiveTwistorEinsteinGerms.Cards
