module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech_split

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Splitting identity on a circle pair: if `1 < r < R` and `F` is complex differentiable on the
open annulus `R⁻¹ < |w| < R`, then for `r⁻¹ < |ζ| < r`,
`F(ζ) = ζ⁻¹ · p1LaurentSouth r F ζ⁻¹ - p1LaurentNorth r F ζ`. -/
def T_p1p1_cech_laurent_split_identity : Prop :=
  ∀ (F : ℂ → ℂ) (r R : ℝ), 1 < r → r < R →
    DifferentiableOn ℂ F {w : ℂ | R⁻¹ < ‖w‖ ∧ ‖w‖ < R} →
    ∀ ζ : ℂ, r⁻¹ < ‖ζ‖ → ‖ζ‖ < r →
      F ζ = ζ⁻¹ * p1LaurentSouth r F ζ⁻¹ - p1LaurentNorth r F ζ

end ProjectiveTwistorEinsteinGerms.Cards
