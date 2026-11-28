module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The sky branches (Proposition 4.2, manuscript 581, 596): for `‖x‖ < r/5` and direction
coordinates of norm `< 5/4` in the chart `c`, the geodesic from `x` with initial velocity
`F(x)(nullDir c z)` hits the hit chart `c` (within the buffer, with nonzero velocity factor),
the hit point, velocity factor and time are unique, so `skyBranch` is that hit; and `skyBranch`
(point, factor, time) is jointly holomorphic in `(x, z)` there. -/
def T_4_2_sky_branch : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    (∀ (x : Point) (c : Bool × Bool) (z : ℂ × ℂ), ‖x‖ < r / 5 → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
      skyHits F γ Tm r x c z (skyBranch F γ Tm r x c z).1 (skyBranch F γ Tm r x c z).2.1
        (skyBranch F γ Tm r x c z).2.2 ∧
      ∀ (w : Fin 5 → ℂ) (s τ : ℂ), skyHits F γ Tm r x c z w s τ →
        w = (skyBranch F γ Tm r x c z).1 ∧ s = (skyBranch F γ Tm r x c z).2.1 ∧
          τ = (skyBranch F γ Tm r x c z).2.2) ∧
    ∀ c : Bool × Bool,
      DifferentiableOn ℂ (fun q : Point × (ℂ × ℂ) => skyBranch F γ Tm r q.1 c q.2)
        {q | ‖q.1‖ < r / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4}

end ProjectiveTwistorEinsteinGerms.Cards
