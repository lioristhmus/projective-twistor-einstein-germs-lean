module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_sky_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Estimates for the hits from a base point `x` of the sky ball (Proposition 4.2, manuscript
581, 596): for `‖x‖ < r/5` and direction coordinates of norm `< 5/4` in the chart `c`, the
initial velocity `k = F(x)(nullDir c z)` has `‖k‖ ≤ 13/8`, `‖k‖ < K` and `‖k^{p̂}‖ ≥ 15/16`; and
every hit `(w, s, τ)` of `skyHits` has `‖τ‖ ≤ (32/15)‖x‖`, `‖hitBase c w‖ ≤ (9/2)‖x‖`,
`17/20 ≤ ‖s‖ ≤ 23/20` and `‖canonDir F c w‖ ≤ 2`. -/
def T_4_2_sky_branch_estimates : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r Tm : ℝ),
    IsHitFlowData g F γ ρ₀ R K T → 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
    ∀ (x : Point) (c : Bool × Bool) (z : ℂ × ℂ), ‖x‖ < r / 5 → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
      ‖(F x).mulVec (nullDir c z)‖ ≤ 13 / 8 ∧ ‖(F x).mulVec (nullDir c z)‖ < K ∧
      15 / 16 ≤ ‖(F x).mulVec (nullDir c z) (p1Hat c.1, p1Hat c.2)‖ ∧
      ∀ (w : Fin 5 → ℂ) (s τ : ℂ), skyHits F γ Tm r x c z w s τ →
        ‖τ‖ ≤ 32 / 15 * ‖x‖ ∧ ‖hitBase c w‖ ≤ 9 / 2 * ‖x‖ ∧ 17 / 20 ≤ ‖s‖ ∧ ‖s‖ ≤ 23 / 20 ∧
          ‖canonDir F c w‖ ≤ 2

end ProjectiveTwistorEinsteinGerms.Cards
