module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Basic estimates for hits (manuscript 581, 587–590: `|(b∘γ)' - 1| ≤ 1/2` and the time
buffer `|t| ≤ 2|b(γ(t) - γ(0))|`). Under `IsHitFlowData g F γ ρ₀ R K T`:
(i) a chart direction `k = F(x)(λ ⊗ π)` of a hit chart point (`‖x‖ < R`, `|w₃|, |w₄| < 2`) has
`‖k‖ ≤ 104/25`, its distinguished component within `4/25` of `1`, and `‖k‖ < K`;
(ii) `‖γ x k t - x - t k‖ ≤ ‖t‖/100`;
(iii) for `r ≤ R`, `Tm ≤ T`, a hit from a point of the chart `c` of radius `r` to a point of the
chart `d` of radius `r` at time `τ` with velocity factor `s` has `‖τ‖ < (5/4) r`,
`1/6 ≤ ‖s‖ ≤ 5`, and the component `(d̂₁, d̂₂)` of the initial direction exceeds `1/8` in
norm. -/
def T_4_2_hit_estimates : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T : ℝ), IsHitFlowData g F γ ρ₀ R K T →
    (∀ (c : Bool × Bool) (w : Fin 5 → ℂ), ‖hitBase c w‖ < R → ‖w 3‖ < 2 → ‖w 4‖ < 2 →
      ‖canonDir F c w‖ ≤ 104 / 25 ∧
      ‖canonDir F c w (p1Hat c.1, p1Hat c.2) - 1‖ ≤ 4 / 25 ∧
      ‖canonDir F c w‖ < K) ∧
    (∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
      ‖γ x k t - x - t • k‖ ≤ ‖t‖ / 100) ∧
    (∀ (r Tm : ℝ), r ≤ R → Tm ≤ T →
      ∀ (c d : Bool × Bool) (w w' : Fin 5 → ℂ) (s τ : ℂ),
        w ∈ canonChart r c → w' ∈ canonChart r d →
        canonHitAt F γ Tm (hitBase c w) (canonDir F c w) d w' s τ →
        ‖τ‖ < 5 / 4 * r ∧ 1 / 6 ≤ ‖s‖ ∧ ‖s‖ ≤ 5 ∧
        1 / 8 < ‖canonDir F c w (p1Hat d.1, p1Hat d.2)‖)

end ProjectiveTwistorEinsteinGerms.Cards
