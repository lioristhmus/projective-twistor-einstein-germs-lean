module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_chart

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A triple power series `∑ β(k₀, k₁, k) (w⁰)^k₀ (w¹)^k₁ ζ^k` whose coefficients satisfy
`‖β(k₀, k₁, k)‖ R^(k₀ + k₁) S^k ≤ C` is holomorphic on the chart piece `‖w‖ < δ'`,
`|ζ| < ρ'` whenever `δ' ≤ R` and `ρ' ≤ S`, and converges absolutely at every point of it. -/
def T_3_1_cech_power_series_holomorphic : Prop :=
  ∀ (β : ℕ × ℕ × ℕ → ℂ) (C R S δ' ρ' : ℝ), δ' ≤ R → ρ' ≤ S →
    (∀ i : ℕ × ℕ × ℕ, ‖β i‖ * R ^ (i.1 + i.2.1) * S ^ i.2.2 ≤ C) →
    DifferentiableOn ℂ
        (fun p : CechPt => ∑' i : ℕ × ℕ × ℕ, β i * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2))
        (cechChartDomain δ' ρ') ∧
      ∀ p ∈ cechChartDomain δ' ρ',
        Summable (fun i : ℕ × ℕ × ℕ => ‖β i * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2)‖)

end ProjectiveTwistorEinsteinGerms.Cards
