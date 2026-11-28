module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_chart

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Parametrized power series on a chart piece. Let `T ⊆ ℂ^k` be open, `0 ≤ δ' < R`,
`0 ≤ ρ' < S`, and let `β t i` (`i = (k₀, k₁, k) ∈ ℕ³`) be holomorphic in `t` on `T` with
`‖β t i‖ R^(k₀ + k₁) S^k ≤ C` for `t ∈ T`. Then
`(t, p) ↦ ∑ β t i (w⁰)^k₀ (w¹)^k₁ ζ^k` is jointly holomorphic on
`T × (chart piece of (δ', ρ'))`, is bounded there by one constant, and the series
converges absolutely at every such point. -/
def T_3_1_cech_power_series_family : Prop :=
  ∀ (k : ℕ) (T : Set (Fin k → ℂ)) (β : (Fin k → ℂ) → ℕ × ℕ × ℕ → ℂ) (C R S δ' ρ' : ℝ),
    IsOpen T → 0 ≤ δ' → δ' < R → 0 ≤ ρ' → ρ' < S →
    (∀ i : ℕ × ℕ × ℕ, DifferentiableOn ℂ (fun t => β t i) T) →
    (∀ t ∈ T, ∀ i : ℕ × ℕ × ℕ, ‖β t i‖ * R ^ (i.1 + i.2.1) * S ^ i.2.2 ≤ C) →
    DifferentiableOn ℂ
        (fun q : (Fin k → ℂ) × CechPt => ∑' i : ℕ × ℕ × ℕ,
          β q.1 i * (q.2.1 0 ^ i.1 * q.2.1 1 ^ i.2.1 * q.2.2 ^ i.2.2))
        (T ×ˢ cechChartDomain δ' ρ') ∧
      (∃ K : ℝ, ∀ t ∈ T, ∀ p ∈ cechChartDomain δ' ρ',
        ‖∑' i : ℕ × ℕ × ℕ, β t i * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2)‖ ≤ K) ∧
      ∀ t ∈ T, ∀ p ∈ cechChartDomain δ' ρ',
        Summable (fun i : ℕ × ℕ × ℕ => ‖β t i * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2)‖)

end ProjectiveTwistorEinsteinGerms.Cards
