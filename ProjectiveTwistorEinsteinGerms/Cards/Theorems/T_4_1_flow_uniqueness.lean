module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Forward uniqueness for a bounded analytic autonomous vector field. If `F` is jointly analytic
on `U × ball 0 R` with `‖F‖ ≤ M` there, `ρ < R`, and `q ∈ U`, then two real-time solutions of
`γ' = F(q, γ)` on `[0, T']` (derivatives within `[0, T']`) with the same initial value and
staying in `closedBall 0 ρ` coincide on `[0, T']`. -/
def T_4_1_flow_uniqueness : Prop :=
  ∀ (Q S : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup S] [NormedSpace ℂ S] [CompleteSpace S]
    (U : Set Q) (F : Q × S → S) (R M ρ T' : ℝ),
    ρ < R →
    AnalyticOnNhd ℂ F (U ×ˢ Metric.ball (0 : S) R) →
    (∀ p ∈ U ×ˢ Metric.ball (0 : S) R, ‖F p‖ ≤ M) →
    ∀ q ∈ U, ∀ γ₁ γ₂ : ℝ → S, γ₁ 0 = γ₂ 0 →
      (∀ t ∈ Set.Icc (0 : ℝ) T',
        HasDerivWithinAt γ₁ (F (q, γ₁ t)) (Set.Icc (0 : ℝ) T') t ∧ ‖γ₁ t‖ ≤ ρ) →
      (∀ t ∈ Set.Icc (0 : ℝ) T',
        HasDerivWithinAt γ₂ (F (q, γ₂ t)) (Set.Icc (0 : ℝ) T') t ∧ ‖γ₂ t‖ ≤ ρ) →
      ∀ t ∈ Set.Icc (0 : ℝ) T', γ₁ t = γ₂ t

end ProjectiveTwistorEinsteinGerms.Cards
