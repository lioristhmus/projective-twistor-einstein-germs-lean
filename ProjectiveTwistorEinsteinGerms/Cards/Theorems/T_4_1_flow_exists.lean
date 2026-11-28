module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Uniform-time existence for a bounded analytic autonomous vector field. For every `R > 0`
and bound `M` there is `T > 0` such that for every complete complex normed spaces `Q`, `S`,
every `U ⊆ Q` and every `F` jointly analytic on `U × ball 0 R` with `‖F‖ ≤ M` there, each
`q ∈ U` and each `y ∈ ball 0 (R/2)` have a real-time solution `γ` of `γ' = F(q, γ)` on
`[0, T]` (derivatives within `[0, T]`) with `γ 0 = y` and `‖γ t‖ ≤ 3R/4`. -/
def T_4_1_flow_exists : Prop :=
  ∀ R M : ℝ, 0 < R → ∃ T : ℝ, 0 < T ∧
    ∀ (Q S : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
      [NormedAddCommGroup S] [NormedSpace ℂ S] [CompleteSpace S]
      (U : Set Q) (F : Q × S → S),
      AnalyticOnNhd ℂ F (U ×ˢ Metric.ball (0 : S) R) →
      (∀ p ∈ U ×ˢ Metric.ball (0 : S) R, ‖F p‖ ≤ M) →
      ∀ q ∈ U, ∀ y ∈ Metric.ball (0 : S) (R / 2), ∃ γ : ℝ → S, γ 0 = y ∧
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          HasDerivWithinAt γ (F (q, γ t)) (Set.Icc (0 : ℝ) T) t ∧ ‖γ t‖ ≤ 3 * R / 4

end ProjectiveTwistorEinsteinGerms.Cards
