module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Uniform real-time flow of a bounded analytic autonomous vector field with analytic
dependence on parameters and initial values. For every `R > 0` and bound `M` there is a time
`T > 0` such that for all complete complex normed spaces `Q` (parameters) and `S` (states),
every open `U ⊆ Q` and every vector field `F` jointly analytic on `U × ball 0 R` with
`‖F‖ ≤ M` there, there is `Φ((q, y), t)` with: for each `t ∈ [0, T]`, `(q, y) ↦ Φ((q, y), t)`
is jointly analytic on `U × ball 0 (R/2)`; and for `q ∈ U`, `y ∈ ball 0 (R/2)`:
`Φ((q, y), 0) = y`, on `[0, T]` the curve solves `Φ' = F(q, Φ)` (derivative within `[0, T]`)
and stays in `closedBall 0 (3R/4)`, and every solution on `[0, T']` (`T' ≤ T`) starting at `y`
and staying in `closedBall 0 (3R/4)` coincides with it. -/
def T_4_1_uniform_analytic_flow : Prop :=
  ∀ R M : ℝ, 0 < R → ∃ T : ℝ, 0 < T ∧
    ∀ (Q S : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
      [NormedAddCommGroup S] [NormedSpace ℂ S] [CompleteSpace S]
      (U : Set Q) (F : Q × S → S),
      IsOpen U →
      AnalyticOnNhd ℂ F (U ×ˢ Metric.ball (0 : S) R) →
      (∀ p ∈ U ×ˢ Metric.ball (0 : S) R, ‖F p‖ ≤ M) →
      ∃ Φ : (Q × S) × ℝ → S,
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          AnalyticOnNhd ℂ (fun p => Φ (p, t)) (U ×ˢ Metric.ball (0 : S) (R / 2))) ∧
        ∀ q ∈ U, ∀ y ∈ Metric.ball (0 : S) (R / 2),
          Φ ((q, y), 0) = y ∧
          (∀ t ∈ Set.Icc (0 : ℝ) T,
            HasDerivWithinAt (fun s => Φ ((q, y), s)) (F (q, Φ ((q, y), t)))
              (Set.Icc (0 : ℝ) T) t ∧
            ‖Φ ((q, y), t)‖ ≤ 3 * R / 4) ∧
          ∀ (T' : ℝ) (γ : ℝ → S), T' ≤ T → γ 0 = y →
            (∀ t ∈ Set.Icc (0 : ℝ) T',
              HasDerivWithinAt γ (F (q, γ t)) (Set.Icc (0 : ℝ) T') t ∧
              ‖γ t‖ ≤ 3 * R / 4) →
            ∀ t ∈ Set.Icc (0 : ℝ) T', γ t = Φ ((q, y), t)

end ProjectiveTwistorEinsteinGerms.Cards
