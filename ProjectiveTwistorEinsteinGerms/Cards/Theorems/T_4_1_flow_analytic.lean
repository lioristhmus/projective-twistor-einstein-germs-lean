module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Analytic dependence of a bounded analytic flow on parameters and initial values. Let `Q`,
`S` be complete complex normed spaces, `U ⊆ Q` open, `R > 0`, and `F` jointly analytic on
`U × ball 0 R` with `‖F‖ ≤ M` there. If `Φ((q, y), t)` is, for every `q ∈ U` and
`y ∈ ball 0 (R/2)`, a real-time solution of `Φ' = F(q, Φ)` on `[0, T]` (derivatives within
`[0, T]`) with `Φ((q, y), 0) = y` and `‖Φ((q, y), t)‖ ≤ 3R/4`, then for every `t ∈ [0, T]` the
map `(q, y) ↦ Φ((q, y), t)` is jointly analytic on `U × ball 0 (R/2)`. -/
def T_4_1_flow_analytic : Prop :=
  ∀ (Q S : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
    [NormedAddCommGroup S] [NormedSpace ℂ S] [CompleteSpace S]
    (U : Set Q) (F : Q × S → S) (R M T : ℝ) (Φ : (Q × S) × ℝ → S),
    IsOpen U → 0 < R →
    AnalyticOnNhd ℂ F (U ×ˢ Metric.ball (0 : S) R) →
    (∀ p ∈ U ×ˢ Metric.ball (0 : S) R, ‖F p‖ ≤ M) →
    (∀ q ∈ U, ∀ y ∈ Metric.ball (0 : S) (R / 2),
      Φ ((q, y), 0) = y ∧
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        HasDerivWithinAt (fun s => Φ ((q, y), s)) (F (q, Φ ((q, y), t)))
          (Set.Icc (0 : ℝ) T) t ∧
        ‖Φ ((q, y), t)‖ ≤ 3 * R / 4) →
    ∀ t ∈ Set.Icc (0 : ℝ) T,
      AnalyticOnNhd ℂ (fun p => Φ (p, t)) (U ×ˢ Metric.ball (0 : S) (R / 2))

end ProjectiveTwistorEinsteinGerms.Cards
