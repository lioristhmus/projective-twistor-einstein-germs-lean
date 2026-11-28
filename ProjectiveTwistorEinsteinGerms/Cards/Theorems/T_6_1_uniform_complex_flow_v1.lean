module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Block A2-1: Uniform Complex-Time Analytic Flow of a Bounded Autonomous Vector Field

Lifts `T_4_1_uniform_analytic_flow` (real time `[0, T]`) to a jointly holomorphic complex-time flow
on `U ×ˢ Metric.ball ((0 : S), (0 : ℂ)) rFlow`, with uniform stay-inside-ball and displacement
estimates.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- For every `R > 0` and `M ≥ 0` there is a uniform radius `rFlow > 0` (`rFlow ≤ R / 2`) such that
for any complete complex normed spaces `Q, S`, open `U ⊆ Q`, and vector field `F : Q × S → S`
jointly analytic on `U ×ˢ ball 0 R` with `‖F‖ ≤ M` there, there exists a complex-time flow
`Φ : Q × (S × ℂ) → S` jointly analytic on `U ×ˢ ball ((0 : S), (0 : ℂ)) rFlow` with
`Φ (q, (x, 0)) = x`, `‖Φ (q, p)‖ ≤ 3 * R / 4`, `‖Φ (q, p) - p.1‖ ≤ M * ‖p.2‖`, and
`HasDerivAt (fun t : ℂ => Φ (q, (p.1, t))) (F (q, Φ (q, p))) p.2`. -/
def T_6_1_uniform_complex_flow_v1 : Prop :=
  ∀ (R M : ℝ), 0 < R → 0 ≤ M →
    ∃ rFlow : ℝ, 0 < rFlow ∧ rFlow ≤ R / 2 ∧
      ∀ (Q S : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] [CompleteSpace Q]
        [NormedAddCommGroup S] [NormedSpace ℂ S] [CompleteSpace S]
        (U : Set Q) (F : Q × S → S),
        IsOpen U →
        AnalyticOnNhd ℂ F (U ×ˢ Metric.ball (0 : S) R) →
        (∀ p ∈ U ×ˢ Metric.ball (0 : S) R, ‖F p‖ ≤ M) →
        ∃ Φ : Q × (S × ℂ) → S,
          AnalyticOnNhd ℂ Φ (U ×ˢ Metric.ball ((0 : S), (0 : ℂ)) rFlow) ∧
          ∀ q ∈ U,
            (∀ x ∈ Metric.ball (0 : S) rFlow, Φ (q, (x, 0)) = x) ∧
            ∀ p ∈ Metric.ball ((0 : S), (0 : ℂ)) rFlow,
              ‖Φ (q, p)‖ ≤ 3 * R / 4 ∧
              ‖Φ (q, p) - p.1‖ ≤ M * ‖p.2‖ ∧
              HasDerivAt (fun t : ℂ => Φ (q, (p.1, t))) (F (q, Φ (q, p))) p.2

end ProjectiveTwistorEinsteinGerms.Cards
