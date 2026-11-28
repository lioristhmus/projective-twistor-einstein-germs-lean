module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import Mathlib.Analysis.Calculus.FDeriv.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Amplitude Filter Set
open scoped Topology

/-- Internal auxiliary card (§6.3). All retained amplitude coefficients continue to agree on the original
common time disc. It suffices that the actual time slices are uniformly
bounded and holomorphic there and jointly analytic at launch. -/
def T_6_3_actual_buffered_time_jet_eq_of_launch_germ : Prop :=
  ∀ (N : ℕ) (F G : ℂ × ℂ → ℂ) {T M₁ M₂ : ℝ},
    (AnalyticAt ℂ F (0, 0)) →
    (AnalyticAt ℂ G (0, 0)) →
    (∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableOn ℂ (fun t => F (ε, t)) (Metric.ball (0 : ℂ) T) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) T, ‖F (ε, t)‖ ≤ M₁) →
    (∀ᶠ ε in 𝓝 (0 : ℂ),
      DifferentiableOn ℂ (fun t => G (ε, t)) (Metric.ball (0 : ℂ) T) ∧
      ∀ t ∈ Metric.ball (0 : ℂ) T, ‖G (ε, t)‖ ≤ M₂) →
    ((fun t => jetTrunc N (fun ε => F (ε, t))) =ᶠ[𝓝 (0 : ℂ)]
      (fun t => jetTrunc N (fun ε => G (ε, t)))) →
    (Set.EqOn (fun t => jetTrunc N (fun ε => F (ε, t)))
    (fun t => jetTrunc N (fun ε => G (ε, t))) (Metric.ball (0 : ℂ) T))

end ProjectiveTwistorEinsteinGerms.Cards
