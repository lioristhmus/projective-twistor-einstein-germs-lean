module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

/-- Internal auxiliary card (§6.3). Local joint analyticity bounds the first omitted amplitude term uniformly
on one state neighborhood. The coefficient vanishing is pointwise in state,
and the bound uses a single Cauchy circle for the entire neighborhood. -/
def T_6_3_analytic_ode_field_uniform_remainder : Prop :=
  ∀ {S : Type} [NormedAddCommGroup S] [NormedSpace ℂ S] [CompleteSpace S] (N : ℕ) (F : ℂ × S → S) (u₀ : S),
    (AnalyticAt ℂ F (0, u₀)) →
    (∀ᶠ u in 𝓝 u₀, ∀ k ≤ N, ampTaylorCoeff (fun ε => F (ε, u)) k = 0) →
    (∃ (r C : ℝ), 0 < r ∧ 0 ≤ C ∧
    ∀ ε ∈ Metric.ball (0 : ℂ) r, ∀ u ∈ Metric.ball u₀ r,
      ‖F (ε, u)‖ ≤ C * ‖ε‖ ^ (N + 1))

end ProjectiveTwistorEinsteinGerms.Cards
