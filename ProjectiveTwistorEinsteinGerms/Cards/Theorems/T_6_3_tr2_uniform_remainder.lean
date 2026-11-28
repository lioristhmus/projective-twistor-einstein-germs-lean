module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_amplitude_taylor
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter Set
open scoped Topology

/-- Statement of `tr2_uniform_remainder`. -/
def T_6_3_tr2_uniform_remainder : Prop :=
  ∀ {Z : Type}, ∀ {S : Type}, ∀ [NormedAddCommGroup Z], ∀ [NormedSpace ℂ Z], ∀ [NormedAddCommGroup S], ∀ [NormedSpace ℂ S], ∀ [CompleteSpace S], ∀ (N : ℕ), ∀ (F : ℂ × Z → S), ∀ (u₀ : Z), (AnalyticAt ℂ F (0, u₀)) → (∀ᶠ u in 𝓝 u₀, ∀ k ≤ N, ampTaylorCoeff (fun ε => F (ε, u)) k = 0) → ∃ (r C : ℝ), 0 < r ∧ 0 ≤ C ∧
      ∀ ε ∈ Metric.ball (0 : ℂ) r, ∀ u ∈ Metric.ball u₀ r,
        ‖F (ε, u)‖ ≤ C * ‖ε‖ ^ (N + 1)

end ProjectiveTwistorEinsteinGerms.Cards
