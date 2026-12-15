module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- For maps between normed spaces with complete target, a norming set
of scalar observations suffices to check analyticity on a common ball,
provided these observations are uniformly bounded there. In H.3 the
observations are all components of all point evaluations. -/
def T_h_3_norming_analytic_v4 : Prop :=
  ∀ {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {J : Type} (B : J → F →L[ℂ] ℂ),
    (∀ y : F, ∀ c : ℝ, 0 ≤ c → (∀ j, ‖B j y‖ ≤ c) → ‖y‖ ≤ c) →
    ∀ (f : E → F) (R M : ℝ), 0 < R → 0 ≤ M →
      (∀ j, AnalyticOnNhd ℂ (B j ∘ f) (Metric.ball 0 R)) →
      (∀ j x, x ∈ Metric.ball 0 R → ‖B j (f x)‖ ≤ M) → AnalyticAt ℂ f 0

end ProjectiveTwistorEinsteinGerms.Cards
