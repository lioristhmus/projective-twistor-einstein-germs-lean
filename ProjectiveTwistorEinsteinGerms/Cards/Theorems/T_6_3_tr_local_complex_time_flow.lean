module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.LinearAlgebra.Complex.Module

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards



/-- Local form of `tr_complex_time_flow`: a field analytic at `(q₀, y₀)` has, on a polydisc
around `(q₀, y₀)` where it is analytic, a complex-time flow analytic in parameters, initial
values and time, staying within `3R/4` of `y₀`. -/
def T_6_3_tr_local_complex_time_flow : Prop :=
  ∀ {Q : Type}, ∀ {S : Type}, ∀ [NormedAddCommGroup Q], ∀ [NormedSpace ℂ Q], ∀ [CompleteSpace Q], ∀ [NormedAddCommGroup S], ∀ [NormedSpace ℂ S], ∀ [CompleteSpace S], ∀ {F : Q × S → S}, ∀ {q₀ : Q}, ∀ {y₀ : S}, (AnalyticAt ℂ F (q₀, y₀)) → ∃ R : ℝ, 0 < R ∧ ∃ ρ : ℝ, 0 < ρ ∧ ∃ X : Q × S × ℂ → S,
      AnalyticOnNhd ℂ F (Metric.ball q₀ R ×ˢ Metric.ball y₀ R) ∧
      AnalyticOnNhd ℂ X
        (Metric.ball q₀ R ×ˢ (Metric.ball y₀ (R / 2) ×ˢ Metric.ball (0 : ℂ) ρ)) ∧
      ∀ q ∈ Metric.ball q₀ R, ∀ y ∈ Metric.ball y₀ (R / 2), X (q, y, 0) = y ∧
        ∀ u ∈ Metric.ball (0 : ℂ) ρ,
          HasDerivAt (fun u' => X (q, y, u')) (F (q, X (q, y, u))) u ∧
            dist (X (q, y, u)) y₀ ≤ 3 * R / 4

end ProjectiveTwistorEinsteinGerms.Cards
