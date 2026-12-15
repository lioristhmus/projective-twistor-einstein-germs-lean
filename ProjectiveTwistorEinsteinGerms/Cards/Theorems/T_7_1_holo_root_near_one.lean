module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic

/-!
# Local holomorphic `n`-th root near `1`

For every positive natural number `n ≥ 1` and tolerance `ε > 0`, constructs an open ball
`Metric.ball (1 : ℂ) δ` and a holomorphic function `rt : ℂ → ℂ` on `Metric.ball 1 δ` with
`rt 1 = 1`, `rt w ^ n = w`, and `‖rt w - 1‖ < ε`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Local holomorphic `n`-th root near `1` (`n ≥ 1`) with arbitrary `‖rt w - 1‖ < ε`. -/
def T_7_1_holo_root_near_one : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (ε : ℝ), 0 < ε →
    ∃ (δ : ℝ) (rt : ℂ → ℂ), 0 < δ ∧ δ ≤ ε ∧
      rt 1 = 1 ∧
      AnalyticOnNhd ℂ rt (Metric.ball (1 : ℂ) δ) ∧
      (∀ w ∈ Metric.ball (1 : ℂ) δ, rt w ^ n = w ∧ ‖rt w - 1‖ < ε)

end ProjectiveTwistorEinsteinGerms.Cards
