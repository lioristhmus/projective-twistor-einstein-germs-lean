module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter
open scoped Topology

/-- In local density frames with square maps given by the units a and b, there
is a holomorphic comparison germ carrying the given central lift and preserving
the two square maps. The germ is unique even among continuous comparisons. -/
def T_d_1_marked_density_frame_comparison : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (p : E)
    (a b : E → ℂ) (c : ℂ), AnalyticAt ℂ a p → AnalyticAt ℂ b p →
    b p ≠ 0 → c ≠ 0 → c ^ 2 * b p = a p →
    ∃ r : E → ℂ, AnalyticAt ℂ r p ∧ r p = c ∧
      (∀ᶠ z in 𝓝 p, r z ≠ 0 ∧ r z ^ 2 * b z = a z) ∧
      ∀ s : E → ℂ, ContinuousAt s p → s p = c →
        (∀ᶠ z in 𝓝 p, s z ^ 2 * b z = a z) → s =ᶠ[𝓝 p] r
end ProjectiveTwistorEinsteinGerms.Cards
