module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- A flat Killing field on an open ball is fixed by its value and first
derivative at the marked origin. This form uses only first derivatives. -/
def T_9_7_marked_flat_killing_zero_v1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    (B : E →L[ℂ] E →L[ℂ] ℂ) (V : E → E) (r : ℝ),
    0 < r →
    (∀ u v : E, B u v = B v u) →
    (∀ u : E, (∀ v : E, B u v = 0) → u = 0) →
    (∀ x ∈ Metric.ball (0 : E) r, DifferentiableAt ℂ V x) →
    (∀ x ∈ Metric.ball (0 : E) r, ∀ u v : E,
      B (fderiv ℂ V x u) v + B u (fderiv ℂ V x v) = 0) →
    V 0 = 0 → fderiv ℂ V 0 = 0 →
    ∀ x ∈ Metric.ball (0 : E) r, V x = 0

end ProjectiveTwistorEinsteinGerms.Cards

end
