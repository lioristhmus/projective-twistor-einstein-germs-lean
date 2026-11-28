module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Holomorphic functions of several complex variables are analytic: if `f` is complex
differentiable on an open subset `U` of a finite-dimensional complex normed space `E`, then
`f` has a convergent power series expansion around every point of `U`. -/
def T_holo_osgood : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (U : Set E) (f : E → ℂ),
    IsOpen U → DifferentiableOn ℂ f U → AnalyticOnNhd ℂ f U

end ProjectiveTwistorEinsteinGerms.Cards
