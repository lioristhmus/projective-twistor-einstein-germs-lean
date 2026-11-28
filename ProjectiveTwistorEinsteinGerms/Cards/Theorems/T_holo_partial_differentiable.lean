module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Holomorphy of directional derivatives in several complex variables: if `f` is complex
differentiable on an open subset `U` of a finite-dimensional complex normed space `E`,
then for every direction `v` the directional derivative `y ↦ fderiv ℂ f y v` is again
complex differentiable on `U`. -/
def T_holo_partial_differentiable : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (U : Set E) (f : E → ℂ) (v : E),
    IsOpen U → DifferentiableOn ℂ f U →
      DifferentiableOn ℂ (fun y => fderiv ℂ f y v) U

end ProjectiveTwistorEinsteinGerms.Cards
