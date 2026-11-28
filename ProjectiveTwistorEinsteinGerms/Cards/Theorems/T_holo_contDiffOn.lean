module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Holomorphic functions of several complex variables are infinitely differentiable: if `f`
is complex differentiable on an open subset `U` of a finite-dimensional complex normed space,
then `f` is `n` times continuously complex differentiable on `U` for every finite `n`. -/
def T_holo_contDiffOn : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (U : Set E) (f : E → ℂ),
    IsOpen U → DifferentiableOn ℂ f U → ∀ n : ℕ, ContDiffOn ℂ n f U

end ProjectiveTwistorEinsteinGerms.Cards
