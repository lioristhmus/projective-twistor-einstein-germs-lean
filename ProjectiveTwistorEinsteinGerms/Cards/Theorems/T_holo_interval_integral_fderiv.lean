module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Holomorphic dependence of a real interval integral on a parameter in a
finite-dimensional complex normed space `E`, with differentiation under the integral sign:
let `U ⊆ E` be open, `a ≤ b`, and `Φ : E → ℝ → ℂ`. If `(x, s) ↦ Φ x s` is continuous on
`U × [a, b]` and `x ↦ Φ x s` is complex differentiable on `U` for every `s ∈ [a, b]`, then
`x ↦ ∫_a^b Φ x s ds` is complex differentiable on `U`, and at every `x ∈ U` and in every
direction `v` its derivative is `∫_a^b (fderiv (Φ · s) x v) ds`. -/
def T_holo_interval_integral_fderiv : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (U : Set E) (Φ : E → ℝ → ℂ) (a b : ℝ),
    IsOpen U → a ≤ b →
    ContinuousOn (fun p : E × ℝ => Φ p.1 p.2) (U ×ˢ Set.Icc a b) →
    (∀ s ∈ Set.Icc a b, DifferentiableOn ℂ (fun x => Φ x s) U) →
      DifferentiableOn ℂ (fun x => ∫ s in a..b, Φ x s) U ∧
        ∀ x ∈ U, ∀ v : E,
          fderiv ℂ (fun y => ∫ s in a..b, Φ y s) x v =
            ∫ s in a..b, fderiv ℂ (fun y => Φ y s) x v

end ProjectiveTwistorEinsteinGerms.Cards
