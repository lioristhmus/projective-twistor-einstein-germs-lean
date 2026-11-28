module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Differentiation under a circle integral, all orders: let `V ⊆ E` (finite-dimensional)
and `W ⊆ E × ℂ` be open with `V × (circle |z - c| = |R|) ⊆ W`, and let `Φ` be complex
differentiable on `W`. Then for every `n`, every `x ∈ V` and all directions `v`, the
`n`-th derivative of `y ↦ ∮_{C(c,R)} Φ(y, z) dz` at `x` in the directions `v` is the circle
integral of the `n`-th derivative of `y ↦ Φ(y, z)` at `x` in the same directions. -/
def T_holo_circle_integral_iteratedFDeriv : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (V : Set E) (W : Set (E × ℂ)) (Φ : E × ℂ → ℂ) (c : ℂ) (R : ℝ),
    IsOpen V → IsOpen W → V ×ˢ Metric.sphere c |R| ⊆ W → DifferentiableOn ℂ Φ W →
      ∀ (n : ℕ), ∀ x ∈ V, ∀ v : Fin n → E,
        iteratedFDeriv ℂ n (fun y => circleIntegral (fun z => Φ (y, z)) c R) x v =
          circleIntegral (fun z => iteratedFDeriv ℂ n (fun y => Φ (y, z)) x v) c R

end ProjectiveTwistorEinsteinGerms.Cards
