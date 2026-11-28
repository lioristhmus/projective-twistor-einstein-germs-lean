module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.CircleIntegral

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Cauchy formula for derivatives on a bidisc: if `f : ℂ² → ℂ` is complex differentiable on
the ball `‖w‖ < δ` (sup norm, the bidisc) and `0 < s < δ`, then for directions
`e_{v 0}, …, e_{v (N-1)}` among the two coordinate vectors, with `a` of them equal to `e₁`,
`D^N f(0)(e_{v 0}, …) = (N-a)! a! (2πi)⁻² ∮_{|w¹|=s} ∮_{|w⁰|=s}
(w⁰)^{-(N-a)-1} (w¹)^{-a-1} f(w⁰, w¹) dw⁰ dw¹`. -/
def T_holo_polydisc_cauchy_coeff : Prop :=
  ∀ (f : (Fin 2 → ℂ) → ℂ) (δ s : ℝ), DifferentiableOn ℂ f (Metric.ball 0 δ) → 0 < s → s < δ →
    ∀ (N : ℕ) (v : Fin N → Fin 2) (a : ℕ), (∑ k, (v k : ℕ)) = a →
      iteratedFDeriv ℂ N f 0 (fun k => Pi.single (v k) (1 : ℂ)) =
        (((Nat.factorial (N - a) * Nat.factorial a : ℕ)) : ℂ) *
          ((2 * Real.pi * Complex.I : ℂ)⁻¹) ^ 2 *
          circleIntegral (fun w1 : ℂ =>
            circleIntegral (fun w0 : ℂ =>
              w0 ^ (-((N - a : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * f ![w0, w1]) 0 s) 0 s

end ProjectiveTwistorEinsteinGerms.Cards
