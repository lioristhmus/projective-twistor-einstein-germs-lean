module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_chart
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Taylor-Laurent coefficient functional by iterated circle integrals

For radii `r` (both fiber variables) and `s` (the variable `ζ`), the coefficient of
`(w⁰)^(n-a) (w¹)^a ζ^h` is
`(2πi)^(-3) ∮_{|ζ|=s} ∮_{|w¹|=r} ∮_{|w⁰|=r}
  (w⁰)^(-(n-a)-1) (w¹)^(-a-1) ζ^(-h-1) F(w, ζ)`.
All circles are counterclockwise and centered at zero.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The coefficient of `(w⁰)^(n-a) (w¹)^a ζ^h` extracted on the torus of radii `(r, r, s)`. -/
def cechCoeff (r s : ℝ) (n a : ℕ) (h : ℤ) (F : CechPt → ℂ) : ℂ :=
  ((2 * Real.pi * Complex.I : ℂ)⁻¹) ^ 3 *
    circleIntegral (fun z : ℂ =>
      circleIntegral (fun w1 : ℂ =>
        circleIntegral (fun w0 : ℂ =>
          w0 ^ (-((n - a : ℕ) : ℤ) - 1) * w1 ^ (-(a : ℤ) - 1) * z ^ (-h - 1) *
            F (![w0, w1], z)) 0 r) 0 r) 0 s

end ProjectiveTwistorEinsteinGerms.Cards
