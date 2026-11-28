module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- An entire function `f` with `f z = z ^ n * g z⁻¹` (`z ≠ 0`) for a continuous `g` (the
chart function at infinity of a section of `𝒪(n)` on `ℙ¹`) is a polynomial of degree at most
`n`, namely its Taylor polynomial at `0`. -/
def T_holo_entire_polynomial_growth : Prop :=
  ∀ (n : ℕ) (f g : ℂ → ℂ), Differentiable ℂ f → Continuous g →
    (∀ z : ℂ, z ≠ 0 → f z = z ^ n * g z⁻¹) →
      ∀ z : ℂ, f z = ∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℂ)⁻¹ * iteratedDeriv k f 0 * z ^ k

end ProjectiveTwistorEinsteinGerms.Cards
