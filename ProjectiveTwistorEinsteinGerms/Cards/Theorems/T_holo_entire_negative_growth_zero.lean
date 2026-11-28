module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- An entire function `f` with `f z = z ^ n * g z⁻¹` (`z ≠ 0`) for a continuous `g` and a
negative integer `n` vanishes identically (`H⁰(ℙ¹, 𝒪(n)) = 0` for `n < 0`). -/
def T_holo_entire_negative_growth_zero : Prop :=
  ∀ (n : ℤ) (f g : ℂ → ℂ), n < 0 → Differentiable ℂ f → Continuous g →
    (∀ z : ℂ, z ≠ 0 → f z = z ^ n * g z⁻¹) → ∀ z : ℂ, f z = 0

end ProjectiveTwistorEinsteinGerms.Cards
