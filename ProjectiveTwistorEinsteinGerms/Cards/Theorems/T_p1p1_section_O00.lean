module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Holomorphic functions on `ℙ¹ × ℙ¹` (sections of `𝒪(0, 0)` in the four standard product
charts) are constant: the four chart functions are one and the same constant. -/
def T_p1p1_section_O00 : Prop :=
  ∀ s : Bool → Bool → ℂ × ℂ → ℂ,
    (∀ i j : Bool, Differentiable ℂ (s i j)) →
    (∀ (j : Bool) (p : ℂ × ℂ), p.1 ≠ 0 → s false j p = s true j (p.1⁻¹, p.2)) →
    (∀ (i : Bool) (p : ℂ × ℂ), p.2 ≠ 0 → s i false p = s i true (p.1, p.2⁻¹)) →
      ∃ c : ℂ, ∀ (i j : Bool) (p : ℂ × ℂ), s i j p = c

end ProjectiveTwistorEinsteinGerms.Cards
