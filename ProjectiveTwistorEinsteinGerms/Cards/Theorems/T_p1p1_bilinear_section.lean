module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Conversely, every bilinear form gives a section of `𝒪(1, 1)` on `ℙ¹ × ℙ¹` in the four
standard product charts (so the section space is four-dimensional). -/
def T_p1p1_bilinear_section : Prop :=
  ∀ (α β γ δ : ℂ) (s : Bool → Bool → ℂ × ℂ → ℂ),
    (∀ p : ℂ × ℂ,
      s false false p = α + β * p.1 + γ * p.2 + δ * (p.1 * p.2) ∧
      s true false p = β + α * p.1 + δ * p.2 + γ * (p.1 * p.2) ∧
      s false true p = γ + δ * p.1 + α * p.2 + β * (p.1 * p.2) ∧
      s true true p = δ + γ * p.1 + β * p.2 + α * (p.1 * p.2)) →
    (∀ i j : Bool, Differentiable ℂ (s i j)) ∧
    (∀ (j : Bool) (p : ℂ × ℂ), p.1 ≠ 0 → s false j p = p.1 * s true j (p.1⁻¹, p.2)) ∧
    (∀ (i : Bool) (p : ℂ × ℂ), p.2 ≠ 0 → s i false p = p.2 * s i true (p.1, p.2⁻¹))

end ProjectiveTwistorEinsteinGerms.Cards
