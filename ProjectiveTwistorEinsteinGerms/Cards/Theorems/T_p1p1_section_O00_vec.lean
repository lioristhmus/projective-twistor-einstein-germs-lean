module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Vector-valued version: a map `ℙ¹ × ℙ¹ → ℂ^r` given in the four standard product charts
(a section of `𝒪^r`) is constant. -/
def T_p1p1_section_O00_vec : Prop :=
  ∀ (r : ℕ) (s : Bool → Bool → ℂ × ℂ → (Fin r → ℂ)),
    (∀ i j : Bool, Differentiable ℂ (s i j)) →
    (∀ (j : Bool) (p : ℂ × ℂ), p.1 ≠ 0 → s false j p = s true j (p.1⁻¹, p.2)) →
    (∀ (i : Bool) (p : ℂ × ℂ), p.2 ≠ 0 → s i false p = s i true (p.1, p.2⁻¹)) →
      ∃ c : Fin r → ℂ, ∀ (i j : Bool) (p : ℂ × ℂ), s i j p = c

end ProjectiveTwistorEinsteinGerms.Cards
