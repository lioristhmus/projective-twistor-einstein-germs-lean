module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_coeff

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Linearity of the coefficient functional on the torus of radii `(r, r, s)`:
it commutes with constant factors (always), and it is additive on functions whose
restriction to the torus, parametrized by `(θ₀, θ₁, θ₂) ↦ (r e^{iθ₀}, r e^{iθ₁}, s e^{iθ₂})`,
is continuous. -/
def T_3_1_cech_coeff_linear : Prop :=
  ∀ (r s : ℝ) (n a : ℕ) (h : ℤ), 0 < r → 0 < s →
    (∀ (c : ℂ) (F : CechPt → ℂ),
      cechCoeff r s n a h (fun p => c * F p) = c * cechCoeff r s n a h F) ∧
    ∀ F G : CechPt → ℂ,
      Continuous (fun θ : ℝ × ℝ × ℝ =>
        F (![circleMap 0 r θ.1, circleMap 0 r θ.2.1], circleMap 0 s θ.2.2)) →
      Continuous (fun θ : ℝ × ℝ × ℝ =>
        G (![circleMap 0 r θ.1, circleMap 0 r θ.2.1], circleMap 0 s θ.2.2)) →
      cechCoeff r s n a h (fun p => F p + G p) = cechCoeff r s n a h F + cechCoeff r s n a h G

end ProjectiveTwistorEinsteinGerms.Cards
