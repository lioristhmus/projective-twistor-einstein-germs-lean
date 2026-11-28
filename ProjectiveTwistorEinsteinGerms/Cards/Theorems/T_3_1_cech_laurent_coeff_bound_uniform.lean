module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_coeff

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Geometric bound for the Laurent-Taylor coefficients with an explicit constant. Take
`1 < s < ρ`, `0 < r`, `r s < δ`, and let `‖F‖ ≤ M` on the overlap of `(δ, ρ)`. Let
`b(k₀, k₁, h)` be the coefficient functional on the outer torus `(r, r, s)` for `h ≥ 0`
and on the inner torus `(r, r, 1/s)` for `h < 0` (fiber degree `k₀ + k₁`, `a = k₁`).
Then `‖b(k₀, k₁, h)‖ r^(k₀ + k₁) s^|h| ≤ M` for all indices. -/
def T_3_1_cech_laurent_coeff_bound_uniform : Prop :=
  ∀ (F : CechPt → ℂ) (δ ρ r s M : ℝ), 1 < s → s < ρ → 0 < r → r * s < δ →
    (∀ p ∈ cechOverlapDomain δ ρ, ‖F p‖ ≤ M) →
    ∀ (k0 k1 : ℕ) (h : ℤ),
      ‖(if 0 ≤ h then cechCoeff r s (k0 + k1) k1 h F
          else cechCoeff r s⁻¹ (k0 + k1) k1 h F)‖ * r ^ (k0 + k1) * s ^ h.natAbs ≤ M

end ProjectiveTwistorEinsteinGerms.Cards
