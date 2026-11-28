module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_flat_polynomials

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Euler homotopy for closed polynomial two-forms: if `ω` is a closed two-form with
homogeneous coefficients of degree `k` (`ω ∈ d5ClosedTwo k`), then `ω = dα` for
`α_b = (k + 2)⁻¹ Σ_c x^c ω_cb`. -/
def T_5_poly_closed_two_exact : Prop :=
  ∀ (k : ℕ) (ω : D5Tensor), ω ∈ d5ClosedTwo k →
    d5Ext (fun b => ((k : ℂ) + 2)⁻¹ • ∑ c, MvPolynomial.X c * ω c b) = ω

end ProjectiveTwistorEinsteinGerms.Cards
