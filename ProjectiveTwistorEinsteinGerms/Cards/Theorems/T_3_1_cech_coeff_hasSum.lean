module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_coeff

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The coefficient functional commutes with dominated countable sums on the torus:
if the functions `F i`, restricted to the torus of radii `(r, r, s)` and parametrized
by the three angles, are continuous, bounded by a summable family `u i`, and sum
pointwise on the torus to `G`, then their coefficients sum to the coefficient of `G`. -/
def T_3_1_cech_coeff_hasSum : Prop :=
  ∀ (ι : Type) [Countable ι] (r s : ℝ) (F : ι → CechPt → ℂ) (G : CechPt → ℂ) (u : ι → ℝ),
    0 < r → 0 < s →
    (∀ i, Continuous (fun θ : ℝ × ℝ × ℝ =>
      F i (![circleMap 0 r θ.1, circleMap 0 r θ.2.1], circleMap 0 s θ.2.2))) →
    Summable u →
    (∀ i (θ0 θ1 θ2 : ℝ),
      ‖F i (![circleMap 0 r θ0, circleMap 0 r θ1], circleMap 0 s θ2)‖ ≤ u i) →
    (∀ θ0 θ1 θ2 : ℝ,
      HasSum (fun i => F i (![circleMap 0 r θ0, circleMap 0 r θ1], circleMap 0 s θ2))
        (G (![circleMap 0 r θ0, circleMap 0 r θ1], circleMap 0 s θ2))) →
    ∀ (n a : ℕ) (h : ℤ), HasSum (fun i => cechCoeff r s n a h (F i)) (cechCoeff r s n a h G)

end ProjectiveTwistorEinsteinGerms.Cards
