module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_coeff

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Iterated Cauchy formula on a polydisc times an annulus, written with the coefficient
functional. Let `F` be holomorphic on the overlap of `(δ, ρ)`, `1 < s < ρ`, `0 < r`,
`r s < δ`, and `p = (x, ζ)` with `‖x‖ < r`, `1/s < |ζ| < s`. Then `F(p)` is the sum of the
`(0, 0, 0)`-coefficient on the outer torus `(r, r, s)` of
`(1 - x⁰/w⁰)⁻¹ (1 - x¹/w¹)⁻¹ (1 - ζ/z)⁻¹ F(w, z)` and the `(0, 0, -1)`-coefficient on the
inner torus `(r, r, 1/s)` of `(1 - x⁰/w⁰)⁻¹ (1 - x¹/w¹)⁻¹ (ζ - z)⁻¹ F(w, z)`. -/
def T_3_1_cech_iterated_cauchy : Prop :=
  ∀ (F : CechPt → ℂ) (δ ρ r s : ℝ), 1 < s → s < ρ → 0 < r → r * s < δ →
    DifferentiableOn ℂ F (cechOverlapDomain δ ρ) →
    ∀ p : CechPt, ‖p.1‖ < r → s⁻¹ < ‖p.2‖ → ‖p.2‖ < s →
      cechCoeff r s 0 0 0 (fun q : CechPt =>
          (1 - p.1 0 / q.1 0)⁻¹ * ((1 - p.1 1 / q.1 1)⁻¹ * ((1 - p.2 / q.2)⁻¹ * F q))) +
        cechCoeff r s⁻¹ 0 0 (-1) (fun q : CechPt =>
          (1 - p.1 0 / q.1 0)⁻¹ * ((1 - p.1 1 / q.1 1)⁻¹ * ((p.2 - q.2)⁻¹ * F q))) = F p

end ProjectiveTwistorEinsteinGerms.Cards
