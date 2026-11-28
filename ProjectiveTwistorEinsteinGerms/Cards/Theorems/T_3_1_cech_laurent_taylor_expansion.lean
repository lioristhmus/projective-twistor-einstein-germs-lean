module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_coeff

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Laurent-Taylor expansion on a polydisc-times-annulus. Let `F` be holomorphic on the
overlap of `(δ, ρ)` and take `1 < s < ρ`, `0 < r`, `r s < δ` (so the closed region
`|w⁰|, |w¹| ≤ r`, `1/s ≤ |ζ| ≤ s` lies in the overlap). At every point with
`‖w‖ < r` and `1/s < |ζ| < s`, the family over `(k₀, k₁, h) ∈ ℕ × ℕ × ℤ` of
`b(k₀, k₁, h) (w⁰)^k₀ (w¹)^k₁ ζ^h` sums to `F(w, ζ)`, where `b` is the coefficient
functional on the outer torus `(r, r, s)` for `h ≥ 0` and on the inner torus
`(r, r, 1/s)` for `h < 0` (fiber degree `n = k₀ + k₁`, `a = k₁`). -/
def T_3_1_cech_laurent_taylor_expansion : Prop :=
  ∀ (F : CechPt → ℂ) (δ ρ r s : ℝ), 1 < s → s < ρ → 0 < r → r * s < δ →
    DifferentiableOn ℂ F (cechOverlapDomain δ ρ) →
    ∀ p : CechPt, ‖p.1‖ < r → s⁻¹ < ‖p.2‖ → ‖p.2‖ < s →
      HasSum (fun i : ℕ × ℕ × ℤ =>
          (if 0 ≤ i.2.2 then cechCoeff r s (i.1 + i.2.1) i.2.1 i.2.2 F
            else cechCoeff r s⁻¹ (i.1 + i.2.1) i.2.1 i.2.2 F) *
          (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2))
        (F p)

end ProjectiveTwistorEinsteinGerms.Cards
