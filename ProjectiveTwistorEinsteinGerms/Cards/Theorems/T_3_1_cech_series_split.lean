module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_normal

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Splitting a Laurent-Taylor series into the normal part and the two removed tails
(weight `m`). Let `b(k₀, k₁, h)`, `(k₀, k₁, h) ∈ ℕ × ℕ × ℤ`, satisfy
`‖b(k₀, k₁, h)‖ r^(k₀ + k₁) s^|h| ≤ M` with `M ≥ 0`, `0 < r`, `1 < s`. Then there are a
supported exponentially bounded array `c` and functions `a_N`, `a_S` holomorphic on the
chart piece `(r/2, (1+s)/2)` such that, at every point `p` of the overlap of
`(r/2, (1+s)/2)` where the family `b(k₀, k₁, h) (w⁰)^k₀ (w¹)^k₁ ζ^h` sums to some `G`,
the normal series of `c` sums to `G - (ζ^m a_S(w/ζ, 1/ζ) - a_N(w, ζ))`. -/
def T_3_1_cech_series_split : Prop :=
  ∀ (m : ℤ) (b : ℕ → ℕ → ℤ → ℂ) (M r s : ℝ), 0 ≤ M → 0 < r → 1 < s →
    (∀ (k0 k1 : ℕ) (h : ℤ), ‖b k0 k1 h‖ * r ^ (k0 + k1) * s ^ h.natAbs ≤ M) →
    ∃ c : ℕ → ℕ → ℕ → ℂ, CechNormalArray m c ∧
      ∃ aN aS : CechPt → ℂ,
        DifferentiableOn ℂ aN (cechChartDomain (r / 2) ((1 + s) / 2)) ∧
        DifferentiableOn ℂ aS (cechChartDomain (r / 2) ((1 + s) / 2)) ∧
        ∀ p ∈ cechOverlapDomain (r / 2) ((1 + s) / 2), ∀ G : ℂ,
          HasSum (fun i : ℕ × ℕ × ℤ =>
              b i.1 i.2.1 i.2.2 * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2)) G →
            HasSum (fun n : ℕ => cechNormalTerm m c n p) (G - cechDiff m aN aS p)

end ProjectiveTwistorEinsteinGerms.Cards
