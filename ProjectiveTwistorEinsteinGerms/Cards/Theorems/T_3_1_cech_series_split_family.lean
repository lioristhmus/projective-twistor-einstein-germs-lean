module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_family

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Parametrized splitting of a Laurent-Taylor series into its normal part and two tails.
Let `T ⊆ ℂ^k` be open, `0 ≤ M`, `0 < r`, `1 < s`, and let `b t (k₀, k₁, h)`
(`(k₀, k₁, h) ∈ ℕ × ℕ × ℤ`) be coefficients, each holomorphic in `t` on `T`, with the
uniform geometric bound `‖b t (k₀, k₁, h)‖ r^(k₀ + k₁) s^|h| ≤ M` for `t ∈ T`. Then there
are a holomorphic family `c` of supported arrays with one exponential bound and functions
`a_N, a_S` jointly holomorphic and bounded on `T × (chart piece of (r/2, (1+s)/2))` such
that, for `t ∈ T` and `p` in the overlap of `(r/2, (1+s)/2)`, whenever the family
`b t (k₀, k₁, h) (w⁰)^k₀ (w¹)^k₁ ζ^h` sums to `G`, the normal series of `c t` sums to
`G - (ζ^m a_S t (w/ζ, 1/ζ) - a_N t (w, ζ))`. -/
def T_3_1_cech_series_split_family : Prop :=
  ∀ (m : ℤ) (k : ℕ) (T : Set (Fin k → ℂ)) (b : (Fin k → ℂ) → ℕ → ℕ → ℤ → ℂ) (M r s : ℝ),
    IsOpen T → 0 ≤ M → 0 < r → 1 < s →
    (∀ (k0 k1 : ℕ) (h : ℤ), DifferentiableOn ℂ (fun t => b t k0 k1 h) T) →
    (∀ t ∈ T, ∀ (k0 k1 : ℕ) (h : ℤ), ‖b t k0 k1 h‖ * r ^ (k0 + k1) * s ^ h.natAbs ≤ M) →
    ∃ (c : (Fin k → ℂ) → ℕ → ℕ → ℕ → ℂ) (aN aS : (Fin k → ℂ) → CechPt → ℂ),
      IsCechHoloArrayFamily m k T c ∧
      DifferentiableOn ℂ (fun q : (Fin k → ℂ) × CechPt => aN q.1 q.2)
        (T ×ˢ cechChartDomain (r / 2) ((1 + s) / 2)) ∧
      DifferentiableOn ℂ (fun q : (Fin k → ℂ) × CechPt => aS q.1 q.2)
        (T ×ˢ cechChartDomain (r / 2) ((1 + s) / 2)) ∧
      (∃ K : ℝ, ∀ t ∈ T, ∀ p ∈ cechChartDomain (r / 2) ((1 + s) / 2),
        ‖aN t p‖ ≤ K ∧ ‖aS t p‖ ≤ K) ∧
      ∀ t ∈ T, ∀ p ∈ cechOverlapDomain (r / 2) ((1 + s) / 2), ∀ G : ℂ,
        HasSum (fun i : ℕ × ℕ × ℤ =>
            b t i.1 i.2.1 i.2.2 * (p.1 0 ^ i.1 * p.1 1 ^ i.2.1 * p.2 ^ i.2.2)) G →
          HasSum (fun n : ℕ => cechNormalTerm m (c t) n p) (G - cechDiff m (aN t) (aS t) p)

end ProjectiveTwistorEinsteinGerms.Cards
