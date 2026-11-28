module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_cohomology
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_normal

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Existence of the normal representative (every weight `m`), with a restriction that
depends only on the neighborhood: for every standard neighborhood `(δ, ρ)` there is
one smaller standard neighborhood `(δ', ρ')` such that every function `F`
holomorphic on the overlap of `(δ, ρ)` has a supported exponentially bounded array
`c` and actual holomorphic north and south chart functions on `(δ', ρ')` for which
the normal series converges on the overlap of `(δ', ρ')` to
`F - (ζ^m a_S(w/ζ, 1/ζ) - a_N(w, ζ))`. -/
def T_3_1_cech_normal_exists : Prop :=
  ∀ m : ℤ, ∀ δ ρ : ℝ, 0 < δ → 1 < ρ →
    ∃ δ' ρ' : ℝ, 0 < δ' ∧ 1 < ρ' ∧ δ' ≤ δ ∧ ρ' ≤ ρ ∧
      ∀ F : CechPt → ℂ, DifferentiableOn ℂ F (cechOverlapDomain δ ρ) →
        ∃ c : ℕ → ℕ → ℕ → ℂ, CechNormalArray m c ∧
          ∃ aN aS : CechPt → ℂ,
            DifferentiableOn ℂ aN (cechChartDomain δ' ρ') ∧
            DifferentiableOn ℂ aS (cechChartDomain δ' ρ') ∧
            ∀ p ∈ cechOverlapDomain δ' ρ',
              HasSum (fun n : ℕ => cechNormalTerm m c n p) (F p - cechDiff m aN aS p)

end ProjectiveTwistorEinsteinGerms.Cards
