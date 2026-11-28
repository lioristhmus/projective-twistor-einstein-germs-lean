module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_cohomology
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_normal

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Theorem 3.1, analytic Cech normal form, for the original weights `m = 2` and
`m = -6`: (1) every analytic two-chart class has a normal representative with an
exponentially bounded surviving array; for each representative `F` there is one smaller
standard neighborhood `(δ', ρ')`, chosen after `F` (it may depend on `F`), on which both
removed tails (north and south) are actual holomorphic cochains; (2) the
array is unique; (3) every supported exponentially bounded array occurs. -/
def T_3_1_cech_normal_form : Prop :=
  ∀ m : ℤ, (m = 2 ∨ m = -6) →
    (∀ (δ ρ : ℝ) (F : CechPt → ℂ), IsCechRep δ ρ F →
      ∃ c : ℕ → ℕ → ℕ → ℂ, CechNormalArray m c ∧
        ∃ δ' ρ' : ℝ, 0 < δ' ∧ 1 < ρ' ∧ δ' ≤ δ ∧ ρ' ≤ ρ ∧
          ∃ aN aS : CechPt → ℂ,
            DifferentiableOn ℂ aN (cechChartDomain δ' ρ') ∧
            DifferentiableOn ℂ aS (cechChartDomain δ' ρ') ∧
            ∀ p ∈ cechOverlapDomain δ' ρ',
              HasSum (fun n : ℕ => cechNormalTerm m c n p) (F p - cechDiff m aN aS p)) ∧
    (∀ c c' : ℕ → ℕ → ℕ → ℂ, CechNormalArray m c → CechNormalArray m c' →
      ∀ δ₁ ρ₁ δ₂ ρ₂ : ℝ,
        CechCohomologous m δ₁ ρ₁ (cechNormalSeries m c) δ₂ ρ₂ (cechNormalSeries m c') →
          c = c') ∧
    (∀ c : ℕ → ℕ → ℕ → ℂ, CechNormalArray m c →
      ∃ δ ρ : ℝ, IsCechRep δ ρ (cechNormalSeries m c) ∧
        ∀ p ∈ cechOverlapDomain δ ρ,
          HasSum (fun n : ℕ => cechNormalTerm m c n p) (cechNormalSeries m c p))

end ProjectiveTwistorEinsteinGerms.Cards
