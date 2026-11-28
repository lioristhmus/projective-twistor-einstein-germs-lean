module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_derived_dual_class
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_cohomology

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- U-04c/U-04f (manuscript 680, 692) at the level of analytic classes: (i) for every normal
array `c` of weight `-6` the derived dual class `G` is an actual weight-`2` representative on some
standard neighborhood, where its normal series converges to it; (ii) cohomologous derived dual
classes come from the same array; (iii) every weight-`2` representative is, after a common
restriction, the derived dual normal series of some normal array of weight `-6` plus an actual
coboundary. -/
def T_5_derived_dual_germ : Prop :=
  (∀ c : ℕ → ℕ → ℕ → ℂ, CechNormalArray (-6) c →
    ∃ δ ρ : ℝ, IsCechRep δ ρ (derivedDualClass c) ∧
      ∀ p ∈ cechOverlapDomain δ ρ,
        HasSum (fun n : ℕ => cechNormalTerm 2 (derivedDualArray c) n p)
          (derivedDualClass c p)) ∧
  (∀ c c' : ℕ → ℕ → ℕ → ℂ, CechNormalArray (-6) c → CechNormalArray (-6) c' →
    ∀ δ₁ ρ₁ δ₂ ρ₂ : ℝ,
      CechCohomologous 2 δ₁ ρ₁ (derivedDualClass c) δ₂ ρ₂ (derivedDualClass c') → c = c') ∧
  (∀ (δ ρ : ℝ) (F : CechPt → ℂ), IsCechRep δ ρ F →
    ∃ c : ℕ → ℕ → ℕ → ℂ, CechNormalArray (-6) c ∧
      ∃ δ' ρ' : ℝ, 0 < δ' ∧ 1 < ρ' ∧ δ' ≤ δ ∧ ρ' ≤ ρ ∧
        ∃ aN aS : CechPt → ℂ,
          DifferentiableOn ℂ aN (cechChartDomain δ' ρ') ∧
          DifferentiableOn ℂ aS (cechChartDomain δ' ρ') ∧
          ∀ p ∈ cechOverlapDomain δ' ρ',
            HasSum (fun n : ℕ => cechNormalTerm 2 (derivedDualArray c) n p)
              (F p - cechDiff 2 aN aS p))

end ProjectiveTwistorEinsteinGerms.Cards
