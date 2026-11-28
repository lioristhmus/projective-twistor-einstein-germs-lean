module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_cohomology
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_residue_records

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Theorem 3.1 (analytic classes and free lists). The original analytic classes of
weight `2` (resp. `-6`) correspond to complete lists `U_r⁺ ∈ W_r⁺` (resp. `U_r⁻ ∈ W_r⁻`),
`r ≥ 0`, with `‖U_r‖_ev ≤ C r! R₀^{-r}` for some `C, R₀ > 0`, through the encoder
`F₂[U⁺]` (resp. `F₋₆[U⁻]`). For each chirality:
(1) every class (representative `F` on the overlap of a standard neighborhood) is the
class of the encoder of a factorially bounded list: for each `F` there is one smaller
standard neighborhood, chosen after `F`, on which actual holomorphic north and south chart
functions exist and the encoder series converges to `F - (ζ^m a_S(w/ζ, 1/ζ) - a_N(w, ζ))`;
(2) two factorially bounded lists whose encoders define the same class are equal;
(3) the encoder of every factorially bounded list converges on the overlap of some
standard neighborhood and is holomorphic there.
The two chiralities are independent. Contour fields and record identification are not
part of this card. -/
def T_3_1_residue_correspondence : Prop :=
  ((∀ (δ ρ : ℝ) (F : CechPt → ℂ), IsCechRep δ ρ F →
      ∃ U : (r : ℕ) → Spinor.FreePlus ℂ r, ResidueFactorialPlus U ∧
        ∃ δ' ρ' : ℝ, 0 < δ' ∧ 1 < ρ' ∧ δ' ≤ δ ∧ ρ' ≤ ρ ∧
          ∃ aN aS : CechPt → ℂ,
            DifferentiableOn ℂ aN (cechChartDomain δ' ρ') ∧
            DifferentiableOn ℂ aS (cechChartDomain δ' ρ') ∧
            ∀ p ∈ cechOverlapDomain δ' ρ',
              HasSum (fun n : ℕ => cechNormalTerm 2 (residuePlusArray U) n p)
                (F p - cechDiff 2 aN aS p)) ∧
    (∀ U U' : (r : ℕ) → Spinor.FreePlus ℂ r,
      ResidueFactorialPlus U → ResidueFactorialPlus U' →
      ∀ δ₁ ρ₁ δ₂ ρ₂ : ℝ,
        CechCohomologous 2 δ₁ ρ₁ (residueEncoderPlus U) δ₂ ρ₂ (residueEncoderPlus U') →
          U = U') ∧
    (∀ U : (r : ℕ) → Spinor.FreePlus ℂ r, ResidueFactorialPlus U →
      ∃ δ ρ : ℝ, IsCechRep δ ρ (residueEncoderPlus U) ∧
        ∀ p ∈ cechOverlapDomain δ ρ,
          HasSum (fun n : ℕ => cechNormalTerm 2 (residuePlusArray U) n p)
            (residueEncoderPlus U p))) ∧
  ((∀ (δ ρ : ℝ) (F : CechPt → ℂ), IsCechRep δ ρ F →
      ∃ U : (r : ℕ) → Spinor.FreeMinus ℂ r, ResidueFactorialMinus U ∧
        ∃ δ' ρ' : ℝ, 0 < δ' ∧ 1 < ρ' ∧ δ' ≤ δ ∧ ρ' ≤ ρ ∧
          ∃ aN aS : CechPt → ℂ,
            DifferentiableOn ℂ aN (cechChartDomain δ' ρ') ∧
            DifferentiableOn ℂ aS (cechChartDomain δ' ρ') ∧
            ∀ p ∈ cechOverlapDomain δ' ρ',
              HasSum (fun n : ℕ => cechNormalTerm (-6) (residueMinusArray U) n p)
                (F p - cechDiff (-6) aN aS p)) ∧
    (∀ U U' : (r : ℕ) → Spinor.FreeMinus ℂ r,
      ResidueFactorialMinus U → ResidueFactorialMinus U' →
      ∀ δ₁ ρ₁ δ₂ ρ₂ : ℝ,
        CechCohomologous (-6) δ₁ ρ₁ (residueEncoderMinus U) δ₂ ρ₂ (residueEncoderMinus U') →
          U = U') ∧
    (∀ U : (r : ℕ) → Spinor.FreeMinus ℂ r, ResidueFactorialMinus U →
      ∃ δ ρ : ℝ, IsCechRep δ ρ (residueEncoderMinus U) ∧
        ∀ p ∈ cechOverlapDomain δ ρ,
          HasSum (fun n : ℕ => cechNormalTerm (-6) (residueMinusArray U) n p)
            (residueEncoderMinus U p)))

end ProjectiveTwistorEinsteinGerms.Cards
