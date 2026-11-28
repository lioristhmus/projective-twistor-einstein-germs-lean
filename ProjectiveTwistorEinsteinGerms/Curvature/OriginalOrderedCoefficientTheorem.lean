module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQIntrinsicAtomicMass
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQGroupedPaperExpansion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalOrderedCoefficientTheorem

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OriginalOrderedTensorInputs NormalizedQDegreeWeight
open OriginalRecordPolynomialIdentities OriginalHorizontalHighestInsertion
open NormalizedQQuantitativePositionTransfers NormalizedQQuantitativeRankBases
open NormalizedQQuantitativeAllRanks NormalizedQPaperOperatorNorm NormalizedQIntrinsicAtomicMass
open NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds NormalizedQGroupedPaperExpansion
open OrderedSpencerLinear
open scoped BigOperators

/-- Rank zero has Q0=0 and NO admissible d>=2 indices in the paper's
order equation. Thus the positive-rank conclusion covers every nonvacuous case. -/
theorem rank_zero_no_indices {d : ℕ} (z : Fin d → RecordVariable) (hd : 2 ≤ d) :
    (∑ i, recordOrder (z i)) + 2 * d ≠ 0 + 3 := by omega

/-- Theorem B.4's coefficient conclusion for the ACTUAL recursively
ordered original Q:ONE pair of structural positive constants,ALL positive
ranks,ALL ordered typed inputs/repeated labels/independent scalars,and BOTH
physical chiralities. Each gamma is the ORIGINAL projected/stripped finite
diagram infimum;each operator norm uses ALL original full Hermitian input
unit balls and the original unit derivative direction. No representation,
rank induction,source mass or fidelity hypothesis remains. -/
theorem original_coefficient_conclusion :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
      ∀ (r d : ℕ) (z : Fin d → RecordVariable) (_hd : 2 ≤ d)
        (_hw : (∑ i, recordOrder (z i)) + 2 * d = (r + 1) + 3),
        let C := a * b ^ (d - 2) * ((r + 1 : ℕ) : ℝ) *
          ((r + 1).factorial : ℝ) / factorialWeight z
        HasOriginalFiniteCosts (fun i => leftValence (z i)) (fun i => rightValence (z i))
            (r + 4) r (positiveMap z (r + 1)) ∧
          HasOriginalFiniteCosts (fun i => leftValence (z i)) (fun i => rightValence (z i))
            r (r + 4) (negativeMap z (r + 1)) ∧
          intrinsicGamma (r + 1) (fun i => leftValence (z i)) (fun i => rightValence (z i))
            (r + 4) r (positiveMap z (r + 1)) ≤ C ∧
          operatorNorm (fun i => leftValence (z i)) (fun i => rightValence (z i))
            (r + 5) (r + 1) (positiveMap z (r + 1)) ≤ C ∧
          intrinsicGamma (r + 1) (fun i => leftValence (z i)) (fun i => rightValence (z i))
            r (r + 4) (negativeMap z (r + 1)) ≤ C ∧
          operatorNorm (fun i => leftValence (z i)) (fun i => rightValence (z i))
            (r + 1) (r + 5) (negativeMap z (r + 1)) ≤ C := by
  refine ⟨baseConstant,geometricBase,baseConstant_pos,geometricBase_pos,?_⟩
  intro r d z _hd hw
  dsimp only
  obtain ⟨hp,hgp⟩ := positive_original_intrinsic_mass z r
  obtain ⟨hn,hgn⟩ := negative_original_intrinsic_mass z r
  exact ⟨hp,hn,hgp,positive_operatorNorm_bound z r hw,hgn,negative_operatorNorm_bound z r hw⟩

/-- The same constructed ordered coefficients reconstruct the EXISTING
original QPoint polynomial field on every original complex free list,
independent Lambda,and arbitrary derivative direction. ONE finite support,
both physical output spins and zero scalar derivative are explicit.
This is algebraic original-field fidelity;it asserts no analytic flow. -/
theorem original_field_identification (r : ℕ) (U : FreeLists ℂ) (Λ : ℂ)
    (a : EuclideanSpace ℂ Index) :
    (∑ v ∈ paperSupport r, groupedCoefficient (fun i : Fin v.length => v.get i) r a
      (fun i => originalGrouped U Λ (v.get i))) = originalPointValue r U Λ a ∧
      (∀ k : Coordinates (r + 4) r,
        mixedComponent ℂ (r + 4) r k.1 k.2 (originalPointValue r U Λ a).1.1 =
          recordEvaluation U Λ (OriginalRecordPointHorizontal.QPoint (fun h => a h) r (0,k))) ∧
      (∀ k : Coordinates r (r + 4),
        mixedComponent ℂ r (r + 4) k.1 k.2 (originalPointValue r U Λ a).1.2 =
          recordEvaluation U Λ
            (OriginalRecordPointHorizontal.QPoint (fun h => a h) r (1,(k.2,k.1)))) ∧
      (originalPointValue r U Λ a).2 = 0 :=
  ⟨actual_grouped_expansion r U Λ a,originalPointValue_positive_component r U Λ a,
    originalPointValue_negative_component r U Λ a,rfl⟩

end ProjectiveTwistorEinsteinGerms.OriginalOrderedCoefficientTheorem
end
