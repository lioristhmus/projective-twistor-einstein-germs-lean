module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalOrderedCoefficientTheorem

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalQValenceBudget OriginalOrderedTensorInputs NormalizedQDegreeWeight
open OriginalRecordPolynomialIdentities OriginalHorizontalHighestInsertion
open NormalizedQQuantitativePositionTransfers NormalizedQQuantitativeRankBases
open NormalizedQQuantitativeAllRanks NormalizedQPaperOperatorNorm NormalizedQIntrinsicAtomicMass
open NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds NormalizedQGroupedPaperExpansion
open OrderedSpencerLinear
open scoped BigOperators

def T_b_4_ordered_coefficient_bounds : Prop :=
  (∀ (d : ℕ) (z : Fin d → RecordVariable), 2 ≤ d →
    (∑ i, NormalizedQDegreeWeight.recordOrder (z i)) + 2 * d ≠ 0 + 3) ∧
  (∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    ∀ (r d : ℕ) (z : Fin d → RecordVariable), 2 ≤ d →
      (∑ i, NormalizedQDegreeWeight.recordOrder (z i)) + 2 * d = (r + 1) + 3 →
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
          (r + 1) (r + 5) (negativeMap z (r + 1)) ≤ C) ∧
  (∀ (r : ℕ) (U : FreeLists ℂ) (Λ : ℂ) (a : EuclideanSpace ℂ Index),
    (∑ v ∈ paperSupport r, groupedCoefficient (fun i : Fin v.length => v.get i) r a
      (fun i => originalGrouped U Λ (v.get i))) = originalPointValue r U Λ a ∧
      (∀ k : Coordinates (r + 4) r,
        mixedComponent ℂ (r + 4) r k.1 k.2 (originalPointValue r U Λ a).1.1 =
          recordEvaluation U Λ (OriginalRecordPointHorizontal.QPoint (fun h => a h) r (0, k))) ∧
      (∀ k : Coordinates r (r + 4),
        mixedComponent ℂ r (r + 4) k.1 k.2 (originalPointValue r U Λ a).1.2 =
          recordEvaluation U Λ
            (OriginalRecordPointHorizontal.QPoint (fun h => a h) r (1, (k.2, k.1)))) ∧
      (originalPointValue r U Λ a).2 = 0)

end ProjectiveTwistorEinsteinGerms.Cards
