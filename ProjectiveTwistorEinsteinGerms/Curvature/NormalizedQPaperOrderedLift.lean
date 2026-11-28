module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedSpencerFidelity
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedSpencerCoefficientCore
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalAllTypePositions
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalHQPositionList

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.NormalizedQPaperOrderedLift

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OriginalQValenceBudget OriginalOrderedTensorInputs OriginalOrderedCoefficient
open OriginalOrderedTypePartition OriginalAllTypePositions OrderedSpencerLinear
open OriginalRecordPolynomialIdentities OriginalHQPositionList
open OriginalRecordHorizontalBracket OriginalCurvatureRecordAction OriginalHorizontalQRecursion
open OrderedCandidateWords OriginalHorizontalHighestInsertion
open NormalizedSpencerCoefficientRecurrence
open scoped BigOperators

/-- The actual positive next-rank LIST, before any commutative collection.
Every outer term, original position, ordered inner term, coefficient, sign
and full-slot curvature term is retained by the original Spencer map. -/
theorem positive_recursive_positions (r : ℕ) (a : Index)
    (k : Coordinates (r + 4 + 1) (r + 1)) :
    NormalizedSpencerCore.recursiveWord a (r + 1) (0, k) =
      typedPositionExpansion (r + 4) r
        (fun s => NormalizedSpencerCore.generator (NormalizedSpencerCore.stage r) s.2.1)
        (fun s => NormalizedSpencerCore.recursiveWord s.1 r (0, s.2.2))
        (fun s => NormalizedKWords.KWord s.1 s.2.1 r (0, s.2.2)) (a, k) := by
  simp only [NormalizedSpencerCore.recursiveWord, NormalizedSpencerCore.stage,
    dite_true, NormalizedSpencerCore.step, ite_true]
  exact spencerWords_source_positions (r + 4) r _ _ _ (a, k)

/-- Negative physical spin degrees and component-count swap are unchanged.
This is a literal LIST equality, not merely equality after evaluation. -/
theorem negative_recursive_positions (r : ℕ) (a : Index)
    (k : Coordinates (r + 1) (r + 4 + 1)) :
    NormalizedSpencerCore.recursiveWord a (r + 1) (1, (k.2, k.1)) =
      typedPositionExpansion r (r + 4)
        (fun s => NormalizedSpencerCore.generator (NormalizedSpencerCore.stage r) s.2.1)
        (fun s => NormalizedSpencerCore.recursiveWord s.1 r (1, (s.2.2.2, s.2.2.1)))
        (fun s => NormalizedKWords.KWord s.1 s.2.1 r (1, (s.2.2.2, s.2.2.1)))
        (a, k) := by
  simp only [NormalizedSpencerCore.recursiveWord, NormalizedSpencerCore.stage,
    dite_true, NormalizedSpencerCore.step, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  exact spencerWords_source_positions r (r + 4) _ _ _ (a, k)

/-- At each actual curvature source the first position is a curvature
factor of order zero and the second is the original target of order r.
The positions remain distinct even when their variable labels coincide. -/
theorem curvature_original_placement (a b : Index) (r : ℕ) (q : ProjectionRow r) :
    NormalizedKWords.Placement r q.1 (NormalizedKWords.KWord a b r q) ∧
      aggregate (NormalizedKWords.KWord a b r q) =
        VRecordCoefficient (raisedPolynomialCurvature a b) (originalRecordVariable r q) :=
  ⟨NormalizedKWords.KWord_placement a b r q, NormalizedKWords.aggregate_KWord a b r q⟩

private theorem evaluation_sum (f : RecordVariable → ℂ) (P : RecordWords) :
    evaluate f P = (P.map (fun t => t.1 * wordValue f t.2)).sum := by
  induction P with
  | nil => rfl
  | cons t P ih => simp only [evaluate, smul_eq_mul, List.map_cons, List.sum_cons, ih]

/-- Exhaustive reconstruction from ALL original ordered type fibres.
There is no factorial division, input symmetrization, missing type,
noncancellation assumption, or equality with a different ordered lift. -/
theorem coefficient_reconstruction (n m : ℕ)
    (P : Coordinates n m → RecordWords) (U : FreeLists ℂ) (Λ : ℂ)
    (k : Coordinates n m) :
    (∑ v ∈ typeSupport (P k), mixedComponent ℂ n m k.1 k.2
      (orderedCoefficient (representativeWord v) n m P
        (fun i => originalInput U Λ (representativeWord v i)))) =
      evaluate (recordAssignment U Λ) (P k) := by
  classical
  simp_rw [orderedCoefficient_typedPart_component, representativeWord_types]
  simp_rw [evaluation_sum]
  exact sum_typedParts (P k) (fun t => t.1 * wordValue (recordAssignment U Λ) t.2)

/-- Every rank and every original free-list input/independent scalar:
the actual typed positive coefficients reconstruct ORIGINAL QRecord.
The ordered recursion is fixed before this diagonal reconstruction. -/
theorem positive_original_Q_reconstruction (r : ℕ) (a : Index)
    (U : FreeLists ℂ) (Λ : ℂ) (k : Coordinates (r + 4) r) :
    (∑ v ∈ typeSupport (NormalizedSpencerCore.recursiveWord a r (0, k)),
      mixedComponent ℂ (r + 4) r k.1 k.2
        (positiveCoefficient (representativeWord v) r
          (fun i => originalInput U Λ (representativeWord v i)) a)) =
      recordEvaluation U Λ (QRecord a r (0, k)) := by
  exact (coefficient_reconstruction (r + 4) r
    (fun s => NormalizedSpencerCore.recursiveWord a r (0, s)) U Λ k).trans
      (NormalizedSpencerFidelity.evaluate_recursive U Λ a r (0, k))

/-- Same exhaustive reconstruction in the negative physical spin order;
no replacement polynomial field or assumed fidelity premise is used. -/
theorem negative_original_Q_reconstruction (r : ℕ) (a : Index)
    (U : FreeLists ℂ) (Λ : ℂ) (k : Coordinates r (r + 4)) :
    (∑ v ∈ typeSupport (NormalizedSpencerCore.recursiveWord a r (1, (k.2, k.1))),
      mixedComponent ℂ r (r + 4) k.1 k.2
        (negativeCoefficient (representativeWord v) r
          (fun i => originalInput U Λ (representativeWord v i)) a)) =
      recordEvaluation U Λ (QRecord a r (1, (k.2, k.1))) := by
  exact (coefficient_reconstruction r (r + 4)
    (fun s => NormalizedSpencerCore.recursiveWord a r (1, (s.2, s.1))) U Λ k).trans
      (NormalizedSpencerFidelity.evaluate_recursive U Λ a r (1, (k.2, k.1)))

end ProjectiveTwistorEinsteinGerms.NormalizedQPaperOrderedLift
end
