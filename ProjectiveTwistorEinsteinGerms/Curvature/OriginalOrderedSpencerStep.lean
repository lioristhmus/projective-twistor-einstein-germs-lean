module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedSpencerSource
public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalHorizontalQRecursion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalOrderedSpencerStep

open FixedTangent Spinor HighestCurvature FiniteCurvature OrderedWordExpansion
open OrderedCandidateWords OrderedSpencerLinear OrderedSpencerSource
open OriginalRecordPolynomialIdentities OriginalHorizontalHighestInsertion OriginalRecordHorizontalBracket
open ActualHorizontalQUpperProjection OriginalUpperRowsTensorBridge OriginalHorizontalQRecursion
open ActualSpencerFullTensor ActualSpencerAdjoint ActualSpencerComplementaryInverse
open FullTensorHermitianNorm

theorem evaluate_record (U : FreeLists ℂ) (Λ : ℂ) (P : RecordWords) :
    evaluate (recordAssignment U Λ) P = recordEvaluation U Λ (aggregate P) := by
  have h := map_evaluate (recordEvaluation U Λ) (MvPolynomial.X : RecordVariable → RecordPolynomial) P
  simpa only [aggregate, recordEvaluation, MvPolynomial.aeval_X] using h.symm

theorem plusSource_actual (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (s : SourceCoordinates (r + 4) r) :
    evaluate (recordAssignment U Λ) (plusSource r s) =
      mixedComponent ℂ (r + 4) r s.2.2.1 s.2.2.2
        (HQplus U Λ r s.2.1 s.1 - Kplus U Λ r s.1 s.2.1) := by
  simp only [plusSource, evaluate_subtract, evaluate_record, aggregate_HQ, aggregate_K,
    map_sub, HQplus, Kplus, plusRows, mixedComponent_inverse, derivativeRows, KRows]

theorem minusSource_actual (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (s : SourceCoordinates r (r + 4)) :
    evaluate (recordAssignment U Λ) (minusSource r s) =
      mixedComponent ℂ r (r + 4) s.2.2.1 s.2.2.2
        (HQminus U Λ r s.2.1 s.1 - Kminus U Λ r s.1 s.2.1) := by
  simp only [minusSource, evaluate_subtract, evaluate_record, aggregate_HQ, aggregate_K,
    map_sub, HQminus, Kminus, minusRows, mixedComponent_inverse, derivativeRows, KRows]

/-- The lower-level linear readout is definitionally the original double
readout, and the source order is exactly tau(HQ)-K. -/
theorem actual_source_readout (n m : ℕ) (F G : Index → Index → MixedInput ℂ n m) :
    doubleReadoutLinear n m (fun a b => F b a - G a b) =
      tau n m (doubleReadout n m F) - doubleReadout n m G := by
  ext s
  change fullTensor n m (F s.2.1 s.1 - G s.1 s.2.1) s.2.2 =
    fullTensor n m (F s.2.1 s.1) s.2.2 - fullTensor n m (G s.1 s.2.1) s.2.2
  exact congrArg (fun T : EuclideanSpace ℂ (FullIndex n m) => T s.2.2)
    ((fullTensor n m).map_sub (F s.2.1 s.1) (G s.1 s.2.1))

/-- No source-evaluation witness is an input: the constructed all-slot K
and actual H derivative of Q are passed through the SAME original M J*. -/
theorem evaluate_plusStep (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a : Index)
    (k : Coordinates (r + 4 + 1) (r + 1)) :
    evaluate (recordAssignment U Λ) (plusStep r (a, k)) =
      recordEvaluation U Λ (QRecord a (r + 1) ((0 : Fin 2), k)) := by
  unfold plusStep
  rw [evaluate_spencerWords]
  have hs : (fun i => evaluate (recordAssignment U Λ) (plusSource r i)) =
      fun i => mixedComponent ℂ (r + 4) r i.2.2.1 i.2.2.2
        (HQplus U Λ r i.2.1 i.1 - Kplus U Λ r i.1 i.2.1) :=
    funext (plusSource_actual U Λ r)
  rw [hs, spencerLinear_actual (r + 4) r
    (fun b c => HQplus U Λ r c b - Kplus U Λ r b c) a k,
    actual_source_readout, ← normalized_Qplus_recursion]
  exact mixedComponent_inverse ℂ _ _ _ k.1 k.2

theorem evaluate_minusStep (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) (a : Index)
    (k : Coordinates (r + 1) (r + 4 + 1)) :
    evaluate (recordAssignment U Λ) (minusStep r (a, k)) =
      recordEvaluation U Λ (QRecord a (r + 1) ((1 : Fin 2), (k.2, k.1))) := by
  unfold minusStep
  rw [evaluate_spencerWords]
  have hs : (fun i => evaluate (recordAssignment U Λ) (minusSource r i)) =
      fun i => mixedComponent ℂ r (r + 4) i.2.2.1 i.2.2.2
        (HQminus U Λ r i.2.1 i.1 - Kminus U Λ r i.1 i.2.1) :=
    funext (minusSource_actual U Λ r)
  rw [hs, spencerLinear_actual r (r + 4)
    (fun b c => HQminus U Λ r c b - Kminus U Λ r b c) a k,
    actual_source_readout, ← normalized_Qminus_recursion]
  exact mixedComponent_inverse ℂ _ _ _ k.1 k.2

theorem aggregate_plusStep (r : ℕ) (a : Index) (k : Coordinates (r + 4 + 1) (r + 1)) :
    aggregate (plusStep r (a, k)) = QRecord a (r + 1) ((0 : Fin 2), k) := by
  apply recordEvaluation_ext
  intro U Λ
  rw [← evaluate_record, evaluate_plusStep]

theorem aggregate_minusStep (r : ℕ) (a : Index) (k : Coordinates (r + 1) (r + 4 + 1)) :
    aggregate (minusStep r (a, k)) = QRecord a (r + 1) ((1 : Fin 2), (k.2, k.1)) := by
  apply recordEvaluation_ext
  intro U Λ
  rw [← evaluate_record, evaluate_minusStep]

end ProjectiveTwistorEinsteinGerms.OriginalOrderedSpencerStep
end
