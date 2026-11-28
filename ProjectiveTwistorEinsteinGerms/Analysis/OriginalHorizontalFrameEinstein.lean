module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalLambda

/-!
# The original FULL frame curvature has its actual rank-zero Einstein trace

Both complex Weyl inputs and Lambda remain the SAME evaluations of the original
Record. Lowering the original raised table recovers the actual polynomial
candidate; no Einstein/trace witness is supplied as input.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalHorizontalFrameEinstein

open FixedTangent PlaneWaves FiniteCurvature HighestCurvature Spinor
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField OriginalFlowPolynomialEvaluation
open OriginalRecordPointHorizontal OriginalRecordHorizontalBracket OriginalRecordRankZeroCurvature
open OriginalActualDataJacobiR1 OrderZeroCurvature
open scoped BigOperators

theorem evaluation_C (t : ℝ) (X : Record t) (z : ℂ) :
    evaluation t X (MvPolynomial.C z) = z := by
  simp only [evaluation, recordEvaluation, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]

def frameTensor (t : ℝ) (X : Record t) : Tensor := fun a b c d =>
  ∑ p : Index, metric d p * evaluation t X (actualT a b p c)

theorem metric_inverse_kernel (d q : Index) :
    (∑ p : Index, metric d p * metricInverse p q) = if d = q then 1 else 0 := by
  have h : metric * metricInverse = 1 := by rw [metricInverse_eq_metric, metric_mul_self]
  simpa only [Matrix.mul_apply, Matrix.one_apply] using
    congrArg (fun B : Matrix Index Index ℂ => B d q) h

theorem frameTensor_eq_candidate (t : ℝ) (X : Record t) (a b c d : Index) :
    frameTensor t X a b c d =
      evaluation t X (polynomialCandidate 0 Fin.elim0 a b c d) := by
  unfold frameTensor
  simp_rw [actualT_apply, raisedPolynomialCurvature, map_sum, map_mul, evaluation_C]
  calc
    _ = ∑ q : Index, (∑ p : Index, metric d p * metricInverse p q) *
        evaluation t X (polynomialCandidate 0 Fin.elim0 a b c q) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ = _ := by simp_rw [metric_inverse_kernel]; simp

theorem evaluate_candidate_zero (t : ℝ) (X : Record t) (a b c d : Index) :
    evaluation t X (polynomialCandidate 0 Fin.elim0 a b c d) =
      einstein (plusZeroLinearEquiv ℂ ((freeFields (toFamily t X)) 0).1)
        (minusZeroLinearEquiv ℂ ((freeFields (toFamily t X)) 0).2)
        (scalarField (toFamily t X)) a b c d := by
  let U := freeFields (toFamily t X)
  let L := scalarField (toFamily t X)
  change recordEvaluation U L (polynomialCandidate 0 Fin.elim0 a b c d) =
    weyl (plusZeroLinearEquiv ℂ (U 0).1) (minusZeroLinearEquiv ℂ (U 0).2) a b c d +
      scalarPart L a b c d
  rw [polynomialCandidate_zero, map_add, map_mul, evaluate_zeroWeylJet_spinor]
  have hC (z : ℂ) : recordEvaluation U L (MvPolynomial.C z) = z := by
    simp only [recordEvaluation, MvPolynomial.aeval_C, Algebra.algebraMap_self_apply]
  have hL : recordEvaluation U L cosmologicalVariable = L := by
    simp only [cosmologicalVariable, recordEvaluation, MvPolynomial.aeval_X, recordAssignment]
  rw [hL, hC]
  unfold scalarPart
  ring

theorem frameTensor_eq_einstein (t : ℝ) (X : Record t) :
    frameTensor t X =
      einstein (plusZeroLinearEquiv ℂ ((freeFields (toFamily t X)) 0).1)
        (minusZeroLinearEquiv ℂ ((freeFields (toFamily t X)) 0).2)
        (scalarField (toFamily t X)) := by
  funext a b c d
  exact (frameTensor_eq_candidate t X a b c d).trans (evaluate_candidate_zero t X a b c d)

theorem frameTensor_ricci (t : ℝ) (X : Record t) (b c : Index) :
    ricci (frameTensor t X) b c = scalarField (toFamily t X) * metric b c := by
  rw [frameTensor_eq_einstein]
  exact ricci_einstein _ _ _ b c

theorem evaluation_Lambda (t : ℝ) (X : Record t) :
    evaluation t X cosmologicalVariable = scalarField (toFamily t X) := by
  simp only [evaluation, cosmologicalVariable, recordEvaluation, MvPolynomial.aeval_X,
    recordAssignment]

end ProjectiveTwistorEinsteinGerms.OriginalHorizontalFrameEinstein
