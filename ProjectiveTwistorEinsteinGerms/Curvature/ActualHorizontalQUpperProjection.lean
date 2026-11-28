module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualPrefixFreeProjection
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualCovariantMetricJets
public import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualHorizontalQUpperProjection

open FixedTangent Spinor HighestCurvature FiniteCurvature
open OriginalRecordPolynomialIdentities OriginalHorizontalHighestInsertion
open OriginalCandidateAffineCurrentInput ActualPrefixFreeProjection

theorem candidate_projection_succ (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ)
    (q : ProjectionRow (r + 1)) :
    coefficientMap (r + 1) (candidateJet U Λ (r + 1))
        (.inr (.inr (.inr (.inr q)))) =
      recordEvaluation U Λ (originalRecordVariable (r + 1) q) := by
  have h := congrFun (ActualOriginalCandidateConsistency.polynomialCandidate_all_rows (r + 1))
    (.inr (.inr (.inr (.inr q))))
  have he := congrArg (recordEvaluation U Λ) h
  rw [evaluate_coefficientMapPolynomial, evaluate_polynomialCandidate] at he
  simpa only [polynomialRightHandSide, scalarJet, map_zero, Pi.zero_apply,
    MvPolynomial.C_0, mul_zero, add_zero] using he

theorem plusInput_lowerRemainder_zero (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    plusInput (lowerRemainder U Λ (r + 1)) = 0 := by
  apply mixedComponent_ext
  intro a b
  rw [map_zero]
  have hc := candidate_projection_succ U Λ r ((0 : Fin 2), (a, b))
  rw [coefficientMap_projection_plus] at hc
  have hv : recordEvaluation U Λ (originalRecordVariable (r + 1) ((0 : Fin 2), (a, b))) =
      mixedComponent ℂ ((r + 1) + 4) (r + 1) a b (U (r + 1)).1 := by
    simp [originalRecordVariable, recordEvaluation, recordAssignment]
  rw [hv] at hc
  have h := congrArg (fun J : Jet (r + 1) => coefficientMap (r + 1) J
    (.inr (.inr (.inr (.inr ((0 : Fin 2), (a, b)))))))
    (candidateJet_eq_lower_add_inputs U Λ (r + 1))
  rw [map_add, Pi.add_apply] at h
  simp only [coefficientMap_projection_plus, plusInput_ofInputs] at h
  rw [hc] at h
  linear_combination -h

theorem minusInput_lowerRemainder_zero (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    minusInput (lowerRemainder U Λ (r + 1)) = 0 := by
  apply mixedComponent_ext
  intro a b
  rw [map_zero]
  have hc := candidate_projection_succ U Λ r ((1 : Fin 2), (b, a))
  rw [coefficientMap_projection_minus] at hc
  have hv : recordEvaluation U Λ (originalRecordVariable (r + 1) ((1 : Fin 2), (b, a))) =
      mixedComponent ℂ (r + 1) ((r + 1) + 4) a b (U (r + 1)).2 := by
    simp [originalRecordVariable, recordEvaluation, recordAssignment]
  rw [hv] at hc
  have h := congrArg (fun J : Jet (r + 1) => coefficientMap (r + 1) J
    (.inr (.inr (.inr (.inr ((1 : Fin 2), (b, a)))))))
    (candidateJet_eq_lower_add_inputs U Λ (r + 1))
  rw [map_add, Pi.add_apply] at h
  simp only [coefficientMap_projection_minus, minusInput_ofInputs] at h
  rw [hc] at h
  linear_combination -h

def Qplus (U : FreeLists ℂ) (Λ : ℂ) (h : Index) (r : ℕ) : FreePlus ℂ r :=
  (mixedRecordLinearEquiv ℂ (r + 4) r).symm
    (fun k => recordEvaluation U Λ (QRecord h r ((0 : Fin 2), k)))

def Qminus (U : FreeLists ℂ) (Λ : ℂ) (h : Index) (r : ℕ) : FreeMinus ℂ r :=
  (mixedRecordLinearEquiv ℂ r (r + 4)).symm
    (fun k => recordEvaluation U Λ (QRecord h r ((1 : Fin 2), (k.2, k.1))))

theorem Qplus_eq_prefixInput (U : FreeLists ℂ) (Λ : ℂ) (h : Index) (r : ℕ) :
    Qplus U Λ h r = plusInput (prefixJet h (lowerRemainder U Λ (r + 1))) := by
  apply mixedComponent_ext
  intro a b
  unfold Qplus prefixJet
  rw [mixedComponent_inverse]
  exact (evaluate_QRecord_lowerRemainder U Λ h r ((0 : Fin 2), (a, b))).trans
    (coefficientMap_projection_plus _ (a, b))

theorem Qminus_eq_prefixInput (U : FreeLists ℂ) (Λ : ℂ) (h : Index) (r : ℕ) :
    Qminus U Λ h r = minusInput (prefixJet h (lowerRemainder U Λ (r + 1))) := by
  apply mixedComponent_ext
  intro a b
  unfold Qminus prefixJet
  rw [mixedComponent_inverse]
  exact (evaluate_QRecord_lowerRemainder U Λ h r ((1 : Fin 2), (b, a))).trans
    (coefficientMap_projection_minus _ (b, a))

def plusQArray (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) : HighestSpinor.Array (r + 1) := fun u p =>
  HighestSpinor.ofInput (Qplus U Λ (u (.inl 0), p 0) r)
    (fun z => u (slotConsEquiv r (some z))) (Fin.tail p)

def minusQArray (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) : HighestSpinor.Array (r + 1) := fun u p =>
  HighestSpinor.ofNegative (Qminus U Λ (p 0, u (.inl 0)) r)
    (fun z => u (slotConsEquiv r (some z))) (Fin.tail p)

private theorem ofNegative_minusProjection {r : ℕ} (T : HighestSpinor.Array r) :
    HighestSpinor.ofNegative (HighestSpinor.minusProjection T) = HighestSpinor.average T := by
  change HighestSpinor.ofInput ((TensorProduct.comm ℂ (symmetricForms ℂ r)
    (symmetricForms ℂ (r + 4))) ((TensorProduct.comm ℂ (symmetricForms ℂ r)
      (symmetricForms ℂ (r + 4))).symm (HighestSpinor.plusProjection T))) = _
  rw [LinearEquiv.apply_symm_apply, HighestSpinor.ofInput_plusProjection]

theorem plusQArray_eq_prefixAverage (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    plusQArray U Λ r = prefixAverageArray (plusArray (lowerRemainder U Λ (r + 1))) := by
  funext u p
  unfold plusQArray
  rw [Qplus_eq_prefixInput]
  change HighestSpinor.ofInput (HighestSpinor.plusProjection _)
    (fun z => u (slotConsEquiv r (some z))) (Fin.tail p) = _
  rw [HighestSpinor.ofInput_plusProjection, plusArray_prefix, prefixAverageArray_apply]

theorem minusQArray_eq_prefixAverage (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    minusQArray U Λ r = prefixAverageArray (minusArray (lowerRemainder U Λ (r + 1))) := by
  funext u p
  unfold minusQArray
  rw [Qminus_eq_prefixInput]
  change HighestSpinor.ofNegative (HighestSpinor.minusProjection _)
    (fun z => u (slotConsEquiv r (some z))) (Fin.tail p) = _
  rw [ofNegative_minusProjection, minusArray_prefix, prefixAverageArray_apply]

/-- Actual P++Q=0 for every independent complex free list and the SAME Lambda.
The Q entries are the evaluated ORIGINAL QRecord, not a new chosen remainder. -/
theorem Qplus_upper_zero (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    HighestSpinor.plusProjection (plusQArray U Λ r) = 0 := by
  rw [plusQArray_eq_prefixAverage, plusInput_prefix_projection, plusInput_lowerRemainder_zero]

theorem Qminus_upper_zero (U : FreeLists ℂ) (Λ : ℂ) (r : ℕ) :
    HighestSpinor.minusProjection (minusQArray U Λ r) = 0 := by
  rw [minusQArray_eq_prefixAverage, minusInput_prefix_projection, minusInput_lowerRemainder_zero]

end ProjectiveTwistorEinsteinGerms.ActualHorizontalQUpperProjection
end
