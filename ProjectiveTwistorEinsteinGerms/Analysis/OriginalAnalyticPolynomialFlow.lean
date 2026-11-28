module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalRecordPolynomialSums

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalAnalyticPolynomialFlow

open FixedTangent Spinor HighestCurvature FiniteCurvature OriginalRecordPointHorizontal OrderedSpencerLinear
open NormalizedQGroupedInput ActualGroupedAnalyticRecordSpace ActualRecordOriginalField
open ActualOriginalFormalEvaluation ActualOriginalFormalGenerator ActualOriginalHorizontalField
open ActualOriginalTimeCoefficients ActualOriginalFormalFlow OriginalTensorNormalMajorants
open OriginalTensorRecordSum OriginalTensorTimeDerivative OriginalRecordPolynomialSums
open scoped BigOperators NNReal

def evaluatedCurve (t : ℝ) (ht : 0 < t) (T : ℕ → Family)
    (hT : ∀ k, SummableFamily t (T k)) (P : RecordPolynomial) (z : ℂ) : ℂ :=
  recordEvaluation (freeFields (toFamily t (recordSolution t ht T hT z)))
    (scalarField (toFamily t (recordSolution t ht T hT z))) P

theorem evaluatedCurve_C (t : ℝ) (ht : 0 < t) (T : ℕ → Family)
    (hT : ∀ k, SummableFamily t (T k)) (c : ℂ) :
    evaluatedCurve t ht T hT (MvPolynomial.C c) = fun _ => c := by
  funext z
  simp [evaluatedCurve,recordEvaluation]

theorem evaluatedCurve_add (t : ℝ) (ht : 0 < t) (T : ℕ → Family)
    (hT : ∀ k, SummableFamily t (T k)) (P Q : RecordPolynomial) :
    evaluatedCurve t ht T hT (P+Q) = evaluatedCurve t ht T hT P + evaluatedCurve t ht T hT Q := by
  funext z
  simp only [evaluatedCurve,map_add,Pi.add_apply]

theorem evaluatedCurve_mul (t : ℝ) (ht : 0 < t) (T : ℕ → Family)
    (hT : ∀ k, SummableFamily t (T k)) (P Q : RecordPolynomial) :
    evaluatedCurve t ht T hT (P*Q) = evaluatedCurve t ht T hT P * evaluatedCurve t ht T hT Q := by
  funext z
  simp only [evaluatedCurve,map_mul,Pi.mul_apply]

theorem evaluatedCurve_X (t : ℝ) (ht : 0 < t) (T : ℕ → Family)
    (hT : ∀ k, SummableFamily t (T k)) (x : RecordVariable) :
    evaluatedCurve t ht T hT (MvPolynomial.X x) =
      fun z => variableObservation t x (recordSolution t ht T hT z) := by
  funext z
  simp only [evaluatedCurve,variableObservation_toFamily,recordEvaluation,MvPolynomial.aeval_X]

theorem derivative_observation_coeff (a : EuclideanSpace ℂ Index) (X0 : Family) (t : ℝ) (ht : 0 < t)
    (hT : ∀ k, SummableFamily t (tensorCoefficients a X0 k)) (x : RecordVariable) (k : ℕ) :
    variableObservation t x ((recordDerivativeSeries t ht (tensorCoefficients a X0) hT).coeff k) =
      PowerSeries.coeff k (formalRecordEvaluation (tensorCoefficients a X0)
        (HPoint (ActualOriginalLeadingFamily.tangentPoint a) (MvPolynomial.X x))) := by
  rw [recordDerivativeSeries_coeff,map_smul,variableObservation_coefficient,smul_eq_mul]
  rw [← formal_generator_equation a X0 x,formalRecordEvaluation_X,
    ActualScalarBivariateCoefficients.coeff_derivative_nsmul,coeff_recordSeries]
  simp only [nsmul_eq_mul]

/-- The actual derivative observation equals the actual ORIGINAL HPoint polynomial value. -/
theorem actual_generator_value (a : EuclideanSpace ℂ Index) (X0 : Family) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t)
    (h : Summable (fun u : ℕ × ℕ => normalized u.2 (tensorCoefficients a X0 u.1 u.2)*s^u.1*t^u.2))
    (hT : ∀ k, SummableFamily t (tensorCoefficients a X0 k)) (z : ℂ) (hz : ‖z‖ < s) (x : RecordVariable) :
    variableObservation t x (deriv (recordSolution t ht (tensorCoefficients a X0) hT) z) =
      evaluatedCurve t ht (tensorCoefficients a X0) hT
        (HPoint (ActualOriginalLeadingFamily.tangentPoint a) (MvPolynomial.X x)) z := by
  have hd := (variableObservation t x).hasSum
    (recordSolution_derivative_hasSum (tensorCoefficients a X0) s t hs ht h hT z hz)
  have hsums : HasSum (fun k => z^k*PowerSeries.coeff k
      (formalRecordEvaluation (tensorCoefficients a X0)
        (HPoint (ActualOriginalLeadingFamily.tangentPoint a) (MvPolynomial.X x))))
      (variableObservation t x (deriv (recordSolution t ht (tensorCoefficients a X0) hT) z)) := by
    apply hd.congr_fun
    intro k
    rw [map_smul,derivative_observation_coeff,smul_eq_mul]
  exact hsums.unique (actual_polynomial_absHasSum (tensorCoefficients a X0) s t hs ht h hT z hz.le
    (HPoint (ActualOriginalLeadingFamily.tangentPoint a) (MvPolynomial.X x))).2

theorem actual_generator_hasDerivAt (a : EuclideanSpace ℂ Index) (X0 : Family) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t)
    (h : Summable (fun u : ℕ × ℕ => normalized u.2 (tensorCoefficients a X0 u.1 u.2)*s^u.1*t^u.2))
    (hT : ∀ k, SummableFamily t (tensorCoefficients a X0 k)) (z : ℂ) (hz : ‖z‖ < s) (x : RecordVariable) :
    HasDerivAt (evaluatedCurve t ht (tensorCoefficients a X0) hT (MvPolynomial.X x))
      (evaluatedCurve t ht (tensorCoefficients a X0) hT
        (HPoint (ActualOriginalLeadingFamily.tangentPoint a) (MvPolynomial.X x)) z) z := by
  have hd := recordSolution_hasDerivAt (tensorCoefficients a X0) s t hs ht h hT z hz
  have hobs := (variableObservation t x).hasFDerivAt.comp_hasDerivAt z hd
  have hv := actual_generator_value a X0 s t hs ht h hT z hz x
  rw [evaluatedCurve_X]
  exact hobs.congr_deriv hv

/-- Actual initialized differential flow on the ENTIRE original polynomial algebra. -/
theorem actual_polynomial_hasDerivAt (a : EuclideanSpace ℂ Index) (X0 : Family) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t)
    (h : Summable (fun u : ℕ × ℕ => normalized u.2 (tensorCoefficients a X0 u.1 u.2)*s^u.1*t^u.2))
    (hT : ∀ k, SummableFamily t (tensorCoefficients a X0 k)) (z : ℂ) (hz : ‖z‖ < s) (P : RecordPolynomial) :
    HasDerivAt (evaluatedCurve t ht (tensorCoefficients a X0) hT P)
      (evaluatedCurve t ht (tensorCoefficients a X0) hT
        (HPoint (ActualOriginalLeadingFamily.tangentPoint a) P) z) z := by
  refine MvPolynomial.induction_on
    (motive := fun p : RecordPolynomial => HasDerivAt (evaluatedCurve t ht (tensorCoefficients a X0) hT p)
      (evaluatedCurve t ht (tensorCoefficients a X0) hT
        (HPoint (ActualOriginalLeadingFamily.tangentPoint a) p) z) z) P ?_ ?_ ?_
  · intro c
    have hc : HPoint (ActualOriginalLeadingFamily.tangentPoint a) (MvPolynomial.C c) = 0 :=
      (HPoint (ActualOriginalLeadingFamily.tangentPoint a)).map_algebraMap c
    rw [hc,evaluatedCurve_C]
    simpa [evaluatedCurve,recordEvaluation] using! (hasDerivAt_const z c)
  · intro p q hp hq
    rw [evaluatedCurve_add]
    simpa only [evaluatedCurve,map_add] using! hp.add hq
  · intro p x hp
    have hx := actual_generator_hasDerivAt a X0 s t hs ht h hT z hz x
    have hd := hp.mul hx
    have he :
        evaluatedCurve t ht (tensorCoefficients a X0) hT (HPoint (ActualOriginalLeadingFamily.tangentPoint a) p) z*
          evaluatedCurve t ht (tensorCoefficients a X0) hT (MvPolynomial.X x) z+
        evaluatedCurve t ht (tensorCoefficients a X0) hT p z*
          evaluatedCurve t ht (tensorCoefficients a X0) hT
            (HPoint (ActualOriginalLeadingFamily.tangentPoint a) (MvPolynomial.X x)) z =
        evaluatedCurve t ht (tensorCoefficients a X0) hT
          (HPoint (ActualOriginalLeadingFamily.tangentPoint a) (p*MvPolynomial.X x)) z := by
      simp only [evaluatedCurve,Derivation.leibniz,smul_eq_mul,map_add,map_mul]
      ring
    rw [evaluatedCurve_mul]
    exact hd.congr_deriv he

theorem actual_polynomial_initial (a : EuclideanSpace ℂ Index) (X0 : Family) (t : ℝ) (ht : 0 < t)
    (hT : ∀ k, SummableFamily t (tensorCoefficients a X0 k)) (P : RecordPolynomial) :
    evaluatedCurve t ht (tensorCoefficients a X0) hT P 0 = recordEvaluation (freeFields X0) (scalarField X0) P := by
  simp only [evaluatedCurve,recordSolution_zero,recordCoefficient_toFamily,tensorCoefficients_zero]

theorem actual_positive_component_field (a : EuclideanSpace ℂ Index) (X0 : Family) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t)
    (h : Summable (fun u : ℕ × ℕ => normalized u.2 (tensorCoefficients a X0 u.1 u.2)*s^u.1*t^u.2))
    (hT : ∀ k, SummableFamily t (tensorCoefficients a X0 k)) (z : ℂ) (hz : ‖z‖ < s)
    (r : ℕ) (q : Coordinates (r+4) r) :
    mixedComponent ℂ (r+4) r q.1 q.2 (toFamily t (deriv (recordSolution t ht (tensorCoefficients a X0) hT) z) r).1.1 =
      mixedComponent ℂ (r+4) r q.1 q.2 (originalFullField t (recordSolution t ht (tensorCoefficients a X0) hT z) a r).1.1 := by
  have hh := actual_generator_value a X0 s t hs ht h hT z hz (.inr ⟨r,0,q⟩)
  rw [variableObservation_toFamily] at hh
  exact hh.trans (originalFullField_positive_generator t (recordSolution t ht (tensorCoefficients a X0) hT z) a r q).symm

theorem actual_negative_component_field (a : EuclideanSpace ℂ Index) (X0 : Family) (s t : ℝ)
    (hs : 0 < s) (ht : 0 < t)
    (h : Summable (fun u : ℕ × ℕ => normalized u.2 (tensorCoefficients a X0 u.1 u.2)*s^u.1*t^u.2))
    (hT : ∀ k, SummableFamily t (tensorCoefficients a X0 k)) (z : ℂ) (hz : ‖z‖ < s)
    (r : ℕ) (q : Coordinates r (r+4)) :
    mixedComponent ℂ r (r+4) q.1 q.2 (toFamily t (deriv (recordSolution t ht (tensorCoefficients a X0) hT) z) r).1.2 =
      mixedComponent ℂ r (r+4) q.1 q.2 (originalFullField t (recordSolution t ht (tensorCoefficients a X0) hT z) a r).1.2 := by
  have hh := actual_generator_value a X0 s t hs ht h hT z hz (.inr ⟨r,1,(q.2,q.1)⟩)
  rw [variableObservation_toFamily] at hh
  exact hh.trans (originalFullField_negative_generator t (recordSolution t ht (tensorCoefficients a X0) hT z) a r q).symm

theorem original_actual_polynomial_flow (A M R : ℝ) (hA : 0 ≤ A) (hM : 0 ≤ M) (hR : 0 < R) :
    ∃ s t : ℝ, ∃ (_hs : 0 < s) (ht : 0 < t), t < R ∧
      ∀ (a : EuclideanSpace ℂ Index) (X0 : Family), ‖a‖ ≤ A → SummableFamily R X0 →
        familyNorm R X0 ≤ M → ∃ hT : ∀ k, SummableFamily t (tensorCoefficients a X0 k),
          (∀ P : RecordPolynomial, evaluatedCurve t ht (tensorCoefficients a X0) hT P 0 =
            recordEvaluation (freeFields X0) (scalarField X0) P) ∧
          ∀ z : ℂ, ‖z‖ < s →
            HasSum (fun k => z^k • recordCoefficient t ht (tensorCoefficients a X0) hT k)
              (recordSolution t ht (tensorCoefficients a X0) hT z) ∧
            ∀ P : RecordPolynomial, HasDerivAt (evaluatedCurve t ht (tensorCoefficients a X0) hT P)
              (evaluatedCurve t ht (tensorCoefficients a X0) hT
                (HPoint (ActualOriginalLeadingFamily.tangentPoint a) P) z) z := by
  obtain ⟨rho,hrho,hRrho,hall⟩ := uniform_original_tensor_normal_majorants A M R hA hM hR
  let s : ℝ≥0 := rho/4
  let t : ℝ≥0 := rho/4
  have hrhoReal : 0 < (rho : ℝ) := by exact_mod_cast hrho
  have hs : 0 < (s : ℝ) := by dsimp [s]; positivity
  have ht : 0 < (t : ℝ) := by dsimp [t]; positivity
  have htR : (t : ℝ) < R := by
    have htr : (t : ℝ) < (rho : ℝ) := by change (rho : ℝ)/4 < (rho : ℝ); linarith
    exact htr.trans_le hRrho
  have hst : s+t < rho := by
    have h : (s : ℝ)+(t : ℝ) < (rho : ℝ) := by
      change (rho : ℝ)/4+(rho : ℝ)/4 < (rho : ℝ)
      linarith
    exact_mod_cast h
  refine ⟨s,t,hs,ht,htR,?_⟩
  intro a X0 ha hX hMX
  obtain ⟨_b,_hb,hinput⟩ := hall s t hst
  have hdouble := (hinput a X0 ha hX hMX).1
  have hT : ∀ k, SummableFamily (t : ℝ) (tensorCoefficients a X0 k) :=
    spatial_summability_from_double (tensorCoefficients a X0) s t hs ht hdouble
  refine ⟨hT,actual_polynomial_initial a X0 t ht hT,?_⟩
  intro z hz
  exact ⟨recordSolution_hasSum _ s t hs ht hdouble hT z hz.le,
    actual_polynomial_hasDerivAt a X0 s t hs ht hdouble hT z hz⟩

end ProjectiveTwistorEinsteinGerms.OriginalAnalyticPolynomialFlow
