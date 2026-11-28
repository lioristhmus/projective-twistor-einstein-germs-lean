module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalInvolution
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOriginalFormalGenerator

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalFormalInvolution

open FixedTangent Spinor FiniteCurvature NormalizedQGroupedInput
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField ActualOriginalLeadingFamily
open ActualOriginalFormalFlow ActualOriginalFormalEvaluation ActualOriginalFormalGenerator
open OriginalGroupedInvolution OriginalRecordInvolution OriginalPolynomialInvolution
open OriginalHorizontalInvolution OriginalLorentzInputKappa OriginalRecordPointHorizontal
open scoped ComplexConjugate

theorem tangentPoint_cDirection (a : EuclideanSpace ℂ Index) :
    tangentPoint (cDirection a) = LorentzWavePair.sigma (tangentPoint a) := rfl

theorem family_polynomial_evaluation_kappa (F : Family) (P : RecordPolynomial) :
    recordEvaluation (freeFields (familyKappa F)) (scalarField (familyKappa F)) P =
      conj (recordEvaluation (freeFields F) (scalarField F) (polynomialKappa P)) := by
  rw [freeFields_familyKappa,scalarField_familyKappa,recordEvaluation_kappa]

/-- ALL original polynomials remain quantified during the ordinary time induction.
These are the existing initialized tensor coefficients,with arbitrary complex data. -/
theorem formal_polynomial_coeff_kappa (a : EuclideanSpace ℂ Index) (X0 : Family)
    (k : ℕ) (P : RecordPolynomial) :
    PowerSeries.coeff k
        (formalRecordEvaluation (tensorCoefficients (cDirection a) (familyKappa X0)) P) =
      conj (PowerSeries.coeff k
        (formalRecordEvaluation (tensorCoefficients a X0) (polynomialKappa P))) := by
  induction k generalizing P with
  | zero =>
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply]
    rw [formal_polynomial_initial,formal_polynomial_initial,family_polynomial_evaluation_kappa]
  | succ k ih =>
    have h1 := congrArg (PowerSeries.coeff k)
      (formal_polynomial_flow_equation (cDirection a) (familyKappa X0) P)
    have h2 := congrArg (PowerSeries.coeff k)
      (formal_polynomial_flow_equation a X0 (polynomialKappa P))
    rw [PowerSeries.coeff_derivative] at h1 h2
    have hc := ih (HPoint (tangentPoint (cDirection a)) P)
    rw [tangentPoint_cDirection,polynomialKappa_HPoint,LorentzWavePair.sigma_sigma] at hc
    have hm : PowerSeries.coeff (k+1)
          (formalRecordEvaluation (tensorCoefficients (cDirection a) (familyKappa X0)) P) *
          ((k : ℂ)+1) =
        conj (PowerSeries.coeff (k+1)
          (formalRecordEvaluation (tensorCoefficients a X0) (polynomialKappa P))) *
          ((k : ℂ)+1) := by
      calc
        _ = PowerSeries.coeff k
            (formalRecordEvaluation (tensorCoefficients (cDirection a) (familyKappa X0))
              (HPoint (tangentPoint (cDirection a)) P)) := h1
        _ = conj (PowerSeries.coeff k
            (formalRecordEvaluation (tensorCoefficients a X0)
              (HPoint (tangentPoint a) (polynomialKappa P)))) := hc
        _ = conj (PowerSeries.coeff (k+1)
            (formalRecordEvaluation (tensorCoefficients a X0) (polynomialKappa P)) *
              ((k : ℂ)+1)) := congrArg conj h2.symm
        _ = _ := by simp only [map_mul,map_add,map_natCast,map_one]
    have hk : (k : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    exact mul_right_cancel₀ hk hm

theorem formal_polynomial_series_kappa (a : EuclideanSpace ℂ Index) (X0 : Family)
    (P : RecordPolynomial) :
    formalRecordEvaluation (tensorCoefficients (cDirection a) (familyKappa X0)) P =
      PowerSeries.map (starRingEnd ℂ)
        (formalRecordEvaluation (tensorCoefficients a X0) (polynomialKappa P)) := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_map]
  exact formal_polynomial_coeff_kappa a X0 k P

theorem tensor_record_assignment_kappa (a : EuclideanSpace ℂ Index) (X0 : Family)
    (k : ℕ) (x : RecordVariable) :
    recordAssignment (freeFields (tensorCoefficients (cDirection a) (familyKappa X0) k))
        (scalarField (tensorCoefficients (cDirection a) (familyKappa X0) k)) x =
      conj (recordAssignment (freeFields (tensorCoefficients a X0 k))
        (scalarField (tensorCoefficients a X0 k)) (recordKappa x)) := by
  have h := formal_polynomial_coeff_kappa a X0 k (MvPolynomial.X x)
  simpa only [polynomialKappa_X,formalRecordEvaluation_X,coeff_recordSeries] using h

/-- Equality of the SAME complete original grouped coefficient families,ALL k and ranks. -/
theorem tensorCoefficients_kappa (a : EuclideanSpace ℂ Index) (X0 : Family) (k : ℕ) :
    tensorCoefficients (cDirection a) (familyKappa X0) k =
      familyKappa (tensorCoefficients a X0 k) := by
  apply familyEquivOriginal.injective
  change (freeFields (tensorCoefficients (cDirection a) (familyKappa X0) k),
      scalarField (tensorCoefficients (cDirection a) (familyKappa X0) k)) =
    (freeFields (familyKappa (tensorCoefficients a X0 k)),
      scalarField (familyKappa (tensorCoefficients a X0 k)))
  rw [freeFields_familyKappa,scalarField_familyKappa]
  apply Prod.ext
  · funext r
    apply Prod.ext
    · apply mixedComponent_ext ℂ
      intro i j
      rw [listsKappa_plus]
      exact tensor_record_assignment_kappa a X0 k (.inr ⟨r,0,(i,j)⟩)
    · apply mixedComponent_ext ℂ
      intro j i
      rw [listsKappa_minus]
      exact tensor_record_assignment_kappa a X0 k (.inr ⟨r,1,(i,j)⟩)
  · exact tensor_record_assignment_kappa a X0 k (.inl ())

theorem tensorCoefficients_kappa_norm (a : EuclideanSpace ℂ Index) (X0 : Family)
    (k r : ℕ) :
    groupedNorm r (tensorCoefficients (cDirection a) (familyKappa X0) k r) =
      groupedNorm r (tensorCoefficients a X0 k r) := by
  rw [tensorCoefficients_kappa]
  exact groupedKappa_norm r _

end ProjectiveTwistorEinsteinGerms.OriginalFormalInvolution
