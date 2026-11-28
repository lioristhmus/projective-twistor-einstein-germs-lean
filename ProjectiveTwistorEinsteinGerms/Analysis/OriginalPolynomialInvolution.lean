module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalRecordInvolution
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRecordOriginalField

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalPolynomialInvolution

open FixedTangent Spinor FiniteCurvature OriginalLorentzInputKappa
open ActualGroupedAnalyticRecordSpace ActualRecordOriginalField OriginalRecordInvolution
open scoped ComplexConjugate

/-- Conjugate coefficients AND exchange the original record variables.
This is an involutive ring homomorphism,not a complex algebra homomorphism. -/
def polynomialKappa : RecordPolynomial →+* RecordPolynomial :=
  (MvPolynomial.rename recordKappa).toRingHom.comp (MvPolynomial.map (starRingEnd ℂ))

theorem polynomialKappa_C (c : ℂ) :
    polynomialKappa (MvPolynomial.C c) = MvPolynomial.C (conj c) := by
  simp [polynomialKappa]

theorem polynomialKappa_X (x : RecordVariable) :
    polynomialKappa (MvPolynomial.X x) = MvPolynomial.X (recordKappa x) := by
  simp [polynomialKappa]

theorem polynomialKappa_involutive (P : RecordPolynomial) :
    polynomialKappa (polynomialKappa P) = P := by
  refine MvPolynomial.induction_on
    (motive := fun p : RecordPolynomial => polynomialKappa (polynomialKappa p) = p)
    P ?_ ?_ ?_
  · intro c
    simp only [polynomialKappa_C,starRingEnd_self_apply]
  · intro p q hp hq
    simp only [map_add,hp,hq]
  · intro p x hp
    simp only [map_mul,polynomialKappa_X,hp,recordKappa_involutive x]

/-- The entire original polynomial algebra,for arbitrary independent complex U/Lambda. -/
theorem recordEvaluation_kappa (U : FreeLists ℂ) (Λ : ℂ) (P : RecordPolynomial) :
    recordEvaluation (listsKappa U) (conj Λ) P =
      conj (recordEvaluation U Λ (polynomialKappa P)) := by
  refine MvPolynomial.induction_on
    (motive := fun p : RecordPolynomial =>
      recordEvaluation (listsKappa U) (conj Λ) p =
        conj (recordEvaluation U Λ (polynomialKappa p))) P ?_ ?_ ?_
  · intro c
    simp [recordEvaluation,polynomialKappa_C]
  · intro p q hp hq
    simp only [map_add,hp,hq]
  · intro p x hp
    simp only [map_mul,polynomialKappa_X]
    rw [hp]
    simp only [recordEvaluation,MvPolynomial.aeval_X,recordAssignment_listsKappa]

theorem recordEvaluation_kappa_both (U : FreeLists ℂ) (Λ : ℂ) (P : RecordPolynomial) :
    recordEvaluation (listsKappa U) (conj Λ) (polynomialKappa P) =
      conj (recordEvaluation U Λ P) := by
  rw [recordEvaluation_kappa,polynomialKappa_involutive]

theorem freeFields_familyKappa (F : Family) :
    freeFields (familyKappa F) = listsKappa (freeFields F) := rfl

theorem scalarField_familyKappa (F : Family) :
    scalarField (familyKappa F) = conj (scalarField F) := rfl

theorem freeFields_cRecord (R : ℝ) (X : Record R) :
    freeFields (toFamily R (cRecord R X)) = listsKappa (freeFields (toFamily R X)) := by
  rw [toFamily_cRecord,freeFields_familyKappa]

theorem scalarField_cRecord (R : ℝ) (X : Record R) :
    scalarField (toFamily R (cRecord R X)) = conj (scalarField (toFamily R X)) := by
  rw [toFamily_cRecord,scalarField_familyKappa]

theorem recordAssignment_cRecord (R : ℝ) (X : Record R) (x : RecordVariable) :
    recordAssignment (freeFields (toFamily R (cRecord R X)))
      (scalarField (toFamily R (cRecord R X))) x =
    conj (recordAssignment (freeFields (toFamily R X))
      (scalarField (toFamily R X)) (recordKappa x)) := by
  rw [freeFields_cRecord,scalarField_cRecord,recordAssignment_listsKappa]

/-- Exact bridge from the SAME actual Banach record to every original polynomial. -/
theorem recordEvaluation_cRecord (R : ℝ) (X : Record R) (P : RecordPolynomial) :
    recordEvaluation (freeFields (toFamily R (cRecord R X)))
      (scalarField (toFamily R (cRecord R X))) P =
    conj (recordEvaluation (freeFields (toFamily R X))
      (scalarField (toFamily R X)) (polynomialKappa P)) := by
  rw [freeFields_cRecord,scalarField_cRecord,recordEvaluation_kappa]

end ProjectiveTwistorEinsteinGerms.OriginalPolynomialInvolution
