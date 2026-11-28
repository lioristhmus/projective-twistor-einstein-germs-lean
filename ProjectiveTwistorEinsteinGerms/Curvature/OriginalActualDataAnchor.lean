module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalRecordTenCoordinateIntegration

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalActualDataAnchorR1

open FixedTangent FiniteCurvature
open OriginalRecordHorizontal OriginalRecordPointHorizontal OriginalRecordVertical
open OriginalRecordHorizontalBracket OriginalRecordPointBrackets
open OriginalConstantBasisDataJacobiR1 OriginalActualDataJacobiR1
open scoped BigOperators

/-- The computed data map: N has output row e/input column c, whereas
VRecordCoefficient takes its coefficient arguments in input/output order. -/
def actualDataAnchorR : CoefficientData RecordPolynomial →ₗ[RecordPolynomial]
    Derivation ℂ RecordPolynomial RecordPolynomial where
  toFun p := (∑ i : Index, p.1 i • HRecord i) +
    coefficientVerticalLinear (fun c e => p.2 e c)
  map_add' := by
    intro p q
    change (∑ i : Index, (p.1 i + q.1 i) • HRecord i) +
        coefficientVerticalLinear
          ((fun c e => p.2 e c) + (fun c e => q.2 e c)) =
      ((∑ i : Index, p.1 i • HRecord i) +
          coefficientVerticalLinear (fun c e => p.2 e c)) +
        ((∑ i : Index, q.1 i • HRecord i) +
          coefficientVerticalLinear (fun c e => q.2 e c))
    rw [map_add]
    simp only [add_smul, Finset.sum_add_distrib]
    abel
  map_smul' := by
    intro r p
    change (∑ i : Index, (r * p.1 i) • HRecord i) +
        coefficientVerticalLinear (r • (fun c e => p.2 e c)) =
      r • ((∑ i : Index, p.1 i • HRecord i) +
        coefficientVerticalLinear (fun c e => p.2 e c))
    rw [map_smul]
    simp only [smul_add, Finset.smul_sum, smul_smul]

/-- On the ORIGINAL embedded complex labels the computed R-linear map
agrees with the SAME actualrho; it does not turn rho into an R-linear map. -/
theorem actualDataAnchorR_complexEmbedding (x : ComplexLabel) :
    actualDataAnchorR (complexEmbedding (R := RecordPolynomial) x) = actualrho x := by
  have hH : (∑ i : Index, algebraMap ℂ RecordPolynomial (x.1 i) • HRecord i) =
      HPoint x.1 := by
    unfold HPoint
    apply Finset.sum_congr rfl
    intro i _hi
    apply Derivation.ext
    intro P
    simp only [Derivation.smul_apply, smul_eq_mul, Algebra.smul_def]
  have hEntry (c e : Index) :
      (Matrix.toLin' x.2) (Pi.single c (1 : ℂ)) e = x.2 e c := by
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  have hV : coefficientVerticalLinear
      (fun c e => algebraMap ℂ RecordPolynomial (x.2 e c)) =
        VRecord (Matrix.toLin' x.2) := by
    change VRecordCoefficient
      (fun c e => algebraMap ℂ RecordPolynomial (x.2 e c)) = _
    have hCoefficient : (fun c e => algebraMap ℂ RecordPolynomial (x.2 e c)) =
        (fun c e => MvPolynomial.C
          ((Matrix.toLin' x.2) (Pi.single c (1 : ℂ)) e)) := by
      funext c e
      rw [hEntry c e]
      rfl
    rw [hCoefficient]
    exact VRecordCoefficient_constant (Matrix.toLin' x.2)
  change (∑ i : Index, algebraMap ℂ RecordPolynomial (x.1 i) • HRecord i) +
      coefficientVerticalLinear
        (fun c e => algebraMap ℂ RecordPolynomial (x.2 e c)) =
    HPoint x.1 + VRecord (Matrix.toLin' x.2)
  rw [hH, hV]

end ProjectiveTwistorEinsteinGerms.OriginalActualDataAnchorR1

end
