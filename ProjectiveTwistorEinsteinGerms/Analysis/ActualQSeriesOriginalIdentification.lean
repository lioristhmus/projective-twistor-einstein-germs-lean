module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualQSeriesFiniteSupport

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualQSeriesOriginalIdentification

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open NormalizedQGroupedPaperExpansion ActualGroupedAnalyticRecordSpace
open ActualRecordNonlinearMajorantSum ActualAnalyticQSeries ActualRecordOriginalField
open ActualQSeriesFiniteSupport
open scoped BigOperators ENNReal

/-- Continuous coordinate evaluation commutes with the absolutely convergent
ACTUAL coefficient series;its finite support is the original polynomial support. -/
theorem encoded_QSeries (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) (ht : theta groupedB s ‖X‖ < 1) (r : ℕ) :
    encoded s (QSeries s R X a) r =
      (weight s r : ℂ) • fiberEquiv r (originalField R X a r) := by
  classical
  calc
    encoded s (QSeries s R X a) r = ∑' p, encoded s (coefficientPiece s R X a p) r :=
      (lp.evalCLM ℂ Fiber 1 r).map_tsum
        (actual_coefficient_series_summable s R hs hR hsR X a ht).2
    _ = ∑' p, (weight s r : ℂ) • fiberEquiv r
        (listCoefficient r (toFamily R X) a (wordOfIndex p)) := by
      apply tsum_congr
      intro p
      exact encoded_piece s R X a r p
    _ = ∑ p ∈ indexSupport r, (weight s r : ℂ) • fiberEquiv r
        (listCoefficient r (toFamily R X) a (wordOfIndex p)) := by
      apply tsum_eq_sum
      intro p hp
      have hn : wordOfIndex p ∉ paperSupport r := fun h => hp ((mem_indexSupport r p).mpr h)
      rw [listCoefficient_index_not_mem r (toFamily R X) a p hn,map_zero,smul_zero]
    _ = ∑ v ∈ paperSupport r, (weight s r : ℂ) • fiberEquiv r
        (listCoefficient r (toFamily R X) a v) := by
      exact sum_indexSupport (M := Fiber r) r
        (fun v => (weight s r : ℂ) • fiberEquiv r (listCoefficient r (toFamily R X) a v))
    _ = (weight s r : ℂ) • fiberEquiv r (originalField R X a r) := by
      rw [← Finset.smul_sum,← map_sum,listCoefficient_sum_originalField]

/-- Exact identification with the EXISTING original QPoint field,on every
output degree,including scalar and both native physical spin components. -/
theorem QSeries_originalField (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) (ht : theta groupedB s ‖X‖ < 1) :
    toFamily s (QSeries s R X a) = originalField R X a := by
  funext r
  unfold toFamily
  rw [encoded_QSeries s R hs.le hR hsR X a ht r,smul_smul,
    inv_mul_cancel₀ (weight_complex_ne_zero s hs r),one_smul]
  exact (fiberEquiv r).symm_apply_apply _

theorem originalField_summable (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) (ht : theta groupedB s ‖X‖ < 1) :
    SummableFamily s (originalField R X a) := by
  rw [← QSeries_originalField s R hs hR hsR X a ht]
  exact toFamily_summable s hs _

theorem originalField_norm_identity (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) (ht : theta groupedB s ‖X‖ < 1) :
    familyNorm s (originalField R X a) = ‖QSeries s R X a‖ := by
  rw [norm_eq_original s hs,QSeries_originalField s R hs hR hsR X a ht]

theorem originalField_norm_bound (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) (ht : theta groupedB s ‖X‖ < 1) :
    familyNorm s (originalField R X a) ≤ nonlinearBudget groupedA groupedB s R ‖X‖ * ‖a‖ := by
  rw [originalField_norm_identity s R hs hR hsR X a ht]
  exact QSeries_norm_bound s R hs.le hR hsR X a ht

/-- Equation gg-budget-nonlinear-sum for the original QPoint field,with
the same analytic norm,constants,radii,and unit-bounded tangent direction. -/
theorem originalField_nonlinear_budget (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) (ha : ‖a‖ ≤ 1)
    (ht : theta groupedB s ‖X‖ < 1) :
    familyNorm s (originalField R X a) ≤ groupedA * s * ‖X‖^2 * (2 + s / (R - s)) *
      ((2 - theta groupedB s ‖X‖) / (1 - theta groupedB s ‖X‖)^2) := by
  rw [originalField_norm_identity s R hs hR hsR X a ht]
  exact QSeries_original_budget s R hs hR hsR X a ha ht

/-- Every original summable family is admitted:the record realization is
constructed,not supplied as an extra representation hypothesis. -/
theorem originalFamily_nonlinear_budget (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (F : Family) (hF : SummableFamily R F) (a : EuclideanSpace ℂ Index) (ha : ‖a‖ ≤ 1)
    (ht : theta groupedB s (familyNorm R F) < 1) :
    SummableFamily s (fun r => originalPointValue r (freeFields F) (scalarField F) a) ∧
      familyNorm s (fun r => originalPointValue r (freeFields F) (scalarField F) a) ≤
        groupedA * s * (familyNorm R F)^2 * (2 + s / (R - s)) *
          ((2 - theta groupedB s (familyNorm R F)) /
            (1 - theta groupedB s (familyNorm R F))^2) := by
  let X : Record R := ofFamily R hR.le F hF
  have hdecode : toFamily R X = F := toFamily_ofFamily R hR F hF
  have hnorm : ‖X‖ = familyNorm R F := by rw [norm_eq_original R hR,hdecode]
  have hfield : originalField R X a =
      (fun r => originalPointValue r (freeFields F) (scalarField F) a) := by
    unfold originalField
    rw [hdecode]
  have htX : theta groupedB s ‖X‖ < 1 := by rwa [hnorm]
  constructor
  · rw [← hfield]
    exact originalField_summable s R hs hR hsR X a htX
  · rw [← hfield,← hnorm]
    exact originalField_nonlinear_budget s R hs hR hsR X a ha htX

end ProjectiveTwistorEinsteinGerms.ActualQSeriesOriginalIdentification
end
