module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRecordNonlinearMajorantSum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualAnalyticQSeries

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualGroupedWeightedCoefficient
open ActualRecordOrderedInputSums ActualRecordNonlinearMajorantSum
open scoped BigOperators ENNReal

abbrev TermIndex := Σ n : ℕ, Fin (n + 2) → ℕ

/-- Positive output rank is k+2d-3=(k+2n)+1,d=n+2. -/
def predecessor (p : TermIndex) : ℕ := (∑ i, p.2 i) + 2 * p.1

/-- One ACTUAL original grouped coefficient placed in its physical output
rank,with the original analytic weight. No representation/field is assumed. -/
def coefficientPiece (s R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index)
    (p : TermIndex) : Record s :=
  lp.single 1 (predecessor p + 1)
    ((weight s (predecessor p + 1) : ℂ) • fiberEquiv (predecessor p + 1)
      (groupedCoefficient p.2 (predecessor p + 1) a (fun i => toFamily R X (p.2 i))))

theorem coefficientPiece_norm (s R : ℝ) (hs : 0 ≤ s) (X : Record R)
    (a : EuclideanSpace ℂ Index) (p : TermIndex) :
    ‖coefficientPiece s R X a p‖ = weight s (predecessor p + 1) *
      groupedNorm (predecessor p + 1)
        (groupedCoefficient p.2 (predecessor p + 1) a (fun i => toFamily R X (p.2 i))) := by
  unfold coefficientPiece
  rw [lp.norm_single (by norm_num : 0 < (1 : ℝ≥0∞)),norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg s hs _),fiber_norm]

theorem coefficientPiece_norm_le (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (X : Record R)
    (a : EuclideanSpace ℂ Index) (p : TermIndex) :
    ‖coefficientPiece s R X a p‖ ≤ orderedCost s R X p.1 p.2 * ‖a‖ := by
  rw [coefficientPiece_norm s R hs]
  have hw : (∑ i, p.2 i) + 2 * (p.1 + 2) = (predecessor p + 1) + 3 := by
    unfold predecessor
    omega
  have h := actual_record_coefficient_majorant p.2 (predecessor p) (by omega) hw s R hs hR X a
  refine h.trans_eq ?_
  have hr : predecessor p + 1 = (∑ i, p.2 i) + (2 * (p.1 + 2) - 3) := by
    unfold predecessor
    omega
  rw [hr]
  unfold orderedCost rankProduct orderedProduct
  simp only [Nat.add_sub_cancel]
  ring

/-- Absolute convergence in the ACTUAL smaller-radius Banach record space,
over every degree and ordered input list,including zero input/direction. -/
theorem actual_coefficient_series_summable (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) (ht1 : theta groupedB s ‖X‖ < 1) :
    Summable (fun p => ‖coefficientPiece s R X a p‖) ∧ Summable (coefficientPiece s R X a) := by
  have h := (actual_total_ordered_majorant s R hs hR hsR X ht1).1
  have hn := Summable.of_nonneg_of_le (fun p => norm_nonneg (coefficientPiece s R X a p))
    (coefficientPiece_norm_le s R hs hR X a) (h.mul_right ‖a‖)
  exact ⟨hn,hn.of_norm⟩

/-- Convergent Banach-valued series of the ACTUAL original coefficients.
Identification of its component sum with the existing original polynomial
field is a separate endpoint;it is not added as an assumed fidelity field. -/
def QSeries (s R : ℝ) (X : Record R) (a : EuclideanSpace ℂ Index) : Record s :=
  ∑' p, coefficientPiece s R X a p

theorem QSeries_norm_bound (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) (ht1 : theta groupedB s ‖X‖ < 1) :
    ‖QSeries s R X a‖ ≤ nonlinearBudget groupedA groupedB s R ‖X‖ * ‖a‖ := by
  have hm := actual_total_ordered_majorant s R hs hR hsR X ht1
  have hn := (actual_coefficient_series_summable s R hs hR hsR X a ht1).1
  calc
    ‖QSeries s R X a‖ ≤ ∑' p, ‖coefficientPiece s R X a p‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' p : TermIndex, orderedCost s R X p.1 p.2 * ‖a‖ :=
      hn.tsum_le_tsum (coefficientPiece_norm_le s R hs hR X a) (hm.1.mul_right ‖a‖)
    _ = (∑' p : TermIndex, orderedCost s R X p.1 p.2) * ‖a‖ := hm.1.tsum_mul_right ‖a‖
    _ ≤ nonlinearBudget groupedA groupedB s R ‖X‖ * ‖a‖ :=
      mul_le_mul_of_nonneg_right hm.2 (norm_nonneg a)

/-- The manuscript's EXACT nonlinear budget for a unit-bounded original
tangent direction,retaining the same a0,b0,radii and original record norm. -/
theorem QSeries_original_budget (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (a : EuclideanSpace ℂ Index) (ha : ‖a‖ ≤ 1)
    (ht1 : theta groupedB s ‖X‖ < 1) :
    ‖QSeries s R X a‖ ≤ groupedA * s * ‖X‖^2 * (2 + s / (R - s)) *
      ((2 - theta groupedB s ‖X‖) / (1 - theta groupedB s ‖X‖)^2) := by
  have hm := actual_total_ordered_majorant s R hs.le hR hsR X ht1
  have hB : 0 ≤ nonlinearBudget groupedA groupedB s R ‖X‖ :=
    (tsum_nonneg (fun p : TermIndex => orderedCost_nonneg s R hs.le hR X p.1 p.2)).trans hm.2
  exact (QSeries_norm_bound s R hs.le hR hsR X a ht1).trans (mul_le_of_le_one_right hB ha)

end ProjectiveTwistorEinsteinGerms.ActualAnalyticQSeries
end
