module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualCoefficientDifferenceSums
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGroupedCoefficientAnalytic
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualOriginalFieldUniformTail

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualQSeriesLipschitz

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualGroupedCoefficientAnalytic
open ActualAnalyticQSeries ActualRecordNonlinearMajorantSum ActualRecordDerivativeMajorantSum
open ActualIndependentWeightedCoefficient ActualCoefficientDifferenceSums ActualOriginalFieldUniformTail
open ActualRecordOriginalField ActualQSeriesOriginalIdentification
open scoped BigOperators ENNReal

/-- The full original ordered-degree/input difference majorant. -/
theorem differenceMass_total (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (X Y : Record R) (M : ℝ) (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M)
    (a : EuclideanSpace ℂ Index) (htM : theta groupedB s M < 1) :
    Summable (fun p : TermIndex => differenceMass s R X Y a p.2) ∧
      ∑' p : TermIndex, differenceMass s R X Y a p.2 ≤
        derivativeBudget groupedA groupedB s R M * ‖a‖ * ‖X-Y‖ := by
  have hd (n : ℕ) : Summable (differenceMass (d := n+2) s R X Y a) ∧
      ∑' j, differenceMass (d := n+2) s R X Y a j ≤
        derivativeCost groupedA groupedB s R M n * ‖a‖ * ‖X-Y‖ := by
    simpa only [Nat.add_sub_cancel] using differenceMass_sum s R hs hR hsR (n+2)
      (by omega) X Y M hX hY a
  have hM : 0 ≤ M := (norm_nonneg X).trans hX
  have ht0 : 0 ≤ theta groupedB s M :=
    mul_nonneg (mul_nonneg groupedB_pos.le (sq_nonneg s)) hM
  have hcost := derivativeCost_hasSum groupedA groupedB s R M hR hsR ht0 htM
  have houter := Summable.of_nonneg_of_le
    (fun n => tsum_nonneg (differenceMass_nonneg s R hs X Y a)) (fun n => (hd n).2)
    ((hcost.summable.mul_right ‖a‖).mul_right ‖X-Y‖)
  have ht := (summable_sigma_of_nonneg
    (fun p : TermIndex => differenceMass_nonneg s R hs X Y a p.2)).mpr ⟨fun n => (hd n).1,houter⟩
  refine ⟨ht,?_⟩
  rw [ht.tsum_sigma]
  refine (houter.tsum_le_tsum (fun n => (hd n).2)
    ((hcost.summable.mul_right ‖a‖).mul_right ‖X-Y‖)).trans_eq ?_
  rw [(hcost.summable.mul_right ‖a‖).tsum_mul_right,hcost.summable.tsum_mul_right,hcost.tsum_eq]

theorem coefficientPiece_difference_norm (s R : ℝ) (hs : 0 ≤ s) (X Y : Record R)
    (a : EuclideanSpace ℂ Index) (p : TermIndex) :
    ‖coefficientPiece s R X a p - coefficientPiece s R Y a p‖ = differenceMass s R X Y a p.2 := by
  have hr : independentPredecessor p.2 = predecessor p := by
    unfold independentPredecessor predecessor
    simp only [Nat.add_sub_cancel]
  unfold coefficientPiece differenceMass
  rw [hr,← lp.single_sub,← smul_sub,← map_sub,
    lp.norm_single (by norm_num : 0 < (1 : ℝ≥0∞)),norm_smul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg s hs _),fiber_norm]

/-- ACTUAL original nonlinear field input Lipschitz estimate in the same
Banach norm and on the SAME original strict theta domain. -/
theorem QSeries_input_Lipschitz (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (X Y : Record R) (M : ℝ) (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M)
    (a : EuclideanSpace ℂ Index) (htM : theta groupedB s M < 1) :
    ‖QSeries s R X a - QSeries s R Y a‖ ≤
      derivativeBudget groupedA groupedB s R M * ‖a‖ * ‖X-Y‖ := by
  have hx := (actual_coefficient_series_summable s R hs hR hsR X a
    ((theta_mono_mass s ‖X‖ M hX).trans_lt htM)).2
  have hy := (actual_coefficient_series_summable s R hs hR hsR Y a
    ((theta_mono_mass s ‖Y‖ M hY).trans_lt htM)).2
  have hm := differenceMass_total s R hs hR hsR X Y M hX hY a htM
  have hn : Summable (fun p : TermIndex => ‖coefficientPiece s R X a p - coefficientPiece s R Y a p‖) := by
    simpa only [coefficientPiece_difference_norm s R hs X Y a] using hm.1
  calc
    ‖QSeries s R X a - QSeries s R Y a‖ =
        ‖∑' p, (coefficientPiece s R X a p - coefficientPiece s R Y a p)‖ := by
      unfold QSeries
      rw [hx.tsum_sub hy]
    _ ≤ ∑' p, ‖coefficientPiece s R X a p - coefficientPiece s R Y a p‖ := norm_tsum_le_tsum_norm hn
    _ = ∑' p : TermIndex, differenceMass s R X Y a p.2 :=
      tsum_congr (coefficientPiece_difference_norm s R hs X Y a)
    _ ≤ _ := hm.2

theorem groupedCoefficient_direction_sub {d : ℕ} (j : Fin d → ℕ) (r : ℕ)
    (a b : EuclideanSpace ℂ Index) (V : ∀ i, GroupedInput (j i)) :
    groupedCoefficient j r (a-b) V = groupedCoefficient j r a V - groupedCoefficient j r b V := by
  have hadd := groupedCoefficient_direction_add j r (a-b) b V
  have hcancel : a-b+b = a := sub_add_cancel a b
  rw [hcancel] at hadd
  exact eq_sub_of_add_eq (a := groupedCoefficient j r (a-b) V)
    (b := groupedCoefficient j r a V) (c := groupedCoefficient j r b V) hadd.symm

theorem coefficientPiece_tangent_sub (s R : ℝ) (X : Record R) (a b : EuclideanSpace ℂ Index)
    (p : TermIndex) :
    coefficientPiece s R X (a-b) p = coefficientPiece s R X a p - coefficientPiece s R X b p := by
  unfold coefficientPiece
  rw [groupedCoefficient_direction_sub,← lp.single_sub,← smul_sub,← map_sub]

theorem QSeries_tangent_sub (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (htX : theta groupedB s ‖X‖ < 1) (a b : EuclideanSpace ℂ Index) :
    QSeries s R X a - QSeries s R X b = QSeries s R X (a-b) := by
  have ha := (actual_coefficient_series_summable s R hs hR hsR X a htX).2
  have hb := (actual_coefficient_series_summable s R hs hR hsR X b htX).2
  unfold QSeries
  rw [← ha.tsum_sub hb]
  exact tsum_congr (fun p => (coefficientPiece_tangent_sub s R X a b p).symm)

theorem QSeries_tangent_Lipschitz (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (M : ℝ) (hX : ‖X‖ ≤ M) (htM : theta groupedB s M < 1)
    (a b : EuclideanSpace ℂ Index) :
    ‖QSeries s R X a - QSeries s R X b‖ ≤ nonlinearBudget groupedA groupedB s R M * ‖a-b‖ := by
  have htX := (theta_mono_mass s ‖X‖ M hX).trans_lt htM
  rw [QSeries_tangent_sub s R hs hR hsR X htX a b]
  exact (QSeries_norm_bound s R hs hR hsR X (a-b) htX).trans
    (mul_le_mul_of_nonneg_right
      (nonlinearBudget_mono_mass s R ‖X‖ M hs hR hsR (norm_nonneg X) hX htM) (norm_nonneg _))

theorem original_derivativeBudget_nonneg (s R M : ℝ) (hs : 0 ≤ s) (hsR : s < R)
    (hM : 0 ≤ M) (htM : theta groupedB s M < 1) :
    0 ≤ derivativeBudget groupedA groupedB s R M := by
  have hA := groupedA_pos
  have hd : 0 < R-s := sub_pos.mpr hsR
  have htheta : 0 < 1-theta groupedB s M := sub_pos.mpr htM
  have hnum : 0 < 4-3*theta groupedB s M+(theta groupedB s M)^2 := by
    nlinarith [sq_nonneg (theta groupedB s M)]
  unfold derivativeBudget
  positivity

/-- Joint original input/tangent estimate with their separate ORIGINAL norms. -/
theorem QSeries_joint_Lipschitz (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (X Y : Record R) (M A : ℝ) (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M)
    (a b : EuclideanSpace ℂ Index) (ha : ‖a‖ ≤ A) (htM : theta groupedB s M < 1) :
    ‖QSeries s R X a - QSeries s R Y b‖ ≤
      derivativeBudget groupedA groupedB s R M * A * ‖X-Y‖ +
        nonlinearBudget groupedA groupedB s R M * ‖a-b‖ := by
  have hD := original_derivativeBudget_nonneg s R M hs hsR ((norm_nonneg X).trans hX) htM
  calc
    ‖QSeries s R X a - QSeries s R Y b‖ =
        ‖(QSeries s R X a - QSeries s R Y a)+(QSeries s R Y a-QSeries s R Y b)‖ := by
      congr 1
      abel
    _ ≤ ‖QSeries s R X a-QSeries s R Y a‖+‖QSeries s R Y a-QSeries s R Y b‖ := norm_add_le _ _
    _ ≤ derivativeBudget groupedA groupedB s R M * ‖a‖ * ‖X-Y‖ +
        nonlinearBudget groupedA groupedB s R M * ‖a-b‖ :=
      add_le_add (QSeries_input_Lipschitz s R hs hR hsR X Y M hX hY a htM)
        (QSeries_tangent_Lipschitz s R hs hR hsR Y M hY htM a b)
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hD) (norm_nonneg (X-Y))) le_rfl

/-- On the paper's POSITIVE output radius,the difference decodes exactly
to the difference of the EXISTING original QPoint fields. -/
theorem decoded_difference_original (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X Y : Record R) (a b : EuclideanSpace ℂ Index)
    (htX : theta groupedB s ‖X‖ < 1) (htY : theta groupedB s ‖Y‖ < 1) :
    toFamily s (QSeries s R X a-QSeries s R Y b) = originalField R X a-originalField R Y b := by
  funext r
  rw [toFamily_sub_apply,QSeries_originalField s R hs hR hsR X a htX,
    QSeries_originalField s R hs hR hsR Y b htY]
  rfl

theorem original_difference_norm (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X Y : Record R) (a b : EuclideanSpace ℂ Index)
    (htX : theta groupedB s ‖X‖ < 1) (htY : theta groupedB s ‖Y‖ < 1) :
    familyNorm s (originalField R X a-originalField R Y b) =
      ‖QSeries s R X a-QSeries s R Y b‖ := by
  rw [norm_eq_original s hs,decoded_difference_original s R hs hR hsR X Y a b htX htY]

theorem original_difference_summable (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X Y : Record R) (a b : EuclideanSpace ℂ Index)
    (htX : theta groupedB s ‖X‖ < 1) (htY : theta groupedB s ‖Y‖ < 1) :
    SummableFamily s (originalField R X a-originalField R Y b) := by
  rw [← decoded_difference_original s R hs hR hsR X Y a b htX htY]
  exact toFamily_summable s hs _

/-- Explicit original-field input Lipschitz wrapper,with exactly the
original weighted full-Hermitian sum norm and 0<s<R. -/
theorem originalField_input_Lipschitz (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X Y : Record R) (M : ℝ) (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M)
    (a : EuclideanSpace ℂ Index) (htM : theta groupedB s M < 1) :
    familyNorm s (originalField R X a-originalField R Y a) ≤
      derivativeBudget groupedA groupedB s R M * ‖a‖ * ‖X-Y‖ := by
  rw [original_difference_norm s R hs hR hsR X Y a a
    ((theta_mono_mass s ‖X‖ M hX).trans_lt htM) ((theta_mono_mass s ‖Y‖ M hY).trans_lt htM)]
  exact QSeries_input_Lipschitz s R hs.le hR hsR X Y M hX hY a htM

/-- Actual original-field joint input/tangent local Lipschitz estimate. -/
theorem originalField_joint_Lipschitz (s R : ℝ) (hs : 0 < s) (hR : 0 < R) (hsR : s < R)
    (X Y : Record R) (M A : ℝ) (hX : ‖X‖ ≤ M) (hY : ‖Y‖ ≤ M)
    (a b : EuclideanSpace ℂ Index) (ha : ‖a‖ ≤ A) (htM : theta groupedB s M < 1) :
    familyNorm s (originalField R X a-originalField R Y b) ≤
      derivativeBudget groupedA groupedB s R M * A * ‖X-Y‖ +
        nonlinearBudget groupedA groupedB s R M * ‖a-b‖ := by
  rw [original_difference_norm s R hs hR hsR X Y a b
    ((theta_mono_mass s ‖X‖ M hX).trans_lt htM) ((theta_mono_mass s ‖Y‖ M hY).trans_lt htM)]
  exact QSeries_joint_Lipschitz s R hs.le hR hsR X Y M A hX hY a b ha htM

end ProjectiveTwistorEinsteinGerms.ActualQSeriesLipschitz
end
