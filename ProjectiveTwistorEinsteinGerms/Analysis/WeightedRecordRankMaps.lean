module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGroupedAnalyticRecordSpace

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.WeightedRecordRankMaps

open ActualGroupedAnalyticRecordSpace
open scoped BigOperators ENNReal

/-- Extract the original WEIGHTED rank coordinate;no unbounded physical decoder is used. -/
def rankRead (R : ℝ) (r : ℕ) : Record R →L[ℂ] Fiber r := lp.evalCLM ℂ Fiber 1 r

theorem rankRead_bound (R : ℝ) (r : ℕ) (X : Record R) : ‖rankRead R r X‖ ≤ ‖X‖ :=
  lp.norm_apply_le_norm (by norm_num : (1 : ℝ≥0∞) ≠ 0) X r

theorem rankRead_norm_le (R : ℝ) (r : ℕ) : ‖rankRead R r‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro X
  simpa only [one_mul] using rankRead_bound R r X

def rankInsert (t : ℝ) (r : ℕ) : Fiber r →L[ℂ] Record t :=
  lp.singleContinuousLinearMap ℂ Fiber 1 r

theorem rankInsert_norm_apply (t : ℝ) (r : ℕ) (V : Fiber r) :
    ‖rankInsert t r V‖ = ‖V‖ := lp.norm_single (by norm_num : 0 < (1 : ℝ≥0∞)) r V

theorem rankInsert_norm_le (t : ℝ) (r : ℕ) : ‖rankInsert t r‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro V
  rw [rankInsert_norm_apply, one_mul]

/-- Exact ratio of the ORIGINAL factorial/radius weights;the factorial cancels once. -/
theorem radius_ratio_weight (R t : ℝ) (hR : 0 < R) (r : ℕ) :
    (t/R)^r * weight R r = weight t r := by
  unfold weight
  rw [div_pow]
  field_simp [pow_ne_zero r hR.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)]

/-- Insert a weighted source-rank output in the true target radius. -/
def radiusInsert (R t : ℝ) (r : ℕ) : Fiber r →L[ℂ] Record t :=
  (((t/R)^r : ℝ) : ℂ) • rankInsert t r

theorem radiusInsert_norm_apply (R t : ℝ) (hR : 0 < R) (ht : 0 ≤ t) (r : ℕ) (V : Fiber r) :
    ‖radiusInsert R t r V‖ = (t/R)^r * ‖V‖ := by
  change ‖(((t/R)^r : ℝ) : ℂ) • rankInsert t r V‖ = _
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (div_nonneg ht hR.le) r), rankInsert_norm_apply]

theorem radiusInsert_norm_le (R t : ℝ) (hR : 0 < R) (ht : 0 ≤ t) (r : ℕ) :
    ‖radiusInsert R t r‖ ≤ (t/R)^r := by
  apply ContinuousLinearMap.opNorm_le_bound _ (pow_nonneg (div_nonneg ht hR.le) r)
  intro V
  exact le_of_eq (radiusInsert_norm_apply R t hR ht r V)

/-- Exact original physical rank,without changing its full-Hermitian norm or weight. -/
theorem rankRead_toFamily (R : ℝ) (hR : 0 < R) (r : ℕ) (X : Record R) :
    rankRead R r X = (weight R r : ℂ) • fiberEquiv r (toFamily R X r) := by
  exact (weightedFamily_toFamily R hR X r).symm

theorem radiusInsert_weighted (R t : ℝ) (hR : 0 < R) (r : ℕ) (V : Fiber r) :
    radiusInsert R t r ((weight R r : ℂ) • V) =
      lp.single 1 r ((weight t r : ℂ) • V) := by
  change (((t/R)^r : ℝ) : ℂ) • (lp.single 1 r ((weight R r : ℂ) • V)) = _
  rw [← lp.single_smul, smul_smul]
  have h : ((((t/R)^r : ℝ) : ℂ) * (weight R r : ℂ)) = (weight t r : ℂ) := by
    exact_mod_cast radius_ratio_weight R t hR r
  rw [h]

end ProjectiveTwistorEinsteinGerms.WeightedRecordRankMaps
