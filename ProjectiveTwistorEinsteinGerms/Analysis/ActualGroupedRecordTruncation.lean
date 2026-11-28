module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGroupedAnalyticRecordSpace
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualGroupedRecordTruncation

open ActualGroupedAnalyticRecordSpace NormalizedQGroupedInput
open scoped BigOperators ENNReal Topology

/-- Finite approximation in the exact Banach norm of the actual records. -/
def truncate (R : ℝ) (X : Record R) (N : ℕ) : Record R :=
  ∑ j ∈ Finset.range N, lp.single 1 j (encoded R X j)

theorem encoded_truncate (R : ℝ) (X : Record R) (N j : ℕ) :
    encoded R (truncate R X N) j = if j < N then encoded R X j else 0 := by
  change (∑ i ∈ Finset.range N, lp.single 1 i (encoded R X i)) j = _
  simp only [lp.coeFn_sum,Finset.sum_apply,lp.coeFn_single,Finset.sum_pi_single,Finset.mem_range]

/-- This truncates the SAME original positive/negative/scalar family componentwise.
No independent finite replacement field or diagonal restriction appears. -/
theorem toFamily_truncate (R : ℝ) (X : Record R) (N : ℕ) :
    toFamily R (truncate R X N) = fun j => if j < N then toFamily R X j else 0 := by
  funext j
  change (fiberEquiv j).symm ((weight R j : ℂ)⁻¹ • encoded R (truncate R X N) j) = _
  rw [encoded_truncate]
  split_ifs with h
  · rfl
  · rw [smul_zero,map_zero]

theorem norm_encoded_eq_term (R : ℝ) (hR : 0 < R) (X : Record R) (j : ℕ) :
    ‖encoded R X j‖ = weight R j * groupedNorm j (toFamily R X j) := by
  rw [← weightedFamily_toFamily R hR X j,norm_weightedFamily R hR.le]

theorem truncate_norm (R : ℝ) (hR : 0 < R) (X : Record R) (N : ℕ) :
    ‖truncate R X N‖ = finiteNorm R (toFamily R X) N := by
  have h := lp.norm_sum_single (p := 1) (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
    (fun j => encoded R X j) (Finset.range N)
  simp only [ENNReal.toReal_one,Real.rpow_one,norm_encoded_eq_term R hR X] at h
  simpa only [truncate,finiteNorm] using h

/-- Exact tail identity in the original manuscript norm. -/
theorem norm_sub_truncate (R : ℝ) (hR : 0 < R) (X : Record R) (N : ℕ) :
    ‖X - truncate R X N‖ = ‖X‖ - finiteNorm R (toFamily R X) N := by
  have h := lp.norm_compl_sum_single (p := 1) (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
    (encoded R X) (Finset.range N)
  simp only [ENNReal.toReal_one,Real.rpow_one,norm_encoded_eq_term R hR X] at h
  simpa only [truncate,finiteNorm,encoded] using h

theorem truncate_norm_le (R : ℝ) (hR : 0 < R) (X : Record R) (N : ℕ) :
    ‖truncate R X N‖ ≤ ‖X‖ := by
  have h := norm_nonneg (X - truncate R X N)
  rw [norm_sub_truncate R hR] at h
  rw [truncate_norm R hR]
  linarith

/-- Finite original records are norm-dense,not merely pointwise dense. -/
theorem truncate_tendsto (R : ℝ) (X : Record R) :
    Filter.Tendsto (fun N => truncate R X N) Filter.atTop (𝓝 X) := by
  exact (lp.hasSum_single (p := 1) (by norm_num) (encoded R X)).tendsto_sum_nat

theorem finiteNorm_tendsto (R : ℝ) (hR : 0 < R) (X : Record R) :
    Filter.Tendsto (fun N => finiteNorm R (toFamily R X) N) Filter.atTop (𝓝 ‖X‖) := by
  have h := (truncate_tendsto R X).norm
  simpa only [truncate_norm R hR] using h

end ProjectiveTwistorEinsteinGerms.ActualGroupedRecordTruncation
end
