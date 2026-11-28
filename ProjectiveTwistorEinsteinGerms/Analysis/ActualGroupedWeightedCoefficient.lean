module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGroupedAnalyticRecordSpace
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedQGroupedCoefficientBounds

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualGroupedWeightedCoefficient

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace
open scoped BigOperators

/-- The original c_j=R^j*||X_j||/j!,on the ACTUAL analytic record. -/
def inputMass (R : ℝ) (X : Record R) (j : ℕ) : ℝ :=
  weight R j * groupedNorm j (toFamily R X j)

theorem inputMass_nonneg (R : ℝ) (hR : 0 ≤ R) (X : Record R) (j : ℕ) :
    0 ≤ inputMass R X j :=
  mul_nonneg (weight_nonneg R hR j) (groupedNorm_nonneg _ _)

theorem inputMass_summable (R : ℝ) (hR : 0 < R) (X : Record R) :
    Summable (inputMass R X) := toFamily_summable R hR X

theorem inputMass_tsum (R : ℝ) (hR : 0 < R) (X : Record R) :
    ∑' j, inputMass R X j = ‖X‖ := (norm_eq_original R hR X).symm

/-- Factorials and all ordered input multiplicities are preserved exactly. -/
theorem inputMass_product {d : ℕ} (R : ℝ) (X : Record R) (j : Fin d → ℕ) :
    (∏ i, inputMass R X (j i)) =
      R^(∑ i, j i) / orderFactorial j * ∏ i, groupedNorm (j i) (toFamily R X (j i)) := by
  unfold inputMass weight orderFactorial
  rw [Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]

/-- The actual coefficient bound after multiplication by the exact output
weight s^r/r!. The original output factorial cancels with no loss. -/
theorem actual_weighted_coefficient_bound {d : ℕ} (j : Fin d → ℕ) (r : ℕ)
    (hd : 2 ≤ d) (hw : (∑ i, j i) + 2 * d = (r + 1) + 3)
    (s : ℝ) (hs : 0 ≤ s) (a : EuclideanSpace ℂ Index)
    (V : ∀ i, GroupedInput (j i)) :
    weight s (r + 1) * groupedNorm (r + 1) (groupedCoefficient j (r + 1) a V) ≤
      groupedA * groupedB^(d - 2) * ((r + 1 : ℕ) : ℝ) * s^(r + 1) /
        orderFactorial j * ‖a‖ * ∏ i, groupedNorm (j i) (V i) := by
  calc
    _ ≤ weight s (r + 1) * (groupedBudget j r * ‖a‖ * ∏ i, groupedNorm (j i) (V i)) :=
      mul_le_mul_of_nonneg_left (grouped_full_input_bound j r hd hw a V) (weight_nonneg s hs _)
    _ = _ := by
      unfold weight groupedBudget
      have hf : ((r + 1).factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r + 1)
      field_simp [hf,(orderFactorial_pos j).ne']

/-- The actual coefficient's input-order/radius normalization. The rank
identity r=k+2d-3 is derived from its original support,not assumed anew. -/
theorem actual_record_coefficient_majorant {d : ℕ} (j : Fin d → ℕ) (r : ℕ)
    (hd : 2 ≤ d) (hw : (∑ i, j i) + 2 * d = (r + 1) + 3)
    (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (X : Record R)
    (a : EuclideanSpace ℂ Index) :
    weight s (r + 1) * groupedNorm (r + 1)
      (groupedCoefficient j (r + 1) a (fun i => toFamily R X (j i))) ≤
      groupedA * groupedB^(d - 2) * ((r + 1 : ℕ) : ℝ) * s^(2 * d - 3) *
        (s / R)^(∑ i, j i) * ‖a‖ * ∏ i, inputMass R X (j i) := by
  have hr : r + 1 = (2 * d - 3) + (∑ i, j i) := by omega
  refine (actual_weighted_coefficient_bound j r hd hw s hs a
    (fun i => toFamily R X (j i))).trans_eq ?_
  rw [inputMass_product,div_pow]
  have hp : s^(r + 1) = s^(2 * d - 3) * s^(∑ i, j i) := by rw [hr,pow_add]
  rw [hp]
  field_simp [(pow_ne_zero _ hR.ne'),(orderFactorial_pos j).ne']

end ProjectiveTwistorEinsteinGerms.ActualGroupedWeightedCoefficient
end
