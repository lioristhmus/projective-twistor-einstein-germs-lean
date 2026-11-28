module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRecordOrderedInputSums
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualRecordNonlinearMajorantSum

open ActualGroupedAnalyticRecordSpace ActualGroupedWeightedCoefficient ActualRecordOrderedInputSums
open NormalizedQGroupedCoefficientBounds
open scoped BigOperators

def theta (b s M : ℝ) : ℝ := b * s^2 * M

def degreeKernel (t : ℝ) (n : ℕ) : ℝ := ((n + 2 : ℕ) : ℝ) * t^n

/-- The exact original degree-generating function,including theta=0. -/
theorem degreeKernel_hasSum (t : ℝ) (ht : 0 ≤ t) (ht1 : t < 1) :
    HasSum (degreeKernel t) ((2 - t) / (1 - t)^2) := by
  have hn : ‖t‖ < 1 := by simpa only [Real.norm_eq_abs,abs_of_nonneg ht] using ht1
  have h := (hasSum_coe_mul_geometric_of_norm_lt_one hn).add
    ((hasSum_geometric_of_lt_one ht ht1).mul_left (2 : ℝ))
  convert h using 1
  · funext n
    unfold degreeKernel
    push_cast
    ring
  · have hd : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
    field_simp [hd]
    ring

/-- The coefficient/rank-input majorant at actual degree d=n+2. -/
def degreeCost (A b s R M : ℝ) (n : ℕ) : ℝ :=
  A * b^n * s^(2 * (n + 2) - 3) * ((n + 2 : ℕ) : ℝ) *
    (2 + (s / R) / (1 - s / R)) * M^(n + 2)

theorem degreeCost_factorization (A b s R M : ℝ) (n : ℕ) :
    degreeCost A b s R M n =
      (A * s * M^2 * (2 + (s / R) / (1 - s / R))) * degreeKernel (theta b s M) n := by
  have he : 2 * (n + 2) - 3 = 2 * n + 1 := by omega
  unfold degreeCost degreeKernel theta
  rw [he,pow_add,pow_mul]
  simp only [mul_pow,pow_add,pow_one]
  ring

theorem radius_ratio_identity (s R : ℝ) (hR : 0 < R) (hsR : s < R) :
    (s / R) / (1 - s / R) = s / (R - s) := by
  have hq : s / R < 1 := (div_lt_one hR).2 hsR
  field_simp [hR.ne',(sub_pos.mpr hsR).ne',(sub_pos.mpr hq).ne']

/-- Exactly the manuscript RHS,without replacing the original constants. -/
def nonlinearBudget (A b s R M : ℝ) : ℝ :=
  A * s * M^2 * (2 + s / (R - s)) * ((2 - theta b s M) / (1 - theta b s M)^2)

theorem degreeCost_hasSum (A b s R M : ℝ) (hR : 0 < R) (hsR : s < R)
    (ht : 0 ≤ theta b s M) (ht1 : theta b s M < 1) :
    HasSum (degreeCost A b s R M) (nonlinearBudget A b s R M) := by
  have h := (degreeKernel_hasSum (theta b s M) ht ht1).mul_left
    (A * s * M^2 * (2 + (s / R) / (1 - s / R)))
  rw [funext (degreeCost_factorization A b s R M)]
  simpa only [nonlinearBudget,radius_ratio_identity s R hR hsR] using h

theorem actual_degree_hasSum (s R : ℝ) (hR : 0 < R) (hsR : s < R) (X : Record R)
    (ht1 : theta groupedB s ‖X‖ < 1) :
    HasSum (degreeCost groupedA groupedB s R ‖X‖) (nonlinearBudget groupedA groupedB s R ‖X‖) := by
  have ht : 0 ≤ theta groupedB s ‖X‖ :=
    mul_nonneg (mul_nonneg groupedB_pos.le (sq_nonneg s)) (norm_nonneg X)
  exact degreeCost_hasSum groupedA groupedB s R ‖X‖ hR hsR ht ht1

/-- The complete actual ordered-input majorant at degree n+2. -/
def orderedCost (s R : ℝ) (X : Record R) (n : ℕ) (j : Fin (n + 2) → ℕ) : ℝ :=
  (groupedA * groupedB^n * s^(2 * (n + 2) - 3)) *
    rankProduct (inputMass R X) (n + 2) (s / R) j

theorem orderedCost_nonneg (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (X : Record R)
    (n : ℕ) (j : Fin (n + 2) → ℕ) : 0 ≤ orderedCost s R X n j := by
  have ha := groupedA_pos
  have hb := groupedB_pos
  have hq : 0 ≤ s / R := div_nonneg hs hR.le
  have hp := orderedProduct_nonneg (inputMass R X) (inputMass_nonneg R hR.le X) (n + 2) j
  unfold orderedCost rankProduct
  positivity

theorem orderedCost_degree_sum (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (n : ℕ) :
    Summable (orderedCost s R X n) ∧
      ∑' j, orderedCost s R X n j ≤ degreeCost groupedA groupedB s R ‖X‖ n := by
  have hq : 0 ≤ s / R := div_nonneg hs hR.le
  have hq1 : s / R < 1 := (div_lt_one hR).2 hsR
  have hr := actual_input_rank_sum R hR X (n + 2) (by omega) (s / R) hq hq1
  let C := groupedA * groupedB^n * s^(2 * (n + 2) - 3)
  have hC : 0 ≤ C := by
    have ha := groupedA_pos
    have hb := groupedB_pos
    positivity
  refine ⟨hr.1.mul_left C,?_⟩
  change (∑' j, C * rankProduct (inputMass R X) (n + 2) (s / R) j) ≤ _
  rw [hr.1.tsum_mul_left]
  calc
    _ ≤ C * (((n + 2 : ℕ) : ℝ) * (2 + (s / R) / (1 - s / R)) * ‖X‖^(n + 2)) :=
      mul_le_mul_of_nonneg_left hr.2 hC
    _ = _ := by unfold C degreeCost; ring

/-- Summability and the exact closed bound over ALL degrees and ALL
ordered input lists of the actual record. No sum/moment hypothesis remains. -/
theorem actual_total_ordered_majorant (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (X : Record R) (ht1 : theta groupedB s ‖X‖ < 1) :
    Summable (fun p : Σ n : ℕ, Fin (n + 2) → ℕ => orderedCost s R X p.1 p.2) ∧
      (∑' p : Σ n : ℕ, Fin (n + 2) → ℕ, orderedCost s R X p.1 p.2) ≤
        nonlinearBudget groupedA groupedB s R ‖X‖ := by
  have hi (n : ℕ) := (orderedCost_degree_sum s R hs hR hsR X n).1
  have hb (n : ℕ) := (orderedCost_degree_sum s R hs hR hsR X n).2
  have ho := Summable.of_nonneg_of_le
    (fun n => tsum_nonneg (orderedCost_nonneg s R hs hR X n)) hb
    (actual_degree_hasSum s R hR hsR X ht1).summable
  have hj := (summable_sigma_of_nonneg
    (fun p : Σ n : ℕ, Fin (n + 2) → ℕ => orderedCost_nonneg s R hs hR X p.1 p.2)).2 ⟨hi,ho⟩
  refine ⟨hj,?_⟩
  rw [hj.tsum_sigma]
  exact (ho.tsum_le_tsum hb (actual_degree_hasSum s R hR hsR X ht1).summable).trans_eq
    (actual_degree_hasSum s R hR hsR X ht1).tsum_eq

end ProjectiveTwistorEinsteinGerms.ActualRecordNonlinearMajorantSum
end
