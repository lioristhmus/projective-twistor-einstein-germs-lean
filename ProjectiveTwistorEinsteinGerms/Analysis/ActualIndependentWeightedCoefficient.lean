module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRecordIndependentInputSums

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualIndependentWeightedCoefficient

open FixedTangent Spinor NormalizedQGroupedInput NormalizedQGroupedCoefficientBounds
open ActualGroupedAnalyticRecordSpace ActualGroupedWeightedCoefficient
open ActualRecordIndependentInputSums
open scoped BigOperators

theorem independent_inputMass_product {d : ℕ} (R : ℝ) (V : Fin d → Record R) (j : Fin d → ℕ) :
    (∏ i, inputMass R (V i) (j i)) = R^(∑ i, j i) / orderFactorial j *
      ∏ i, groupedNorm (j i) (toFamily R (V i) (j i)) := by
  unfold inputMass weight orderFactorial
  rw [Finset.prod_mul_distrib,Finset.prod_div_distrib,Finset.prod_pow_eq_pow_sum]

/-- The ORIGINAL coefficient estimate on independent ACTUAL analytic records. -/
theorem actual_independent_coefficient_majorant {d : ℕ} (j : Fin d → ℕ) (r : ℕ)
    (hd : 2 ≤ d) (hw : (∑ i, j i)+2*d=(r+1)+3) (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R)
    (V : Fin d → Record R) (a : EuclideanSpace ℂ Index) :
    weight s (r+1) * groupedNorm (r+1)
      (groupedCoefficient j (r+1) a (fun i => toFamily R (V i) (j i))) ≤
      groupedA * groupedB^(d-2) * ((r+1 : ℕ) : ℝ) * s^(2*d-3) *
        (s/R)^(∑ i, j i) * ‖a‖ * ∏ i, inputMass R (V i) (j i) := by
  have hr : r+1=(2*d-3)+(∑ i, j i) := by omega
  refine (actual_weighted_coefficient_bound j r hd hw s hs a
    (fun i => toFamily R (V i) (j i))).trans_eq ?_
  rw [independent_inputMass_product,div_pow]
  have hp : s^(r+1)=s^(2*d-3)*s^(∑ i, j i) := by rw [hr,pow_add]
  rw [hp]
  field_simp [pow_ne_zero _ hR.ne',(orderFactorial_pos j).ne']

def independentPredecessor {d : ℕ} (j : Fin d → ℕ) : ℕ := (∑ i, j i)+2*(d-2)

def rankConstant (s : ℝ) (d : ℕ) : ℝ := groupedA * groupedB^(d-2) * s^(2*d-3)

theorem rankConstant_nonneg (s : ℝ) (hs : 0 ≤ s) (d : ℕ) : 0 ≤ rankConstant s d := by
  have hA := groupedA_pos
  have hB := groupedB_pos
  unfold rankConstant
  positivity

def independentCost {d : ℕ} (s R : ℝ) (V : Fin d → Record R) (j : Fin d → ℕ) : ℝ :=
  rankConstant s d * independentRank (fun i => inputMass R (V i)) (s/R) j

theorem independentCost_nonneg {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R)
    (V : Fin d → Record R) (j : Fin d → ℕ) : 0 ≤ independentCost s R V j := by
  have hp := independentProduct_nonneg (fun i => inputMass R (V i))
    (fun i => inputMass_nonneg R hR.le (V i)) j
  have hq : 0 ≤ s/R := div_nonneg hs hR.le
  unfold independentCost independentRank
  exact mul_nonneg (rankConstant_nonneg s hs d)
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq _)) hp)

theorem independentCost_sum {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R) (hsR : s < R)
    (V : Fin d → Record R) (hd : 2 ≤ d) :
    Summable (independentCost s R V) ∧ ∑' j, independentCost s R V j ≤
      rankConstant s d * ((d : ℝ)*(2+(s/R)/(1-s/R))*(∏ i, ‖V i‖)) := by
  have h := actual_independent_rank_sum R hR d V hd (s/R) (div_nonneg hs hR.le)
    ((div_lt_one hR).mpr hsR)
  refine ⟨h.1.mul_left _,?_⟩
  change (∑' j, rankConstant s d * independentRank (fun i => inputMass R (V i)) (s/R) j) ≤ _
  rw [h.1.tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h.2 (rankConstant_nonneg s hs d)

theorem independentCost_one_slot_sum {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R)
    (hsR : s < R) (V : Fin d → Record R) (hd : 2 ≤ d) (i : Fin d) (M : ℝ)
    (hV : ∀ k, k ≠ i → ‖V k‖ ≤ M) :
    Summable (independentCost s R V) ∧ ∑' j, independentCost s R V j ≤
      rankConstant s d * ((d : ℝ)*(2+(s/R)/(1-s/R))*(‖V i‖*M^(d-1))) := by
  have h := actual_one_slot_rank_sum R hR d V hd i M hV (s/R) (div_nonneg hs hR.le)
    ((div_lt_one hR).mpr hsR)
  refine ⟨h.1.mul_left _,?_⟩
  change (∑' j, rankConstant s d * independentRank (fun k => inputMass R (V k)) (s/R) j) ≤ _
  rw [h.1.tsum_mul_left]
  exact mul_le_mul_of_nonneg_left h.2 (rankConstant_nonneg s hs d)

/-- The actual weighted full-Hermitian norm of each independent coefficient,
at its original output rank. No replacement field is defined. -/
def independentCoefficientMass {d : ℕ} (s R : ℝ) (V : Fin d → Record R)
    (a : EuclideanSpace ℂ Index) (j : Fin d → ℕ) : ℝ :=
  weight s (independentPredecessor j+1) * groupedNorm (independentPredecessor j+1)
    (groupedCoefficient j (independentPredecessor j+1) a (fun i => toFamily R (V i) (j i)))

theorem independentCoefficientMass_nonneg {d : ℕ} (s R : ℝ) (hs : 0 ≤ s)
    (V : Fin d → Record R) (a : EuclideanSpace ℂ Index) (j : Fin d → ℕ) :
    0 ≤ independentCoefficientMass s R V a j :=
  mul_nonneg (weight_nonneg s hs _) (groupedNorm_nonneg _ _)

theorem independentCoefficientMass_le {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R)
    (V : Fin d → Record R) (hd : 2 ≤ d) (a : EuclideanSpace ℂ Index) (j : Fin d → ℕ) :
    independentCoefficientMass s R V a j ≤ independentCost s R V j * ‖a‖ := by
  have hw : (∑ i, j i)+2*d=(independentPredecessor j+1)+3 := by
    unfold independentPredecessor
    omega
  refine (actual_independent_coefficient_majorant j (independentPredecessor j)
    hd hw s R hs hR V a).trans_eq ?_
  have hr : independentPredecessor j+1=(∑ i, j i)+(2*d-3) := by
    unfold independentPredecessor
    omega
  unfold independentCost rankConstant independentRank independentProduct
  rw [hr]
  ring

/-- Absolute coefficient norm sum for all original ordered input labels. -/
theorem actual_independent_coefficient_sum {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R)
    (hsR : s < R) (V : Fin d → Record R) (hd : 2 ≤ d) (a : EuclideanSpace ℂ Index) :
    Summable (independentCoefficientMass s R V a) ∧
      ∑' j, independentCoefficientMass s R V a j ≤
        rankConstant s d * ((d : ℝ)*(2+(s/R)/(1-s/R))*(∏ i, ‖V i‖)) * ‖a‖ := by
  have hc := independentCost_sum s R hs hR hsR V hd
  have hn := Summable.of_nonneg_of_le (independentCoefficientMass_nonneg s R hs V a)
    (independentCoefficientMass_le s R hs hR V hd a) (hc.1.mul_right ‖a‖)
  refine ⟨hn,?_⟩
  calc
    _ ≤ ∑' j, independentCost s R V j * ‖a‖ :=
      hn.tsum_le_tsum (independentCoefficientMass_le s R hs hR V hd a) (hc.1.mul_right ‖a‖)
    _ = (∑' j, independentCost s R V j) * ‖a‖ := hc.1.tsum_mul_right _
    _ ≤ _ := mul_le_mul_of_nonneg_right hc.2 (norm_nonneg a)

/-- Actual original coefficient bound with one variation slot;other
positions remain independent original X/Y records of norm at most M. -/
theorem actual_one_slot_coefficient_sum {d : ℕ} (s R : ℝ) (hs : 0 ≤ s) (hR : 0 < R)
    (hsR : s < R) (V : Fin d → Record R) (hd : 2 ≤ d) (i : Fin d) (M : ℝ)
    (hV : ∀ k, k ≠ i → ‖V k‖ ≤ M) (a : EuclideanSpace ℂ Index) :
    Summable (independentCoefficientMass s R V a) ∧
      ∑' j, independentCoefficientMass s R V a j ≤
        rankConstant s d * ((d : ℝ)*(2+(s/R)/(1-s/R))*(‖V i‖*M^(d-1))) * ‖a‖ := by
  have hc := independentCost_one_slot_sum s R hs hR hsR V hd i M hV
  have hn := Summable.of_nonneg_of_le (independentCoefficientMass_nonneg s R hs V a)
    (independentCoefficientMass_le s R hs hR V hd a) (hc.1.mul_right ‖a‖)
  refine ⟨hn,?_⟩
  calc
    _ ≤ ∑' j, independentCost s R V j * ‖a‖ :=
      hn.tsum_le_tsum (independentCoefficientMass_le s R hs hR V hd a) (hc.1.mul_right ‖a‖)
    _ = (∑' j, independentCost s R V j) * ‖a‖ := hc.1.tsum_mul_right _
    _ ≤ _ := mul_le_mul_of_nonneg_right hc.2 (norm_nonneg a)

end ProjectiveTwistorEinsteinGerms.ActualIndependentWeightedCoefficient
end
