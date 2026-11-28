module

public import ProjectiveTwistorEinsteinGerms.Analysis.CharacteristicScalarPDE
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BivariateScalarTaylor

open Finset Metric ActualScalarCharacteristicField CharacteristicInitializedFlow
open CharacteristicInitialPointInverse CharacteristicInverseDomain NormalizedQGroupedCoefficientBounds
open scoped BigOperators NNReal ENNReal

def binaryInput {n : ℕ} (s : Finset (Fin n)) (i : Fin n) : PhaseSpace :=
  if i ∈ s then (1,0) else (0,1)

def homogeneousCoefficient (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (n k : ℕ) : ℂ :=
  ∑ s ∈ (univ : Finset (Fin n)).powersetCard k, p n (binaryInput s)

/-- Ordinary coefficients:every ordered binary choice is included exactly once. -/
def coefficient (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (k r : ℕ) : ℂ :=
  homogeneousCoefficient p (k+r) k

theorem coefficient_on_diagonal (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (n k : ℕ) (hk : k ≤ n) :
    coefficient p k (n-k) = homogeneousCoefficient p n k := by
  simp only [coefficient,Nat.add_sub_of_le hk]

theorem binaryInput_norm {n : ℕ} (s : Finset (Fin n)) (i : Fin n) : ‖binaryInput s i‖ = 1 := by
  by_cases h : i ∈ s <;> simp [binaryInput,h,Prod.norm_def]

theorem binary_evaluation_norm (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (n : ℕ) (s : Finset (Fin n)) :
    ‖p n (binaryInput s)‖ ≤ ‖p n‖ := by
  simpa only [binaryInput_norm,prod_const_one,mul_one] using (p n).le_opNorm (binaryInput s)

theorem binary_weight_product {n : ℕ} (s : Finset (Fin n)) (tau z : ℂ) :
    (∏ i : Fin n, if i ∈ s then tau else z) = tau^s.card*z^(n-s.card) := by
  rw [Finset.prod_ite]
  simp only [filter_mem_eq_inter,univ_inter,prod_const]
  have hc : ((univ : Finset (Fin n)).filter (fun i => i ∉ s)).card = n-s.card := by
    rw [← sdiff_eq_filter,card_sdiff_of_subset (subset_univ s),card_univ,Fintype.card_fin]
  rw [hc]

theorem weighted_binary_evaluation (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (n : ℕ)
    (s : Finset (Fin n)) (tau z : ℂ) :
    p n (s.piecewise (fun _ => ((tau,0) : PhaseSpace)) (fun _ => (0,z))) =
      tau^s.card*z^(n-s.card)*p n (binaryInput s) := by
  have hi : s.piecewise (fun _ => ((tau,0) : PhaseSpace)) (fun _ => (0,z)) =
      (fun i => (if i ∈ s then tau else z) • binaryInput s i) := by
    funext i
    by_cases h : i ∈ s <;> simp [Finset.piecewise,binaryInput,h]
  rw [hi]
  simpa only [ContinuousMultilinearMap.coe_coe,binary_weight_product,smul_eq_mul] using!
    (p n).toMultilinearMap.map_smul_univ (fun i => if i ∈ s then tau else z) (binaryInput s)

theorem homogeneous_expansion (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (n : ℕ) (tau z : ℂ) :
    p n (fun _ => (tau,z)) =
      ∑ k ∈ range (n+1), coefficient p k (n-k)*tau^k*z^(n-k) := by
  have hadd := (p n).toMultilinearMap.map_add_univ
    (fun _ => ((tau,0) : PhaseSpace)) (fun _ => (0,z))
  have hstart : p n (fun _ => (tau,z)) =
      ∑ s : Finset (Fin n), tau^s.card*z^(n-s.card)*p n (binaryInput s) := by
    simpa only [ContinuousMultilinearMap.coe_coe,Pi.add_def,Prod.mk_add_mk,add_zero,zero_add,
      weighted_binary_evaluation] using! hadd
  rw [hstart]
  have hgroup := Finset.sum_powerset (univ : Finset (Fin n))
    (fun s => tau^s.card*z^(n-s.card)*p n (binaryInput s))
  simp only [powerset_univ,card_univ,Fintype.card_fin] at hgroup
  rw [hgroup]
  apply sum_congr rfl
  intro k hk
  rw [coefficient_on_diagonal p n k (Nat.le_of_lt_succ (mem_range.mp hk))]
  unfold homogeneousCoefficient
  rw [sum_mul,sum_mul]
  apply sum_congr rfl
  intro s hs
  rw [(mem_powersetCard.mp hs).2]
  ring

theorem homogeneous_coefficient_norm (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (n k : ℕ) :
    ‖homogeneousCoefficient p n k‖ ≤ (n.choose k : ℝ)*‖p n‖ := by
  unfold homogeneousCoefficient
  calc
    ‖∑ s ∈ (univ : Finset (Fin n)).powersetCard k, p n (binaryInput s)‖ ≤
        ∑ s ∈ (univ : Finset (Fin n)).powersetCard k, ‖p n (binaryInput s)‖ := norm_sum_le _ _
    _ ≤ ∑ _s ∈ (univ : Finset (Fin n)).powersetCard k, ‖p n‖ :=
      sum_le_sum (fun s _ => binary_evaluation_norm p n s)
    _ = (n.choose k : ℝ)*‖p n‖ := by simp [card_powersetCard]

theorem degree_absolute_bound (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (n : ℕ)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (∑ k ∈ range (n+1), ‖coefficient p k (n-k)‖*x^k*y^(n-k)) ≤ ‖p n‖*(x+y)^n := by
  calc
    _ ≤ ∑ k ∈ range (n+1), ((n.choose k : ℝ)*‖p n‖)*x^k*y^(n-k) := by
      apply sum_le_sum
      intro k hk
      rw [coefficient_on_diagonal p n k (Nat.le_of_lt_succ (mem_range.mp hk))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (homogeneous_coefficient_norm p n k) (pow_nonneg hx k))
        (pow_nonneg hy (n-k))
    _ = ‖p n‖*(x+y)^n := by
      rw [add_pow,mul_sum]
      apply sum_congr rfl
      intro k _
      ring

theorem degree_absolute_summable (p : FormalMultilinearSeries ℂ PhaseSpace ℂ) (x y : ℝ≥0)
    (h : ((x+y : ℝ≥0) : ℝ≥0∞) < p.radius) :
    Summable (fun n => ∑ k ∈ range (n+1), ‖coefficient p k (n-k)‖*(x : ℝ)^k*(y : ℝ)^(n-k)) := by
  apply Summable.of_nonneg_of_le (fun n => sum_nonneg (fun k _ => by positivity))
    (fun n => degree_absolute_bound p n (x : ℝ) (y : ℝ) x.coe_nonneg y.coe_nonneg)
  simpa only [NNReal.coe_add] using p.summable_norm_mul_pow h

theorem actual_scalar_analyticAt_zero (A M R : ℝ) :
    AnalyticAt ℂ (scalarSolution A M R) ((0,0) : PhaseSpace) := by
  have hi := inverse_analyticAt_zero A groupedA groupedB M R
  have hp0 : initialPoint A groupedA groupedB M R (0,0) = 0 :=
    congrArg Prod.snd (inverse_zero A groupedA groupedB M R)
  have hf : AnalyticAt ℂ (flow A groupedA groupedB M R)
      (0,initialPoint A groupedA groupedB M R (0,0)) := by
    rw [hp0]
    exact flow_analyticAt_zero A groupedA groupedB M R
  have hj : AnalyticAt ℂ (fun u : PhaseSpace => (u.1,initialPoint A groupedA groupedB M R u)) (0,0) :=
    analyticAt_fst.prod (analyticAt_snd.comp hi)
  have hh := hf.comp (f := fun u : PhaseSpace => (u.1,initialPoint A groupedA groupedB M R u))
    (x := ((0,0) : PhaseSpace)) hj
  simpa [scalarSolution,Function.comp_def] using! (analyticAt_snd.comp hh)

def actualSeries (A M R : ℝ) : FormalMultilinearSeries ℂ PhaseSpace ℂ :=
  Classical.choose (actual_scalar_analyticAt_zero A M R)

theorem hasFPowerSeries_actualSeries (A M R : ℝ) :
    HasFPowerSeriesAt (scalarSolution A M R) (actualSeries A M R) ((0,0) : PhaseSpace) :=
  Classical.choose_spec (actual_scalar_analyticAt_zero A M R)

def actualCoefficient (A M R : ℝ) (k r : ℕ) : ℂ := coefficient (actualSeries A M R) k r

/-- Genuine positive convergence domain of the actual coefficients,not an assumed formal solution. -/
theorem actual_coefficient_expansion (A M R : ℝ) :
    ∃ r : ℝ≥0, 0 < r ∧ ∀ tau z : ℂ, ‖tau‖+‖z‖ < (r : ℝ) →
      Summable (fun n => ∑ k ∈ range (n+1), ‖actualCoefficient A M R k (n-k)‖*‖tau‖^k*‖z‖^(n-k)) ∧
      HasSum (fun n => ∑ k ∈ range (n+1), actualCoefficient A M R k (n-k)*tau^k*z^(n-k))
        (scalarSolution A M R (tau,z)) := by
  obtain ⟨radius,hp⟩ := hasFPowerSeries_actualSeries A M R
  obtain ⟨r,hr,hradius⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hrpos : 0 < r := by simpa only [ENNReal.coe_pos] using hr
  refine ⟨r,hrpos,?_⟩
  intro tau z hnorm
  have hnn : ‖tau‖₊+‖z‖₊ < r := hnorm
  have hsmall : ((‖tau‖₊+‖z‖₊ : ℝ≥0) : ℝ≥0∞) < (actualSeries A M R).radius :=
    (ENNReal.coe_lt_coe.mpr hnn).trans (hradius.trans_le hp.r_le)
  have hs := degree_absolute_summable (actualSeries A M R) ‖tau‖₊ ‖z‖₊ hsmall
  have hmax : ‖((tau,z) : PhaseSpace)‖₊ < r := by
    change max ‖tau‖ ‖z‖ < (r : ℝ)
    exact max_lt (by linarith [norm_nonneg z]) (by linarith [norm_nonneg tau])
  have hball : ((tau,z) : PhaseSpace) ∈ eball (0 : PhaseSpace) radius := by
    rw [mem_eball_zero_iff]
    exact (ENNReal.coe_lt_coe.mpr hmax).trans hradius
  refine ⟨hs,?_⟩
  simpa only [actualCoefficient,← homogeneous_expansion,Prod.mk_add_mk,zero_add] using hp.hasSum hball

end ProjectiveTwistorEinsteinGerms.BivariateScalarTaylor
