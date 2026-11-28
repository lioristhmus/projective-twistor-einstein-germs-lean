module

public import ProjectiveTwistorEinsteinGerms.Analysis.BivariateTaylorProducts

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BivariateTaylorDoubleProduct

open Finset BivariateScalarTaylor BivariateTaylorInvariance BivariateTaylorProducts
open ActualScalarCharacteristicField CharacteristicInverseDomain
open scoped BigOperators

theorem homogeneousPolynomial_coeff_inrange (p : FormalMultilinearSeries ℂ PhaseSpace ℂ)
    (n k : ℕ) (hk : k ≤ n) :
    (homogeneousPolynomial p n).coeff k = coefficient p k (n-k) := by
  rw [homogeneousPolynomial_coeff p n k hk,coefficient_on_diagonal p n k hk]

theorem homogeneousPolynomial_coeff_zero (p : FormalMultilinearSeries ℂ PhaseSpace ℂ)
    (n k : ℕ) (hk : n < k) : (homogeneousPolynomial p n).coeff k = 0 := by
  unfold homogeneousPolynomial
  rw [Polynomial.finsetSum_coeff]
  apply sum_eq_zero
  intro i hi
  apply Polynomial.coeff_monomial_of_ne
  have hi' := mem_range.mp hi
  omega

/-- Exact finite degree reindex d=i+j;all outside-range polynomial coefficients are zero. -/
theorem inner_degree_reindex (p q : FormalMultilinearSeries ℂ PhaseSpace ℂ)
    (k r i : ℕ) (hi : i ≤ k) :
    (∑ d ∈ range (k+r+1), (homogeneousPolynomial p d).coeff i*
      (homogeneousPolynomial q (k+r-d)).coeff (k-i)) =
    ∑ j ∈ range (r+1), coefficient p i j*coefficient q (k-i) (r-j) := by
  let S := (range (k+r+1)).filter (fun d => i ≤ d ∧ k-i ≤ k+r-d)
  calc
    _ = ∑ d ∈ S, (homogeneousPolynomial p d).coeff i*
        (homogeneousPolynomial q (k+r-d)).coeff (k-i) := by
      symm
      apply sum_subset (filter_subset _ _)
      intro d hd hnot
      by_cases hid : i ≤ d
      · have hqd : ¬k-i ≤ k+r-d := by
          intro hq
          exact hnot (mem_filter.mpr ⟨hd,hid,hq⟩)
        rw [homogeneousPolynomial_coeff_zero q (k+r-d) (k-i) (by omega),mul_zero]
      · rw [homogeneousPolynomial_coeff_zero p d i (by omega),zero_mul]
    _ = _ := by
      apply sum_bij (fun d _ => d-i)
      · intro d hd
        rcases mem_filter.mp hd with ⟨hd,hid,hqd⟩
        have hd' := mem_range.mp hd
        apply mem_range.mpr
        omega
      · intro d hd e he hde
        have hdi := (mem_filter.mp hd).2.1
        have hei := (mem_filter.mp he).2.1
        omega
      · intro j hj
        have hj' := mem_range.mp hj
        refine ⟨i+j,?_,by omega⟩
        apply mem_filter.mpr
        exact ⟨mem_range.mpr (by omega),by omega,by omega⟩
      · intro d hd
        rcases mem_filter.mp hd with ⟨_hd,hid,hqd⟩
        rw [homogeneousPolynomial_coeff_inrange p d i hid,
          homogeneousPolynomial_coeff_inrange q (k+r-d) (k-i) hqd]
        have hspace : (k+r-d)-(k-i) = r-(d-i) := by omega
        rw [hspace]

/-- Ordinary double Cauchy coefficients of the actual analytic product,for ALL time and spatial orders. -/
theorem coefficient_product (f g : PhaseSpace → ℂ)
    (p q s : FormalMultilinearSeries ℂ PhaseSpace ℂ)
    (hp : HasFPowerSeriesAt f p 0) (hq : HasFPowerSeriesAt g q 0)
    (hs : HasFPowerSeriesAt (fun u => f u*g u) s 0) (k r : ℕ) :
    coefficient s k r = ∑ i ∈ range (k+1), ∑ j ∈ range (r+1),
      coefficient p i j*coefficient q (k-i) (r-j) := by
  have h := congrArg (fun P : Polynomial ℂ => P.coeff k)
    (homogeneous_product_polynomial f g p q s hp hq hs (k+r))
  rw [homogeneousPolynomial_coeff_inrange s (k+r) k (by omega),Nat.add_sub_cancel_left,
    Polynomial.finsetSum_coeff] at h
  rw [h]
  have hc : ∀ d, (homogeneousPolynomial p d*homogeneousPolynomial q (k+r-d)).coeff k =
      ∑ i ∈ range (k+1), (homogeneousPolynomial p d).coeff i*
        (homogeneousPolynomial q (k+r-d)).coeff (k-i) := by
    intro d
    rw [Polynomial.coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (homogeneousPolynomial p d).coeff a*(homogeneousPolynomial q (k+r-d)).coeff b) k
  simp_rw [hc]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  exact inner_degree_reindex p q k r i (Nat.le_of_lt_succ (mem_range.mp hi))

theorem actual_square_coefficient (A M R : ℝ) (k r : ℕ) :
    coefficient (actualSquareSeries A M R) k r =
      ∑ i ∈ range (k+1), ∑ j ∈ range (r+1),
        actualCoefficient A M R i j*actualCoefficient A M R (k-i) (r-j) :=
  coefficient_product (scalarSolution A M R) (scalarSolution A M R)
    (actualSeries A M R) (actualSeries A M R) (actualSquareSeries A M R)
    (hasFPowerSeries_actualSeries A M R) (hasFPowerSeries_actualSeries A M R)
    (hasFPowerSeries_actualSquareSeries A M R) k r

end ProjectiveTwistorEinsteinGerms.BivariateTaylorDoubleProduct
