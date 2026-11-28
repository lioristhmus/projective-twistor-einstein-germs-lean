module

public import ProjectiveTwistorEinsteinGerms.Formal.JacobiLinearity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalJacobiKernels

open FormalJacobi
open scoped BigOperators

variable {R ι : Type*} [CommRing R] [Algebra ℂ R] [Fintype ι]

theorem coefficients_zero (K : ι → ι → PowerSeries R) (n : ℕ) (i : ι) :
    coefficients K (0 : ι → R) n i = 0 := by
  have he := coefficients_mul K (0 : ι → R) 0 n i
  have hv : (fun j : ι => (0 : R) * (0 : ι → R) j) = (0 : ι → R) := by
    funext j
    exact zero_mul _
  rw [hv,zero_mul] at he
  exact he

theorem coefficients_finset_sum {κ : Type*} (K : ι → ι → PowerSeries R)
    (s : Finset κ) (u : κ → ι → R) (n : ℕ) (i : ι) :
    coefficients K (fun j => ∑ k ∈ s, u k j) n i = ∑ k ∈ s, coefficients K (u k) n i := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact coefficients_zero K n i
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      change coefficients K (u a + fun j => ∑ k ∈ s, u k j) n i = _
      rw [coefficients_add,ih]

theorem series_constant_mul (K : ι → ι → PowerSeries R) (v : ι → R) (c : R) (i : ι) :
    series K (fun j => c * v j) i = PowerSeries.C c * series K v i := by
  apply PowerSeries.ext
  intro n
  rw [series_coeff,PowerSeries.coeff_C_mul,series_coeff,coefficients_mul]

theorem series_sum {κ : Type*} [Fintype κ] (K : ι → ι → PowerSeries R)
    (u : κ → ι → R) (i : ι) :
    series K (fun j => ∑ k : κ, u k j) i = ∑ k : κ, series K (u k) i := by
  apply PowerSeries.ext
  intro n
  rw [series_coeff,map_sum]
  simp only [series_coeff]
  exact coefficients_finset_sum K Finset.univ u n i

/-- Actual initialized solution with timeconstant right-kernel initial velocity. -/
theorem right_kernel_series (K : ι → ι → PowerSeries R) (x : ι → R)
    (hK : ∀ i, (∑ j, K i j * PowerSeries.C (x j)) = 0) (i : ι) :
    series K x i = PowerSeries.X * PowerSeries.C (x i) := by
  have hsol : IsSolution K x (fun j => PowerSeries.X * PowerSeries.C (x j)) := by
    refine ⟨?_,?_,?_⟩
    · intro j
      simp only [PowerSeries.coeff_mul_C,PowerSeries.coeff_X,zero_ne_one,ite_false,zero_mul]
    · intro j
      simp only [PowerSeries.coeff_mul_C,PowerSeries.coeff_X,ite_true,one_mul]
    · intro j
      have hz : (∑ k, K j k * (PowerSeries.X * PowerSeries.C (x k))) = 0 := by
        calc
          _ = PowerSeries.X * (∑ k, K j k * PowerSeries.C (x k)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            ring
          _ = 0 := by rw [hK j,mul_zero]
      simpa [Derivation.leibniz,smul_eq_mul] using hz
  exact congrFun (isSolution_unique K x _ hsol).symm i

omit [Algebra ℂ R] in
theorem left_kernel_convolution (K : ι → ι → PowerSeries R) (ell : ι → R)
    (hK : ∀ n j, (∑ i, ell i * PowerSeries.coeff n (K i j)) = 0)
    (a : ℕ → ι → R) (n : ℕ) :
    (∑ i, ell i * convolution K a n i) = 0 := by
  calc
    _ = ∑ j, ∑ k ∈ Finset.range (n + 1),
        (∑ i, ell i * PowerSeries.coeff k (K i j)) * a (n - k) j := by
      simp only [convolution,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_comm]
    _ = 0 := by simp only [hK,zero_mul,Finset.sum_const_zero]

theorem left_kernel_coefficients_zero (K : ι → ι → PowerSeries R) (ell : ι → R)
    (hK : ∀ n j, (∑ i, ell i * PowerSeries.coeff n (K i j)) = 0)
    (v : ι → R) (n : ℕ) (hn : n ≠ 1) :
    (∑ i, ell i * coefficients K v n i) = 0 := by
  cases n with
  | zero => simp only [coefficients,Pi.zero_apply,mul_zero,Finset.sum_const_zero]
  | succ n =>
      cases n with
      | zero => exact False.elim (hn rfl)
      | succ k =>
          change (∑ i, ell i * coefficients K v (k + 2) i) = 0
          calc
            _ = ∑ i, -(inverseDenominator R k * (ell i * convolution K (coefficients K v) k i)) := by
              apply Finset.sum_congr rfl
              intro i _
              rw [coefficients_step]
              ring
            _ = -(inverseDenominator R k * (∑ i, ell i * convolution K (coefficients K v) k i)) := by
              rw [Finset.mul_sum,Finset.sum_neg_distrib]
            _ = 0 := by
              rw [left_kernel_convolution K ell hK (coefficients K v) k,mul_zero,neg_zero]

/-- Actual scalar contraction; initial value0 and velocity ell dot v are preserved. -/
theorem left_kernel_series (K : ι → ι → PowerSeries R) (ell : ι → R)
    (hK : ∀ j, (∑ i, PowerSeries.C (ell i) * K i j) = 0) (v : ι → R) :
    (∑ i, PowerSeries.C (ell i) * series K v i) =
      PowerSeries.X * PowerSeries.C (∑ i, ell i * v i) := by
  have hc : ∀ n j, (∑ i, ell i * PowerSeries.coeff n (K i j)) = 0 := by
    intro n j
    have he := congrArg (PowerSeries.coeff n) (hK j)
    simpa only [map_sum,PowerSeries.coeff_C_mul,map_zero] using he
  apply PowerSeries.ext
  intro n
  rw [map_sum,PowerSeries.coeff_mul_C,PowerSeries.coeff_X]
  simp only [PowerSeries.coeff_C_mul,series_coeff]
  by_cases hn : n = 1
  · subst n
    simp only [coefficients,ite_true,one_mul]
  · rw [ite_eq_right hn,zero_mul]
    exact left_kernel_coefficients_zero K ell hc v n hn

end ProjectiveTwistorEinsteinGerms.FormalJacobiKernels
