module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiTensorDifferentiation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BiTensorHomogeneous

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open TensorSlotDiagonal ActualTensorSlotDiagonal TensorDiagonalRecovery BiTensorDiagonal BiTensorDifferentiation

theorem coefficientSlice_ext (P Q : BiPoly) (h : ∀ d, coefficientSlice d P = coefficientSlice d Q) :
    P = Q := by
  apply MvPolynomial.ext
  intro e
  apply MvPolynomial.ext
  intro d
  exact congrArg (fun p : Poly => p.coeff e) (h d)

/-- Extraction of an unprimed coefficient commutes with multiplication
by an independent primed variable, with coefficient ONE. -/
theorem coefficientSlice_X_mul (d : SpinIndex →₀ ℕ) (a : SpinIndex) (P : BiPoly) :
    coefficientSlice d (X a * P) = X a * coefficientSlice d P := by
  induction P using MvPolynomial.induction_on' with
  | monomial e p =>
      simp only [X, monomial_mul_monomial, one_mul, coefficientSlice_monomial]
  | add P Q hP hQ =>
      simp only [mul_add, map_add, hP, hQ]

/-- Exact original unprimed degree of every primed coefficient. -/
theorem joint_coeff_homogeneous (n m : ℕ) (U : MixedInput ℂ n m) (d : SpinIndex →₀ ℕ) :
    ((jointDiagonal n m U).coeff d).IsHomogeneous n := by
  unfold jointDiagonal diagonalOver
  rw [coeff_sum]
  apply IsHomogeneous.sum
  intro t _
  by_cases h : slotExponent m t = d
  · simpa only [coeff_monomial, ite_eq_left h] using diagonal_homogeneous n (leftComponents n m U t)
  · rw [coeff_monomial, ite_eq_right h]
    exact (homogeneousSubmodule SpinIndex ℂ n).zero_mem

/-- Exact original primed degree after extracting any unprimed coefficient.
The two spin variables are never identified. -/
theorem joint_slice_homogeneous (n m : ℕ) (U : MixedInput ℂ n m) (d : SpinIndex →₀ ℕ) :
    (coefficientSlice d (jointDiagonal n m U)).IsHomogeneous m := by
  rw [jointDiagonal, coefficientSlice_diagonalOver]
  exact diagonal_homogeneous m _

end ProjectiveTwistorEinsteinGerms.BiTensorHomogeneous
end
