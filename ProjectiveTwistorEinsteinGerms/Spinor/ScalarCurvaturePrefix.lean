module

public import ProjectiveTwistorEinsteinGerms.Spinor.WeylFreeIndexSource

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ScalarCurvaturePrefix

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open SingleSpinPolynomialAction TwoSpinPolynomialAction QuadraticAlternatingAction
open BiTensorDiagonal BiTensorDifferentiation BiTensorHomogeneous BiLowerStripPolynomial
open WeylFreeIndexSource CurvatureEpsilonFormula SpinConnectionAlgebra
open scoped BigOperators

private theorem left_action_formula (A : SpinMatrix) (P : BiPoly) :
    leftPolynomialAction A P =
      ∑ j : SpinIndex, ∑ i : SpinIndex, A i j • (C (X j) * leftPartial i P) := by
  apply MvPolynomial.ext
  intro e
  simp [leftPolynomialAction, liftCoefficients_coeff, polynomialAction,
    leftPartial_coeff, Fin.sum_univ_two, ← C_mul']; ring

private theorem right_action_formula (A : SpinMatrix) (P : BiPoly) :
    rightPolynomialAction A P =
      ∑ j : SpinIndex, ∑ i : SpinIndex, A i j • (X j * pderiv i P) := by
  change polynomialAction (fun i j => C (A i j)) P = _
  simp [polynomialAction, Derivation.smul_apply, Fin.sum_univ_two, complex_smul]; ring

private theorem left_action_smul (z : ℂ) (A : SpinMatrix) (P : BiPoly) :
    leftPolynomialAction (z • A) P = z • leftPolynomialAction A P := by
  simp only [left_action_formula, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private theorem right_action_smul (z : ℂ) (A : SpinMatrix) (P : BiPoly) :
    rightPolynomialAction (z • A) P = z • rightPolynomialAction A P := by
  simp only [right_action_formula, Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

private theorem left_action_add (A B : SpinMatrix) (P : BiPoly) :
    leftPolynomialAction (A + B) P = leftPolynomialAction A P + leftPolynomialAction B P := by
  simp only [left_action_formula, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

private theorem right_action_add (A B : SpinMatrix) (P : BiPoly) :
    rightPolynomialAction (A + B) P = rightPolynomialAction A P + rightPolynomialAction B P := by
  simp only [right_action_formula, Matrix.add_apply, add_smul, Finset.sum_add_distrib]

private theorem prefix_add (F G : Index → Index → BiPoly) (a : Index) :
    prefixTau (fun b a => F b a + G b a) a = prefixTau F a + prefixTau G a := by
  simp only [prefixTau, mul_add, Finset.sum_add_distrib]

private theorem prefix_smul (z : ℂ) (F : Index → Index → BiPoly) (a : Index) :
    prefixTau (fun b a => z • F b a) a = z • prefixTau F a := by
  simp only [prefixTau, mul_smul_comm, Finset.smul_sum]

private theorem lower_left_smul (z : ℂ) (P : BiPoly) (a : SpinIndex) :
    lowerLeft (z • P) a = z • lowerLeft P a := by
  fin_cases a <;> simp [lowerLeft]

private theorem lower_right_smul (z : ℂ) (P : BiPoly) (a : SpinIndex) :
    lowerRight (z • P) a = z • lowerRight P a := by
  fin_cases a <;> simp [lowerRight]

/-- Euler's identity on every original full mixed tensor, without
a new homogeneous-family premise or a pure-tensor restriction. -/
theorem euler_left_actual (n m : ℕ) (T : MixedInput ℂ n m) :
    (∑ c : SpinIndex, C (X c) * leftPartial c (jointDiagonal n m T)) =
      (n : ℂ) • jointDiagonal n m T := by
  apply MvPolynomial.ext
  intro e
  simpa only [coeff_sum, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul, leftPartial_coeff, coeff_smul, Fin.sum_univ_two] using
    euler_two n ((jointDiagonal n m T).coeff e) (joint_coeff_homogeneous n m T e)

theorem euler_right_actual (n m : ℕ) (T : MixedInput ℂ n m) :
    (∑ c : SpinIndex, X c * pderiv c (jointDiagonal n m T)) =
      (m : ℂ) • jointDiagonal n m T := by
  apply BiTensorDifferentiation.coefficientSlice_ext
  intro d
  simpa only [map_sum, map_add, coefficientSlice_X_mul, coefficientSlice_pderiv,
    map_smul, Fin.sum_univ_two] using
    euler_two m (coefficientSlice d (jointDiagonal n m T)) (joint_slice_homogeneous n m T d)

/-- The original scalar plus-spin half-trace contribution. -/
theorem prefix_plusScalar (P : BiPoly) (a : Index) :
    prefixTau (fun b a => leftPolynomialAction (plusScalar b a) P) a =
      (1 / 6 : ℂ) • lowerLeft
        (lowerRight (∑ c : SpinIndex, C (X c) * leftPartial c P) a.2) a.1 := by
  rcases a with ⟨a, b⟩
  simp_rw [prefixTau, left_action_formula]
  fin_cases a <;> fin_cases b <;>
    norm_num [plusScalar, metric, epsilonLower, Fin.sum_univ_two,
      lowerLeft, lowerRight, complex_smul] <;> ring

theorem prefix_minusScalar (P : BiPoly) (a : Index) :
    prefixTau (fun b a => rightPolynomialAction (minusScalar b a) P) a =
      (1 / 6 : ℂ) • lowerLeft
        (lowerRight (∑ c : SpinIndex, X c * pderiv c P) a.2) a.1 := by
  rcases a with ⟨a, b⟩
  simp_rw [prefixTau, right_action_formula]
  fin_cases a <;> fin_cases b <;>
    norm_num [minusScalar, metric, epsilonLower, Fin.sum_univ_two,
      lowerLeft, lowerRight, complex_smul] <;> ring

/-- The full original scalar curvature source is PURE C after the
original free-index sum. Its coefficient is (n+m)/6, not zero. -/
theorem prefix_scalar_actual (n m : ℕ) (T : MixedInput ℂ n m) (a : Index) :
    prefixTau (fun b a =>
      leftPolynomialAction (plusScalar b a) (jointDiagonal n m T) +
      rightPolynomialAction (minusScalar b a) (jointDiagonal n m T)) a =
      (((n + m : ℕ) : ℂ) / 6) • lowerLeft (lowerRight (jointDiagonal n m T) a.2) a.1 := by
  rw [prefix_add, prefix_plusScalar, prefix_minusScalar,
    euler_left_actual, euler_right_actual]
  simp only [lower_left_smul, lower_right_smul, smul_smul]
  rw [← add_smul]
  congr 1
  push_cast
  ring

/-- Retain the SAME independent original cosmological scalar. -/
theorem prefix_scalar_scaled_actual (Λ : ℂ) (n m : ℕ) (T : MixedInput ℂ n m) (a : Index) :
    prefixTau (fun b a =>
      leftPolynomialAction (Λ • plusScalar b a) (jointDiagonal n m T) +
      rightPolynomialAction (Λ • minusScalar b a) (jointDiagonal n m T)) a =
      (Λ * (((n + m : ℕ) : ℂ) / 6)) •
        lowerLeft (lowerRight (jointDiagonal n m T) a.2) a.1 := by
  simp_rw [left_action_smul, right_action_smul, ← smul_add]
  rw [prefix_smul, prefix_scalar_actual, smul_smul]

/-- The SAME Lambda difference with arbitrary original Weyl/background
matrices retained. No zero-Weyl or diagonal-target hypothesis is used. -/
theorem prefix_scalar_shift_actual (A B : Index → Index → SpinMatrix) (Λ : ℂ)
    (n m : ℕ) (T : MixedInput ℂ n m) (a : Index) :
    prefixTau (fun b a =>
      leftPolynomialAction (A b a + Λ • plusScalar b a) (jointDiagonal n m T) +
      rightPolynomialAction (B b a + Λ • minusScalar b a) (jointDiagonal n m T)) a -
    prefixTau (fun b a =>
      leftPolynomialAction (A b a) (jointDiagonal n m T) +
      rightPolynomialAction (B b a) (jointDiagonal n m T)) a =
      (Λ * (((n + m : ℕ) : ℂ) / 6)) •
        lowerLeft (lowerRight (jointDiagonal n m T) a.2) a.1 := by
  have he : prefixTau (fun b a =>
      leftPolynomialAction (A b a + Λ • plusScalar b a) (jointDiagonal n m T) +
      rightPolynomialAction (B b a + Λ • minusScalar b a) (jointDiagonal n m T)) a =
    prefixTau (fun b a =>
      leftPolynomialAction (A b a) (jointDiagonal n m T) +
      rightPolynomialAction (B b a) (jointDiagonal n m T)) a +
    prefixTau (fun b a =>
      leftPolynomialAction (Λ • plusScalar b a) (jointDiagonal n m T) +
      rightPolynomialAction (Λ • minusScalar b a) (jointDiagonal n m T)) a := by
    rw [← prefix_add]
    congr 1
    funext b c
    rw [left_action_add, right_action_add]
    abel
  rw [he, add_sub_cancel_left]
  exact prefix_scalar_scaled_actual Λ n m T a

end ProjectiveTwistorEinsteinGerms.ScalarCurvaturePrefix
end
