module

public import ProjectiveTwistorEinsteinGerms.Spinor.ActualLowerStripInput

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualSpinSlotAlgebra

open FixedTangent Spinor TensorProduct MvPolynomial
open NormalizedFreeIndexPolynomial BiTensorDiagonal BiTensorDifferentiation
open TensorAverageAdjoint ActualLowerStripInput BiLowerStripPolynomial TensorUpperIsometry

/-- A coefficientwise linear operation does not alter the independent
primed variable or introduce a degree factor. -/
theorem liftCoefficients_X_mul (f : Poly →ₗ[ℂ] Poly) (b : SpinIndex) (P : BiPoly) :
    liftCoefficients f (X b * P) = X b * liftCoefficients f P := by
  induction P using MvPolynomial.induction_on' with
  | monomial e p =>
      simp only [X, monomial_mul_monomial, one_mul, liftCoefficients_monomial]
  | add P Q hP hQ =>
      simp only [mul_add, map_add, hP, hQ]

theorem leftNormalized_lowerRight (n : ℕ) (w : List SpinIndex) (P : BiPoly) (b : SpinIndex) :
    leftNormalized n w (lowerRight P b) = lowerRight (leftNormalized n w P) b := by
  unfold lowerRight leftNormalized
  split_ifs <;> simp only [map_neg, liftCoefficients_X_mul]

theorem rightNormalized_lowerLeft (m : ℕ) (P : BiPoly) (a b : SpinIndex) :
    rightNormalized (m + 1) [b] (lowerLeft P a) =
      lowerLeft (rightNormalized (m + 1) [b] P) a := by
  unfold lowerLeft
  split_ifs <;>
    simp only [rightNormalized_single, map_neg, pderiv_mul, pderiv_C,
      zero_mul, zero_add, smul_neg, mul_smul_comm]

theorem lowerLeft_lowerRight (P : BiPoly) (a b : SpinIndex) :
    lowerLeft (lowerRight P b) a = lowerRight (lowerLeft P a) b := by
  unfold lowerLeft lowerRight
  split_ifs <;> ring

def leftUpperLinear (n m : ℕ) (a : SpinIndex) :
    MixedInput ℂ (n + 1) m →ₗ[ℂ] MixedInput ℂ n m where
  toFun := fun U => leftUpper n m U a
  map_add' U V := by
    apply joint_diagonal_injective n m
    simp only [joint_leftUpper, joint_add, map_add]
  map_smul' c U := by
    apply joint_diagonal_injective n m
    simp only [joint_leftUpper, joint_smul, map_smul, RingHom.id_apply]

def rightUpperLinear (n m : ℕ) (b : SpinIndex) :
    MixedInput ℂ n (m + 1) →ₗ[ℂ] MixedInput ℂ n m where
  toFun := fun U => rightUpper n m U b
  map_add' U V := by
    apply joint_diagonal_injective n m
    simp only [joint_rightUpper, joint_add]
    apply BiTensorDifferentiation.coefficientSlice_ext
    intro d
    simp only [coefficientSlice_rightNormalized, map_add]
    exact (normalizedLinear (m + 1) [b]).map_add _ _
  map_smul' c U := by
    apply joint_diagonal_injective n m
    simp only [joint_rightUpper, joint_smul, RingHom.id_apply]
    apply BiTensorDifferentiation.coefficientSlice_ext
    intro d
    simp only [coefficientSlice_rightNormalized, map_smul]
    exact (normalizedLinear (m + 1) [b]).map_smul c _

theorem leftUpperLinear_apply (n m : ℕ) (a : SpinIndex) (U : MixedInput ℂ (n + 1) m) :
    leftUpperLinear n m a U = leftUpper n m U a := rfl

theorem rightUpperLinear_apply (n m : ℕ) (b : SpinIndex) (U : MixedInput ℂ n (m + 1)) :
    rightUpperLinear n m b U = rightUpper n m U b := rfl

/-- The actual normalized upper inclusions in the two source factors commute. -/
theorem upper_upper (n m : ℕ) (U : MixedInput ℂ (n + 1) (m + 1)) (a b : SpinIndex) :
    leftUpper n m (rightUpper (n + 1) m U b) a =
      rightUpper n m (leftUpper n (m + 1) U a) b := by
  apply joint_diagonal_injective n m
  simp only [joint_leftUpper, joint_rightUpper]
  exact normalized_commute (n + 1) (m + 1) [a] [b] _

/-- Original unprimed raw lower and normalized primed upper, with their
unchanged signs and degree normalization. -/
theorem lower_upper (n m : ℕ) (U : MixedInput ℂ n (m + 1)) (a b : SpinIndex) :
    rightUpper (n + 1) m (TensorLowerNorm.lower n (m + 1) U a) b =
      TensorLowerNorm.lower n m (rightUpper n m U b) a := by
  apply joint_diagonal_injective (n + 1) m
  simp only [joint_rightUpper, joint_lowerLeft]
  exact rightNormalized_lowerLeft m _ a b

theorem upper_lower (n m : ℕ) (U : MixedInput ℂ (n + 1) m) (a b : SpinIndex) :
    leftUpper n (m + 1) (TensorRightLowerNorm.rightLower (n + 1) m U b) a =
      TensorRightLowerNorm.rightLower n m (leftUpper n m U a) b := by
  apply joint_diagonal_injective n (m + 1)
  simp only [joint_leftUpper, joint_lowerRight]
  exact leftNormalized_lowerRight (n + 1) [a] _ b

theorem lower_lower (n m : ℕ) (U : MixedInput ℂ n m) (a b : SpinIndex) :
    TensorLowerNorm.lower n (m + 1) (TensorRightLowerNorm.rightLower n m U b) a =
      TensorRightLowerNorm.rightLower (n + 1) m (TensorLowerNorm.lower n m U a) b := by
  apply joint_diagonal_injective (n + 1) (m + 1)
  simp only [joint_lowerLeft, joint_lowerRight]
  exact lowerLeft_lowerRight _ a b

/-- Alternating contraction commutes with an upper slot in the independent
factor. Both original q/(q+1) strip factors are retained. -/
theorem stripLeft_upperRight (n m : ℕ)
    (T : SpinIndex → MixedInput ℂ (n + 1) (m + 1)) (b : SpinIndex) :
    stripInputLeft n m (fun a => rightUpper (n + 1) m (T a) b) =
      rightUpper n m (stripInputLeft n (m + 1) T) b := by
  change _ = rightUpperLinear n m b (stripInputLeft n (m + 1) T)
  simp only [stripInputLeft, map_smul, map_sub]
  simp only [rightUpperLinear_apply, upper_upper]

theorem stripRight_upperLeft (n m : ℕ)
    (T : SpinIndex → MixedInput ℂ (n + 1) (m + 1)) (a : SpinIndex) :
    stripInputRight n m (fun b => leftUpper n (m + 1) (T b) a) =
      leftUpper n m (stripInputRight (n + 1) m T) a := by
  change _ = leftUpperLinear n m a (stripInputRight (n + 1) m T)
  simp only [stripInputRight, map_smul, map_sub]
  simp only [leftUpperLinear_apply, upper_upper]

def leftLowerLinear (n m : ℕ) (a : SpinIndex) :
    MixedInput ℂ n m →ₗ[ℂ] MixedInput ℂ (n + 1) m where
  toFun := fun U => TensorLowerNorm.lower n m U a
  map_add' U V := by
    apply joint_diagonal_injective (n + 1) m
    simp only [joint_lowerLeft, joint_add, lowerLeft]
    split_ifs <;> ring
  map_smul' c U := by
    apply joint_diagonal_injective (n + 1) m
    simp [joint_lowerLeft, joint_smul, lowerLeft]

def rightLowerLinear (n m : ℕ) (b : SpinIndex) :
    MixedInput ℂ n m →ₗ[ℂ] MixedInput ℂ n (m + 1) where
  toFun := fun U => TensorRightLowerNorm.rightLower n m U b
  map_add' U V := by
    apply joint_diagonal_injective n (m + 1)
    simp only [joint_lowerRight, joint_add, lowerRight]
    split_ifs <;> ring
  map_smul' c U := by
    apply joint_diagonal_injective n (m + 1)
    simp [joint_lowerRight, joint_smul, lowerRight]

theorem leftLowerLinear_apply (n m : ℕ) (a : SpinIndex) (U : MixedInput ℂ n m) :
    leftLowerLinear n m a U = TensorLowerNorm.lower n m U a := rfl

theorem rightLowerLinear_apply (n m : ℕ) (b : SpinIndex) (U : MixedInput ℂ n m) :
    rightLowerLinear n m b U = TensorRightLowerNorm.rightLower n m U b := rfl

theorem stripLeft_lowerRight (n m : ℕ)
    (T : SpinIndex → MixedInput ℂ (n + 1) m) (b : SpinIndex) :
    stripInputLeft n (m + 1) (fun a => TensorRightLowerNorm.rightLower (n + 1) m (T a) b) =
      TensorRightLowerNorm.rightLower n m (stripInputLeft n m T) b := by
  change _ = rightLowerLinear n m b (stripInputLeft n m T)
  simp only [stripInputLeft, map_smul, map_sub]
  simp only [rightLowerLinear_apply, upper_lower]

theorem stripRight_lowerLeft (n m : ℕ)
    (T : SpinIndex → MixedInput ℂ n (m + 1)) (a : SpinIndex) :
    stripInputRight (n + 1) m (fun b => TensorLowerNorm.lower n (m + 1) (T b) a) =
      TensorLowerNorm.lower n m (stripInputRight n m T) a := by
  change _ = leftLowerLinear n m a (stripInputRight n m T)
  simp only [stripInputRight, map_smul, map_sub]
  simp only [leftLowerLinear_apply, lower_upper]

theorem stripLeft_stripRight (n m : ℕ)
    (D : SpinIndex × SpinIndex → MixedInput ℂ (n + 1) (m + 1)) :
    stripInputLeft n m (fun a => stripInputRight (n + 1) m (fun b => D (a, b))) =
      stripInputRight n m (fun b => stripInputLeft n (m + 1) (fun a => D (a, b))) := by
  simp only [stripInputLeft, stripInputRight]
  simp only [← leftUpperLinear_apply, ← rightUpperLinear_apply, map_smul, map_sub]
  simp only [leftUpperLinear_apply, rightUpperLinear_apply, upper_upper]
  module

end ProjectiveTwistorEinsteinGerms.ActualSpinSlotAlgebra
end
