module

public import ProjectiveTwistorEinsteinGerms.Spinor.SingleSpinPolynomialAction
public import ProjectiveTwistorEinsteinGerms.Spinor.TwoSpinSlotAction
public import ProjectiveTwistorEinsteinGerms.Spinor.AveragedTensorDiagonal
public import ProjectiveTwistorEinsteinGerms.Spinor.BiTensorDifferentiation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.TwoSpinPolynomialAction

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open BiTensorDiagonal BiTensorDifferentiation AveragedTensorDiagonal SpinConnectionAlgebra
open SingleSpinPolynomialAction TwoSpinSlotAction
open scoped BigOperators

theorem arrayDiagonal_over (n m : ℕ) (T : TensorArray n m) :
    arrayDiagonal n m T = diagonalOver m (fun t => diagonalOver n (fun s => T s t)) := by
  rw [arrayDiagonal_as_rows]
  apply congrArg (diagonalOver m)
  funext t
  exact (diagonalOver_complex n (fun s => T s t)).symm

theorem lift_diagonalOver (f : Poly →ₗ[ℂ] Poly) (m : ℕ)
    (T : (Fin m → SpinIndex) → Poly) :
    liftCoefficients f (diagonalOver m T) = diagonalOver m (fun t => f (T t)) := by
  unfold diagonalOver
  rw [map_sum]
  simp only [liftCoefficients_monomial]

def leftPolynomialAction (A : SpinMatrix) : BiPoly →ₗ[ℂ] BiPoly :=
  liftCoefficients (polynomialAction A).toLinearMap

def rightPolynomialAction (B : SpinMatrix) : BiPoly →ₗ[ℂ] BiPoly :=
  (polynomialAction (fun i j => C (B i j) : Matrix SpinIndex SpinIndex Poly)).toLinearMap.restrictScalars ℂ

theorem arrayDiagonal_left (A : SpinMatrix) (n m : ℕ) (T : TensorArray n m) :
    arrayDiagonal n m (leftAction A T) = leftPolynomialAction A (arrayDiagonal n m T) := by
  rw [arrayDiagonal_over, arrayDiagonal_over]
  change diagonalOver m (fun t => diagonalOver n (slotAction A n (fun s => T s t))) =
    liftCoefficients (polynomialAction A).toLinearMap
      (diagonalOver m (fun t => diagonalOver n (fun s => T s t)))
  simp_rw [diagonal_slotAction]
  rw [lift_diagonalOver]
  rfl

theorem arrayDiagonal_right (B : SpinMatrix) (n m : ℕ) (T : TensorArray n m) :
    arrayDiagonal n m (rightAction B T) = rightPolynomialAction B (arrayDiagonal n m T) := by
  have hrow (t : Fin m → SpinIndex) :
      diagonalOver n (fun s => rightAction B T s t) =
        slotAction (fun i j => C (B i j) : Matrix SpinIndex SpinIndex Poly) m
          (fun t => diagonalOver n (fun s => T s t)) t := by
    have hs : (fun s => rightAction B T s t) =
        ∑ i : Fin m, ∑ b : SpinIndex, B b (t i) • (fun s => T s (Function.update t i b)) := by
      funext s
      simp only [rightAction, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    rw [hs, diagonal_sum]
    simp only [diagonal_sum, diagonal_smul, ← MvPolynomial.C_mul']
    rfl
  rw [arrayDiagonal_over, arrayDiagonal_over]
  change diagonalOver m (fun t => diagonalOver n (fun s => rightAction B T s t)) =
    polynomialAction (fun i j => C (B i j) : Matrix SpinIndex SpinIndex Poly)
      (diagonalOver m (fun t => diagonalOver n (fun s => T s t)))
  simp_rw [hrow]
  exact diagonal_slotAction _ m _

theorem arrayDiagonal_action (A B : SpinMatrix) (n m : ℕ) (T : TensorArray n m) :
    arrayDiagonal n m (action A B T) =
      leftPolynomialAction A (arrayDiagonal n m T) +
        rightPolynomialAction B (arrayDiagonal n m T) := by
  change arrayDiagonal n m (leftAction A T + rightAction B T) = _
  rw [← arrayDiagonalLinear_apply n m (leftAction A T + rightAction B T), map_add,
    arrayDiagonalLinear_apply, arrayDiagonalLinear_apply, arrayDiagonal_left, arrayDiagonal_right]

/-- Arbitrary original MixedInput, every ordered component, both spin actions,
and the SAME factorial-normalized output average. No pure-tensor assumption. -/
theorem joint_averaged_action (A B : SpinMatrix) (n m : ℕ) (U : MixedInput ℂ n m) :
    jointDiagonal n m (averagedTensor n m (action A B (tensorArray n m U))) =
      leftPolynomialAction A (jointDiagonal n m U) +
        rightPolynomialAction B (jointDiagonal n m U) := by
  rw [joint_averagedTensor, arrayDiagonal_action, arrayDiagonal_actual]

end ProjectiveTwistorEinsteinGerms.TwoSpinPolynomialAction
end
