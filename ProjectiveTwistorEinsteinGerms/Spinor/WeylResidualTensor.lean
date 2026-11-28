module

public import ProjectiveTwistorEinsteinGerms.Spinor.WeylBinarySource
public import ProjectiveTwistorEinsteinGerms.Spinor.ActualWeylPrefix
public import ProjectiveTwistorEinsteinGerms.Spinor.ActualOutputABCDecomposition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.WeylResidualTensor

open FixedTangent Spinor MvPolynomial ActualContractionTensor FiniteTensorProduct
open BiTensorDiagonal BiTensorDifferentiation TensorAverageAdjoint
open TensorSlotDiagonal ActualTensorSlotDiagonal ActualBiTensorSelection
open QuadraticAlternatingAction WeylFreeIndexSource WeylBinarySource
open BinaryAlternatingDiagram ActualOutputABCDecomposition
open scoped BigOperators

def inputs (N M n m : ℕ) (V : MixedInput ℂ N M) (T : MixedInput ℂ n m) :
    ∀ i : Fin 2, MixedInput ℂ (![N, n] i) (![M, m] i) :=
  Fin.cases V (Fin.cases T (fun i => Fin.elim0 i))

private theorem selected_left_composition (a c : SpinIndex) (P : BiPoly) :
    leftNormalized 3 [c] (leftNormalized 4 [a] P) = leftNormalized 4 [a, c] P := by
  apply MvPolynomial.ext
  intro e
  norm_num [leftNormalized_coeff, NormalizedLowerProduct.normalized,
    NormalizedLowerProduct.wordDerivative, Derivation.smul_apply, smul_smul]

private theorem selected_right_composition (a c : SpinIndex) (P : BiPoly) :
    rightNormalized 3 [c] (rightNormalized 4 [a] P) = rightNormalized 4 [a, c] P := by
  norm_num [rightNormalized, rightWordDerivative, Derivation.smul_apply, smul_smul]

/-- Normalized selection in the actual rank3 curvature input is exactly
the original second selected slot, with factors1/4 and1/3 retained. -/
theorem selected_left_gradient (V : FreePlus ℂ 0) (a c : SpinIndex) :
    leftNormalized 3 [c] (jointDiagonal 3 0 (selectedLeft 4 0 [a] V)) =
      C (weylSection (plusZeroLinearEquiv ℂ V) a c) := by
  calc
    _ = leftNormalized 3 [c] (leftNormalized 4 [a] (jointDiagonal 4 0 V)) :=
      congrArg (fun P : BiPoly => leftNormalized 3 [c] P)
        (joint_left_normalized 4 0 [a] V (by change 1 ≤ 4; decide)).symm
    _ = leftNormalized 4 [a, c] (jointDiagonal 4 0 V) := selected_left_composition a c _
    _ = _ := curvature_left_two V a c

theorem selected_right_gradient (V : FreeMinus ℂ 0) (a c : SpinIndex) :
    rightNormalized 3 [c] (jointDiagonal 0 3 (selectedRight 0 4 [a] V)) =
      weylSectionRight (minusZeroLinearEquiv ℂ V) a c := by
  calc
    _ = rightNormalized 3 [c] (rightNormalized 4 [a] (jointDiagonal 0 4 V)) :=
      congrArg (fun P : BiPoly => rightNormalized 3 [c] P)
        (joint_right_normalized 0 4 [a] V (by change 1 ≤ 4; decide)).symm
    _ = rightNormalized 4 [a, c] (jointDiagonal 0 4 V) := selected_right_composition a c _
    _ = _ := curvature_right_two V a c

/-- The actual residual tensor: one original oriented epsilon edge
from the rank3 selected curvature input to the full target. -/
def leftResidual (n m : ℕ) (V : FreePlus ℂ 0) (T : MixedInput ℂ (n + 1) m)
    (a : SpinIndex) : MixedInput ℂ (n + 2) m :=
  (-(((n + 1 : ℕ) : ℂ))) •
    castTensor (by
      simp [rankSum, ActualContractionTensor.residual, forward_ports_zero, forward_ports_one,
        List.finRange_succ, Nat.add_comm])
      (by simp [rankSum, ActualContractionTensor.residual, empty_ports, List.finRange_succ])
      (diagram forward empty ![3, n + 1] ![0, m]
        (inputs 3 0 (n + 1) m (selectedLeft 4 0 [a] V) T))

def rightResidual (n m : ℕ) (V : FreeMinus ℂ 0) (T : MixedInput ℂ n (m + 1))
    (a : SpinIndex) : MixedInput ℂ n (m + 2) :=
  (-(((m + 1 : ℕ) : ℂ))) •
    castTensor (by simp [rankSum, ActualContractionTensor.residual, empty_ports, List.finRange_succ])
      (by
        simp [rankSum, ActualContractionTensor.residual, forward_ports_zero, forward_ports_one,
          List.finRange_succ, Nat.add_comm])
      (diagram empty forward ![0, n] ![3, m + 1]
        (inputs 0 3 n (m + 1) (selectedRight 0 4 [a] V) T))

private theorem left_formula (n : ℕ) (V : FreePlus ℂ 0) (P S : BiPoly) (a : SpinIndex)
    (hS : ∀ c, leftNormalized 3 [c] S = C (weylSection (plusZeroLinearEquiv ℂ V) a c)) :
    (-(((n + 1 : ℕ) : ℂ))) • (∑ c : SpinIndex, ∑ d : SpinIndex, epsilonUpper c d •
      (leftNormalized 3 [c] S * leftNormalized (n + 1) [d] P)) =
      plusResidual (plusZeroLinearEquiv ℂ V) P a := by
  unfold plusResidual
  simp_rw [hS, leftPartial_normalized (n + 1) (by omega)]
  simp [Fin.sum_univ_two, complex_smul]
  ring

private theorem right_formula (m : ℕ) (V : FreeMinus ℂ 0) (P S : BiPoly) (a : SpinIndex)
    (hS : ∀ c, rightNormalized 3 [c] S = weylSectionRight (minusZeroLinearEquiv ℂ V) a c) :
    (-(((m + 1 : ℕ) : ℂ))) • (∑ c : SpinIndex, ∑ d : SpinIndex, epsilonUpper c d •
      (rightNormalized 3 [c] S * rightNormalized (m + 1) [d] P)) =
      minusResidual (minusZeroLinearEquiv ℂ V) P a := by
  unfold minusResidual
  simp_rw [hS, rightPartial_normalized (m + 1) (by omega)]
  simp [Fin.sum_univ_two, complex_smul]
  ring

theorem leftResidual_joint (n m : ℕ) (V : FreePlus ℂ 0) (T : MixedInput ℂ (n + 1) m)
    (a : SpinIndex) :
    jointDiagonal (n + 2) m (leftResidual n m V T a) =
      plusResidual (plusZeroLinearEquiv ℂ V) (jointDiagonal (n + 1) m T) a := by
  rw [leftResidual, joint_smul, joint_castTensor,
    joint_forward ![3, n + 1] ![0, m] (by change 1 ≤ 3; decide) (by change 1 ≤ n + 1; omega)]
  change (-(((n + 1 : ℕ) : ℂ))) • (∑ c : SpinIndex, ∑ d : SpinIndex, epsilonUpper c d •
    (leftNormalized 3 [c] (jointDiagonal 3 0 (selectedLeft 4 0 [a] V)) *
      leftNormalized (n + 1) [d] (jointDiagonal (n + 1) m T))) = _
  exact left_formula n V _ _ a (selected_left_gradient V a)

theorem rightResidual_joint (n m : ℕ) (V : FreeMinus ℂ 0) (T : MixedInput ℂ n (m + 1))
    (a : SpinIndex) :
    jointDiagonal n (m + 2) (rightResidual n m V T a) =
      minusResidual (minusZeroLinearEquiv ℂ V) (jointDiagonal n (m + 1) T) a := by
  rw [rightResidual, joint_smul, joint_castTensor,
    joint_forward_right ![0, n] ![3, m + 1] (by change 1 ≤ 3; decide) (by change 1 ≤ m + 1; omega)]
  change (-(((m + 1 : ℕ) : ℂ))) • (∑ c : SpinIndex, ∑ d : SpinIndex, epsilonUpper c d •
    (rightNormalized 3 [c] (jointDiagonal 0 3 (selectedRight 0 4 [a] V)) *
      rightNormalized (m + 1) [d] (jointDiagonal n (m + 1) T))) = _
  exact right_formula m V _ _ a (selected_right_gradient V a)

/-- The original all-slot action and factorial prefix average, on
the SAME independent full curvature and target inputs. -/
theorem prefix_left (n m : ℕ) (V : FreePlus ℂ 0) (T : MixedInput ℂ (n + 1) m) :
    rightLowerOutput (n + 1) m (leftResidual n m V T) =
      ActualWeylPrefix.plusInput (plusZeroLinearEquiv ℂ V) (n + 1) m T := by
  funext z
  apply joint_diagonal_injective (n + 2) (m + 1)
  rw [ActualWeylPrefix.joint_plusInput]
  change jointDiagonal (n + 2) (m + 1)
    (TensorRightLowerNorm.rightLower (n + 2) m (leftResidual n m V T z.1) z.2) = _
  rw [TensorRightLowerNorm.joint_rightLower, leftResidual_joint]
  rfl

theorem prefix_right (n m : ℕ) (V : FreeMinus ℂ 0) (T : MixedInput ℂ n (m + 1)) :
    leftLowerOutput n (m + 1) (rightResidual n m V T) =
      ActualWeylPrefix.minusInput (minusZeroLinearEquiv ℂ V) n (m + 1) T := by
  funext z
  apply joint_diagonal_injective (n + 1) (m + 2)
  rw [ActualWeylPrefix.joint_minusInput]
  change jointDiagonal (n + 1) (m + 2)
    (TensorLowerNorm.lower n (m + 2) (rightResidual n m V T z.2) z.1) = _
  rw [TensorLowerNorm.joint_lower, rightResidual_joint]
  rfl

end ProjectiveTwistorEinsteinGerms.WeylResidualTensor
end
