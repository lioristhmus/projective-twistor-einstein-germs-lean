module

public import ProjectiveTwistorEinsteinGerms.Spinor.WeylResidualTensor
public import ProjectiveTwistorEinsteinGerms.Spinor.ABCAtomicMass
public import ProjectiveTwistorEinsteinGerms.Spinor.ABCSpencerMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.WeylABCFamily

open FixedTangent Spinor MvPolynomial BiTensorDiagonal BiTensorDifferentiation
open TensorAverageAdjoint ActualABCAssembly ABCAtomicMass FixedValenceAtomicMass
open ActualBiTensorSelection QuadraticAlternatingAction WeylFreeIndexSource
open TensorSlotDiagonal ActualTensorSlotDiagonal
open WeylResidualTensor ActualOutputABCDecomposition ActualChosenFactorTransfer
open DoubleLowerOutputProjection
open scoped BigOperators

/-- Actual ORIGINAL finite diagram triples, including target degrees0/1.
The zero lower coefficient in degree1 is justified below, not assumed. -/
def plus : (N m : ℕ) → Blocks ![4, N] ![0, m] N m
  | 0, _ => 0
  | 1, m => (0, WeylBinarySource.leftUpper 0 m, 0)
  | n + 2, m => (0, WeylBinarySource.leftUpper (n + 1) m, WeylBinarySource.leftLower n m)

def minus (n : ℕ) : (M : ℕ) → Blocks ![0, n] ![4, M] n M
  | 0 => 0
  | 1 => (WeylBinarySource.rightUpper n 0, 0, 0)
  | m + 2 => (WeylBinarySource.rightUpper n (m + 1), 0, WeylBinarySource.rightLower n m)

private theorem inputs_zero (N M n m : ℕ) (V : MixedInput ℂ N M) (T : MixedInput ℂ n m) :
    inputs N M n m V T 0 = V := rfl

private theorem inputs_one (N M n m : ℕ) (V : MixedInput ℂ N M) (T : MixedInput ℂ n m) :
    inputs N M n m V T 1 = T := rfl

private theorem joint_zero (n m : ℕ) : jointDiagonal n m (0 : MixedInput ℂ n m) = 0 := by
  simpa only [jointLinear_apply] using (jointLinear n m).map_zero

private theorem restoreA_zero (n m : ℕ) : restoreA n m 0 = 0 := by
  funext z
  apply joint_diagonal_injective _ _
  simp [restoreA, TensorLowerNorm.joint_lower, TensorUpperIsometry.joint_rightUpper,
    joint_zero, rightNormalized, rightWordDerivative]

private theorem restoreB_zero (n m : ℕ) : restoreB n m 0 = 0 := by
  funext z
  apply joint_diagonal_injective _ _
  simp [restoreB, TensorRightLowerNorm.joint_rightLower, TensorUpperIsometry.joint_leftUpper, joint_zero]

private theorem restoreC_zero (n m : ℕ) : restoreC n m 0 = 0 := by
  funext z
  apply joint_diagonal_injective _ _
  simp [restoreC, TensorLowerNorm.joint_lower, TensorRightLowerNorm.joint_rightLower, joint_zero]

private theorem assemble_zero {a : ℕ} {p q : Fin a → ℕ} (n m : ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) : assemble (0 : Blocks p q n m) U = 0 := by
  change restoreA n m 0 + restoreB n m 0 + restoreC n m 0 = 0
  rw [restoreA_zero, restoreB_zero, restoreC_zero]
  simp

private theorem strip_left_agrees (N : ℕ) (F : SpinIndex → BiPoly) :
    BiOutputTransfer.stripLeft N F = BiLowerStripPolynomial.stripLeft N F := by
  rw [BiOutputTransfer.stripLeft_apply]
  rfl

private theorem strip_right_agrees (M : ℕ) (F : SpinIndex → BiPoly) :
    BiOutputTransfer.stripRight M F = BiLowerStripPolynomial.stripRight M F := by
  rw [BiOutputTransfer.stripRight_apply]
  rfl

private theorem first_left_zero (m : ℕ) (T : MixedInput ℂ 0 m) (a : SpinIndex) :
    leftPartial a (jointDiagonal 0 m T) = 0 := by
  rw [WeylAlternatingDiagram.joint_zero_left]
  unfold diagonalOver
  rw [map_sum]
  simp [leftPartial, liftCoefficients_monomial]

private theorem first_right_zero (n : ℕ) (T : MixedInput ℂ n 0) (a : SpinIndex) :
    pderiv a (jointDiagonal n 0 T) = 0 := by
  rw [WeylAlternatingDiagram.joint_zero_right]
  simp

private theorem second_left_one (m : ℕ) (T : MixedInput ℂ 1 m) (a b : SpinIndex) :
    leftPartial a (leftPartial b (jointDiagonal 1 m T)) = 0 := by
  have h : leftPartial b (jointDiagonal 1 m T) =
      jointDiagonal 0 m (selectedLeft 1 m [b] T) := by
    calc
      _ = (1 : ℂ) • leftNormalized 1 [b] (jointDiagonal 1 m T) :=
        by simpa only [Nat.cast_one] using leftPartial_normalized 1 (by decide) b (jointDiagonal 1 m T)
      _ = leftNormalized 1 [b] (jointDiagonal 1 m T) := one_smul _ _
      _ = _ := joint_left_normalized 1 m [b] T (by change 1 ≤ 1; decide)
  calc
    _ = leftPartial a (jointDiagonal 0 m (selectedLeft 1 m [b] T)) := congrArg (leftPartial a) h
    _ = 0 := first_left_zero m _ a

private theorem second_right_one (n : ℕ) (T : MixedInput ℂ n 1) (a b : SpinIndex) :
    pderiv a (pderiv b (jointDiagonal n 1 T)) = 0 := by
  have h : pderiv b (jointDiagonal n 1 T) =
      jointDiagonal n 0 (selectedRight n 1 [b] T) := by
    calc
      _ = (1 : ℂ) • rightNormalized 1 [b] (jointDiagonal n 1 T) :=
        by simpa only [Nat.cast_one] using rightPartial_normalized 1 (by decide) b (jointDiagonal n 1 T)
      _ = rightNormalized 1 [b] (jointDiagonal n 1 T) := one_smul _ _
      _ = _ := joint_right_normalized n 1 [b] T (by change 1 ≤ 1; decide)
  calc
    _ = pderiv a (jointDiagonal n 0 (selectedRight n 1 [b] T)) :=
      congrArg (fun P : BiPoly => pderiv a P) h
    _ = 0 := first_right_zero n _ a

private theorem left_contract (n m : ℕ) (V : FreePlus ℂ 0) (T : MixedInput ℂ (n + 1) m) :
    contractTensorLeft (n + 2) m (leftResidual n m V T) =
      (WeylBinarySource.leftUpper n m).val (inputs 4 0 (n + 1) m V T) := by
  apply joint_diagonal_injective (n + 3) m
  rw [contractTensorLeft_joint]
  have h : (fun a => jointDiagonal (n + 2) m (leftResidual n m V T a)) =
      fun a => plusResidual (plusZeroLinearEquiv ℂ V) (jointDiagonal (n + 1) m T) a :=
    funext (leftResidual_joint n m V T)
  rw [h]
  simpa only [BiOpeningAlgebra.contractLeft, Fin.sum_univ_two, inputs_zero, inputs_one] using
    (WeylBinarySource.leftUpper_source n m (inputs 4 0 (n + 1) m V T)).symm

private theorem right_contract (n m : ℕ) (V : FreeMinus ℂ 0) (T : MixedInput ℂ n (m + 1)) :
    contractTensorRight n (m + 2) (rightResidual n m V T) =
      (WeylBinarySource.rightUpper n m).val (inputs 0 4 n (m + 1) V T) := by
  apply joint_diagonal_injective n (m + 3)
  rw [contractTensorRight_joint]
  have h : (fun a => jointDiagonal n (m + 2) (rightResidual n m V T a)) =
      fun a => minusResidual (minusZeroLinearEquiv ℂ V) (jointDiagonal n (m + 1) T) a :=
    funext (rightResidual_joint n m V T)
  rw [h]
  simpa only [BiSpinSwap.contractRight, Fin.sum_univ_two, inputs_zero, inputs_one] using
    (WeylBinarySource.rightUpper_source n m (inputs 0 4 n (m + 1) V T)).symm

private theorem left_strip (n m : ℕ) (V : FreePlus ℂ 0) (T : MixedInput ℂ (n + 2) m) :
    stripTensorLeft (n + 2) m (leftResidual (n + 1) m V T) =
      (WeylBinarySource.leftLower n m).val (inputs 4 0 (n + 2) m V T) := by
  apply joint_diagonal_injective (n + 2) m
  rw [stripTensorLeft_joint]
  have h : (fun a => jointDiagonal (n + 3) m (leftResidual (n + 1) m V T a)) =
      fun a => plusResidual (plusZeroLinearEquiv ℂ V) (jointDiagonal (n + 2) m T) a :=
    funext (leftResidual_joint (n + 1) m V T)
  rw [h, strip_left_agrees]
  exact (WeylBinarySource.leftLower_source n m (inputs 4 0 (n + 2) m V T)).symm

private theorem right_strip (n m : ℕ) (V : FreeMinus ℂ 0) (T : MixedInput ℂ n (m + 2)) :
    stripTensorRight n (m + 2) (rightResidual n (m + 1) V T) =
      (WeylBinarySource.rightLower n m).val (inputs 0 4 n (m + 2) V T) := by
  apply joint_diagonal_injective n (m + 2)
  rw [stripTensorRight_joint]
  have h : (fun a => jointDiagonal n (m + 3) (rightResidual n (m + 1) V T a)) =
      fun a => minusResidual (minusZeroLinearEquiv ℂ V) (jointDiagonal n (m + 2) T) a :=
    funext (rightResidual_joint n (m + 1) V T)
  rw [h, strip_right_agrees]
  exact (WeylBinarySource.rightLower_source n m (inputs 0 4 n (m + 2) V T)).symm

private theorem left_strip_one (m : ℕ) (V : FreePlus ℂ 0) (T : MixedInput ℂ 1 m) :
    stripTensorLeft 1 m (leftResidual 0 m V T) = 0 := by
  apply joint_diagonal_injective 1 m
  rw [joint_zero, stripTensorLeft_joint]
  have h : (fun a => jointDiagonal 2 m (leftResidual 0 m V T a)) =
      fun a => plusResidual (plusZeroLinearEquiv ℂ V) (jointDiagonal 1 m T) a :=
    funext (leftResidual_joint 0 m V T)
  rw [h, strip_left_agrees, stripLeft_plusResidual]
  simp_rw [second_left_one m T]
  simp

private theorem right_strip_one (n : ℕ) (V : FreeMinus ℂ 0) (T : MixedInput ℂ n 1) :
    stripTensorRight n 1 (rightResidual n 0 V T) = 0 := by
  apply joint_diagonal_injective n 1
  rw [joint_zero, stripTensorRight_joint]
  have h : (fun a => jointDiagonal n 2 (rightResidual n 0 V T a)) =
      fun a => minusResidual (minusZeroLinearEquiv ℂ V) (jointDiagonal n 1 T) a :=
    funext (rightResidual_joint n 0 V T)
  rw [h, strip_right_agrees, stripRight_minusResidual]
  simp_rw [second_right_one n T]
  simp

private theorem plus_zero (m : ℕ) (V : FreePlus ℂ 0) (T : MixedInput ℂ 0 m) :
    ActualWeylPrefix.plusInput (plusZeroLinearEquiv ℂ V) 0 m T = 0 := by
  funext z
  apply joint_diagonal_injective 1 (m + 1)
  rw [ActualWeylPrefix.joint_plusInput]
  simp only [Pi.zero_apply, joint_zero]
  simp [plusResidual, first_left_zero, BiLowerStripPolynomial.lowerRight]

private theorem minus_zero (n : ℕ) (V : FreeMinus ℂ 0) (T : MixedInput ℂ n 0) :
    ActualWeylPrefix.minusInput (minusZeroLinearEquiv ℂ V) n 0 T = 0 := by
  funext z
  apply joint_diagonal_injective (n + 1) 1
  rw [ActualWeylPrefix.joint_minusInput]
  simp only [Pi.zero_apply, joint_zero]
  simp [minusResidual, first_right_zero, BiLowerStripPolynomial.lowerLeft]

private theorem plus_inputs (N m : ℕ) (V : FreePlus ℂ 0) (T : MixedInput ℂ N m) :
    assemble (plus N m) (inputs 4 0 N m V T) =
      ActualWeylPrefix.plusInput (plusZeroLinearEquiv ℂ V) N m T := by
  cases N with
  | zero => rw [plus, assemble_zero, plus_zero]
  | succ N =>
    cases N with
    | zero =>
      rw [← prefix_left 0 m V T, right_lower_assembly, left_contract, left_strip_one]
      change restoreA 1 m 0 + restoreB 1 m _ + restoreC 1 m 0 = _
      rw [restoreA_zero, zero_add]
      simp only [plus]
    | succ n =>
      rw [← prefix_left (n + 1) m V T, right_lower_assembly, left_contract, left_strip]
      change restoreA (n + 2) m 0 + restoreB (n + 2) m _ + restoreC (n + 2) m _ = _
      rw [restoreA_zero, zero_add]
      simp only [plus]

private theorem minus_inputs (n M : ℕ) (V : FreeMinus ℂ 0) (T : MixedInput ℂ n M) :
    assemble (minus n M) (inputs 0 4 n M V T) =
      ActualWeylPrefix.minusInput (minusZeroLinearEquiv ℂ V) n M T := by
  cases M with
  | zero => rw [minus, assemble_zero, minus_zero]
  | succ M =>
    cases M with
    | zero =>
      rw [← prefix_right n 0 V T, left_lower_assembly, right_contract, right_strip_one]
      change restoreA n 1 _ + restoreB n 1 0 + restoreC n 1 0 = _
      rw [restoreB_zero, add_zero]
      simp only [minus]
    | succ m =>
      rw [← prefix_right n (m + 1) V T, left_lower_assembly, right_contract, right_strip]
      change restoreA n (m + 2) _ + restoreB n (m + 2) 0 + restoreC n (m + 2) _ = _
      rw [restoreB_zero, add_zero]
      simp only [minus]

/-- SAME constructed ABC coefficient, ORIGINAL full all-slot Weyl
action and factorial prefix, on EVERY independent full input, ALL ranks. -/
theorem plus_source (N m : ℕ) (U : ∀ i : Fin 2, MixedInput ℂ (![4, N] i) (![0, m] i)) :
    assemble (plus N m) U =
      ActualWeylPrefix.plusInput (plusZeroLinearEquiv ℂ (U 0)) N m (U 1) := by
  have h : inputs 4 0 N m (U 0) (U 1) = U := by
    funext i
    fin_cases i <;> rfl
  rw [← h]
  exact plus_inputs N m (U 0) (U 1)

theorem minus_source (n M : ℕ) (U : ∀ i : Fin 2, MixedInput ℂ (![0, n] i) (![4, M] i)) :
    assemble (minus n M) U =
      ActualWeylPrefix.minusInput (minusZeroLinearEquiv ℂ (U 0)) n M (U 1) := by
  have h : inputs 0 4 n M (U 0) (U 1) = U := by
    funext i
    fin_cases i <;> rfl
  rw [← h]
  exact minus_inputs n M (U 0) (U 1)

theorem plus_mass (N m : ℕ) : mass (plus N m) ≤ 3 * (N : ℝ) := by
  cases N with
  | zero => simp [plus, mass_zero]
  | succ N =>
    cases N with
    | zero =>
      change 2 * atomicMass 0 + 2 * atomicMass (WeylBinarySource.leftUpper 0 m) + atomicMass 0 ≤ _
      simp only [atomicMass_zero]
      have h := WeylBinarySource.leftUpper_mass 0 m
      norm_num at h ⊢
      linarith
    | succ n =>
      change 2 * atomicMass 0 + 2 * atomicMass (WeylBinarySource.leftUpper (n + 1) m) +
        atomicMass (WeylBinarySource.leftLower n m) ≤ _
      simp only [atomicMass_zero]
      have h := WeylBinarySource.leftUpper_mass (n + 1) m
      have k := WeylBinarySource.leftLower_mass n m
      push_cast at h k ⊢
      linarith

theorem minus_mass (n M : ℕ) : mass (minus n M) ≤ 3 * (M : ℝ) := by
  cases M with
  | zero => simp [minus, mass_zero]
  | succ M =>
    cases M with
    | zero =>
      change 2 * atomicMass (WeylBinarySource.rightUpper n 0) + 2 * atomicMass 0 + atomicMass 0 ≤ _
      simp only [atomicMass_zero]
      have h := WeylBinarySource.rightUpper_mass n 0
      norm_num at h ⊢
      linarith
    | succ m =>
      change 2 * atomicMass (WeylBinarySource.rightUpper n (m + 1)) + 2 * atomicMass 0 +
        atomicMass (WeylBinarySource.rightLower n m) ≤ _
      simp only [atomicMass_zero]
      have h := WeylBinarySource.rightUpper_mass n (m + 1)
      have k := WeylBinarySource.rightLower_mass n m
      push_cast at h k ⊢
      linarith

/-- The original three Spencer coefficients act on the SAME triple;
the physical output-product gate is kept explicitly. -/
theorem plus_scaled_mass (N m : ℕ) (h : 5 ≤ (N + 1) * (m + 1)) :
    mass (ABCSpencerMass.scale (plus N m)) ≤ (15 / 4 : ℝ) * (N : ℝ) := by
  calc
    _ ≤ (5 / 4 : ℝ) * (3 * (N : ℝ)) :=
      ABCSpencerMass.bound_preserved h (plus N m) _ (plus_mass N m)
    _ = _ := by ring

theorem minus_scaled_mass (n M : ℕ) (h : 5 ≤ (n + 1) * (M + 1)) :
    mass (ABCSpencerMass.scale (minus n M)) ≤ (15 / 4 : ℝ) * (M : ℝ) := by
  calc
    _ ≤ (5 / 4 : ℝ) * (3 * (M : ℝ)) :=
      ABCSpencerMass.bound_preserved h (minus n M) _ (minus_mass n M)
    _ = _ := by ring

end ProjectiveTwistorEinsteinGerms.WeylABCFamily
end
