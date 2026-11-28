module

public import ProjectiveTwistorEinsteinGerms.Spinor.ActualOutputABCDecomposition
public import ProjectiveTwistorEinsteinGerms.Spinor.ChosenLowerOtherUpperMass
public import ProjectiveTwistorEinsteinGerms.Spinor.ABCAtomicMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualChosenABCWeightedMass

open FixedTangent Spinor BiTensorDiagonal BiOpeningAlgebra BiSpinSwap
open FixedValenceDiagram FixedValenceAtomicMass FixedValenceOpeningAtoms DiagramBlockEmbedding OuterPairRepresentationCore
open ActualChosenFactorTransfer DoubleLowerOutputProjection ActualUpperInputComposition
open ActualOutputABCDecomposition ActualABCAssembly

private theorem joint_zero (n m : ℕ) : jointDiagonal n m (0 : MixedInput ℂ n m) = 0 := by
  simpa only [TensorAverageAdjoint.jointLinear_apply] using (TensorAverageAdjoint.jointLinear n m).map_zero

private theorem restoreA_zero (n m : ℕ) : restoreA n m (0 : MixedInput ℂ n (m + 2)) = 0 := by
  funext ab
  apply joint_diagonal_injective (n + 1) (m + 1)
  change jointDiagonal (n + 1) (m + 1) (restoreA n m 0 ab) =
    jointDiagonal (n + 1) (m + 1) (0 : MixedInput ℂ (n + 1) (m + 1))
  rw [restoreA, TensorLowerNorm.joint_lower, TensorUpperIsometry.joint_rightUpper,
    joint_zero, joint_zero, BiLowerStripPolynomial.rightNormalized_single]
  simp

private theorem restoreB_zero (n m : ℕ) : restoreB n m (0 : MixedInput ℂ (n + 2) m) = 0 := by
  funext ab
  apply joint_diagonal_injective (n + 1) (m + 1)
  change jointDiagonal (n + 1) (m + 1) (restoreB n m 0 ab) =
    jointDiagonal (n + 1) (m + 1) (0 : MixedInput ℂ (n + 1) (m + 1))
  rw [restoreB, TensorRightLowerNorm.joint_rightLower, TensorUpperIsometry.joint_leftUpper,
    joint_zero, joint_zero, BiOutputTransfer.leftNormalized_single]
  simp

private theorem unit_reciprocal_le_one (n : ℕ) : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ≤ 1 := by
  apply (div_le_one (by positivity : (0 : ℝ) < ((n + 2 : ℕ) : ℝ))).mpr
  exact_mod_cast (show 1 ≤ n + 2 by omega)

/-- The original right upper/leakage coefficients give an ACTUAL A,0,C
triple, original raw restorations and original weighted defining-infimum mass. -/
theorem of_right_bounds {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (n m : ℕ) (baseMass : ℝ)
    (B : diagramSpan P Q n (m + 1)) (C : diagramSpan p q (P v) (Q v + 1))
    (h : ActualUpperInputMass.RightBounds P Q v p q n m baseMass B C) :
    ∃ D : ABCAtomicMass.Blocks (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Function.update Q v (Q v + 1) (v.succAbove i)) q) n m,
      (∀ U : Inputs P (Function.update Q v (Q v + 1)) v p q,
        ABCAtomicMass.assemble D U = leftLowerOutput n m
          (transferTensorRight n m (rightTensorFamily P Q v p q n (m + 1) B.val C.val U))) ∧
      ABCAtomicMass.mass D ≤ 3 * baseMass * atomicMass C := by
  obtain ⟨Tp, Tm, hTp, _, hTm, hp, hm⟩ := h
  let D : ABCAtomicMass.Blocks (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Function.update Q v (Q v + 1) (v.succAbove i)) q) n m := (Tp, 0, Tm)
  refine ⟨D, ?_, ?_⟩
  · intro U
    change restoreA n m (Tp.val U) + restoreB n m 0 + restoreC n m (Tm.val U) = _
    rw [restoreB_zero, add_zero, left_lower_assembly, hTp U, hTm U]
  · have hnonneg : 0 ≤ baseMass * atomicMass C := (atomicMass_nonneg Tp).trans hp
    have ht : atomicMass Tm ≤ baseMass * atomicMass C := by
      calc
        _ ≤ (1 / ((m + 2 : ℕ) : ℝ)) * baseMass * atomicMass C := hm
        _ = (1 / ((m + 2 : ℕ) : ℝ)) * (baseMass * atomicMass C) := mul_assoc _ _ _
        _ ≤ 1 * (baseMass * atomicMass C) :=
          mul_le_mul_of_nonneg_right (unit_reciprocal_le_one m) hnonneg
        _ = _ := one_mul _
    change 2 * atomicMass Tp + 2 * atomicMass (0 : diagramSpan _ _ (n + 2) m) +
      atomicMass Tm ≤ 3 * baseMass * atomicMass C
    rw [atomicMass_zero]
    nlinarith

/-- The independent left upper/leakage case gives the original 0,B,C
triple, including the original order of the double raw lower restoration. -/
theorem of_left_bounds {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (n m : ℕ) (baseMass : ℝ)
    (B : diagramSpan P Q (n + 1) m) (C : diagramSpan p q (P v + 1) (Q v))
    (h : ActualUpperInputMass.LeftBounds P Q v p q n m baseMass B C) :
    ∃ D : ABCAtomicMass.Blocks
        (degrees (fun i => Function.update P v (P v + 1) (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) n m,
      (∀ U : Inputs (Function.update P v (P v + 1)) Q v p q,
        ABCAtomicMass.assemble D U = rightLowerOutput n m
          (transferTensorLeft n m (leftTensorFamily P Q v p q (n + 1) m B.val C.val U))) ∧
      ABCAtomicMass.mass D ≤ 3 * baseMass * atomicMass C := by
  obtain ⟨Tp, Tm, hTp, _, hTm, hp, hm⟩ := h
  let D : ABCAtomicMass.Blocks
      (degrees (fun i => Function.update P v (P v + 1) (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) n m := (0, Tp, Tm)
  refine ⟨D, ?_, ?_⟩
  · intro U
    change restoreA n m 0 + restoreB n m (Tp.val U) + restoreC n m (Tm.val U) = _
    rw [restoreA_zero, zero_add, right_lower_assembly, hTp U, hTm U]
  · have hnonneg : 0 ≤ baseMass * atomicMass C := (atomicMass_nonneg Tp).trans hp
    have ht : atomicMass Tm ≤ baseMass * atomicMass C := by
      calc
        _ ≤ (1 / ((n + 2 : ℕ) : ℝ)) * baseMass * atomicMass C := hm
        _ = (1 / ((n + 2 : ℕ) : ℝ)) * (baseMass * atomicMass C) := mul_assoc _ _ _
        _ ≤ 1 * (baseMass * atomicMass C) :=
          mul_le_mul_of_nonneg_right (unit_reciprocal_le_one n) hnonneg
        _ = _ := one_mul _
    change 2 * atomicMass (0 : diagramSpan _ _ n (m + 2)) + 2 * atomicMass Tp +
      atomicMass Tm ≤ 3 * baseMass * atomicMass C
    rw [atomicMass_zero]
    nlinarith

/-- Derived on every original zero-edge outer coefficient and arbitrary
inner coefficient, using BOTH defining infima and all full combined inputs. -/
theorem right_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (n m : ℕ)
    (B : diagramSpan P Q n (m + 1)) (C : diagramSpan p q (P v) (Q v + 1))
    (hbudget : edgeBudget P Q n (m + 1) = 0) :
    ∃ D : ABCAtomicMass.Blocks (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Function.update Q v (Q v + 1) (v.succAbove i)) q) n m,
      (∀ U : Inputs P (Function.update Q v (Q v + 1)) v p q,
        ABCAtomicMass.assemble D U = leftLowerOutput n m
          (transferTensorRight n m (rightTensorFamily P Q v p q n (m + 1) B.val C.val U))) ∧
      ABCAtomicMass.mass D ≤ 3 * atomicMass B * atomicMass C :=
  of_right_bounds P Q v p q n m (atomicMass B) B C
    (ActualUpperInputMass.right_exists P Q v p q n m (atomicMass B) B C hbudget le_rfl)

theorem left_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (n m : ℕ)
    (B : diagramSpan P Q (n + 1) m) (C : diagramSpan p q (P v + 1) (Q v))
    (hbudget : edgeBudget P Q (n + 1) m = 0) :
    ∃ D : ABCAtomicMass.Blocks
        (degrees (fun i => Function.update P v (P v + 1) (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) n m,
      (∀ U : Inputs (Function.update P v (P v + 1)) Q v p q,
        ABCAtomicMass.assemble D U = rightLowerOutput n m
          (transferTensorLeft n m (leftTensorFamily P Q v p q (n + 1) m B.val C.val U))) ∧
      ABCAtomicMass.mass D ≤ 3 * atomicMass B * atomicMass C :=
  of_left_bounds P Q v p q n m (atomicMass B) B C
    (ActualUpperInputMass.left_exists P Q v p q n m (atomicMass B) B C hbudget le_rfl)

end ProjectiveTwistorEinsteinGerms.ActualChosenABCWeightedMass
end
