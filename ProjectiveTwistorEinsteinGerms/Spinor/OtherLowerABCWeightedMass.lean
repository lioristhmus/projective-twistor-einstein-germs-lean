module

public import ProjectiveTwistorEinsteinGerms.Spinor.ActualChosenABCWeightedMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OtherLowerABCWeightedMass

open FixedTangent Spinor BiTensorDiagonal BiOpeningAlgebra BiSpinSwap
open FixedValenceDiagram FixedValenceAtomicMass FixedValenceOpeningAtoms DiagramBlockEmbedding OuterPairRepresentationCore
open ActualChosenFactorTransfer DoubleLowerOutputProjection ActualRawLowerComposition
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


private theorem two_reciprocal_le_two (n : ℕ) : (2 : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ 2 := by
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))).mpr
  have h : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n + 1 by omega)
  linarith

/-- Original other-inner-lower source, actual A,0,C restoration and the
same weighted mass. The nonnegative base bound is derived in all source endpoints. -/
theorem of_right_bounds {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k n m : ℕ) (hq : Q v = k + 1) (baseMass : ℝ) (hbase : 0 ≤ baseMass)
    (B : diagramSpan P Q n (m + 1)) (C : diagramSpan p q (P v) k)
    (h : OppositeChosenCoefficientBounds.RightBounds P Q v p q k n m hq baseMass B C) :
    ∃ D : ABCAtomicMass.Blocks (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Function.update Q v k (v.succAbove i)) q) n m,
      (∀ U : Inputs P (Function.update Q v k) v p q,
        ABCAtomicMass.assemble D U = leftLowerOutput n m
          (transferTensorRight n m (rightTensorFamily P Q v p q k n (m + 1) hq B.val C.val U))) ∧
      ABCAtomicMass.mass D ≤ 6 * baseMass * atomicMass C := by
  obtain ⟨Tp, Tm, hTp, _, hTm, hp, hm⟩ := h
  let D : ABCAtomicMass.Blocks (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Function.update Q v k (v.succAbove i)) q) n m := (Tp, 0, Tm)
  refine ⟨D, ?_, ?_⟩
  · intro U
    change restoreA n m (Tp.val U) + restoreB n m 0 + restoreC n m (Tm.val U) = _
    rw [restoreB_zero, add_zero, left_lower_assembly, hTp U]
    rw [show stripTensorRight n m (transferTensorRight n m
      (rightTensorFamily P Q v p q k n (m + 1) hq B.val C.val U)) = Tm.val U from hTm U]
  · have htP := hp.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (two_reciprocal_le_two k) hbase) (atomicMass_nonneg C))
    have htM := hm.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (two_reciprocal_le_two m) hbase) (atomicMass_nonneg C))
    change 2 * atomicMass Tp + 2 * atomicMass (0 : diagramSpan _ _ (n + 2) m) +
      atomicMass Tm ≤ 6 * baseMass * atomicMass C
    rw [atomicMass_zero]
    nlinarith

theorem of_left_bounds {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k n m : ℕ) (hp : P v = k + 1) (baseMass : ℝ) (hbase : 0 ≤ baseMass)
    (B : diagramSpan P Q (n + 1) m) (C : diagramSpan p q k (Q v))
    (h : OppositeChosenCoefficientBounds.LeftBounds P Q v p q k n m hp baseMass B C) :
    ∃ D : ABCAtomicMass.Blocks (degrees (fun i => Function.update P v k (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) n m,
      (∀ U : Inputs (Function.update P v k) Q v p q,
        ABCAtomicMass.assemble D U = rightLowerOutput n m
          (transferTensorLeft n m (leftTensorFamily P Q v p q k (n + 1) m hp B.val C.val U))) ∧
      ABCAtomicMass.mass D ≤ 6 * baseMass * atomicMass C := by
  obtain ⟨Tp, Tm, hTp, _, hTm, hP, hM⟩ := h
  let D : ABCAtomicMass.Blocks (degrees (fun i => Function.update P v k (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) n m := (0, Tp, Tm)
  refine ⟨D, ?_, ?_⟩
  · intro U
    change restoreA n m 0 + restoreB n m (Tp.val U) + restoreC n m (Tm.val U) = _
    rw [restoreA_zero, zero_add, right_lower_assembly, hTp U]
    rw [show stripTensorLeft n m (transferTensorLeft n m
      (leftTensorFamily P Q v p q k (n + 1) m hp B.val C.val U)) = Tm.val U from hTm U]
  · have htP := hP.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (two_reciprocal_le_two k) hbase) (atomicMass_nonneg C))
    have htM := hM.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (two_reciprocal_le_two n) hbase) (atomicMass_nonneg C))
    change 2 * atomicMass (0 : diagramSpan _ _ n (m + 2)) + 2 * atomicMass Tp +
      atomicMass Tm ≤ 6 * baseMass * atomicMass C
    rw [atomicMass_zero]
    nlinarith

theorem right_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k n m : ℕ) (hq : Q v = k + 1)
    (B : diagramSpan P Q n (m + 1)) (C : diagramSpan p q (P v) k)
    (hbudget : edgeBudget P Q n (m + 1) ≤ 1) :
    ∃ D : ABCAtomicMass.Blocks (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Function.update Q v k (v.succAbove i)) q) n m,
      (∀ U : Inputs P (Function.update Q v k) v p q,
        ABCAtomicMass.assemble D U = leftLowerOutput n m
          (transferTensorRight n m (rightTensorFamily P Q v p q k n (m + 1) hq B.val C.val U))) ∧
      ABCAtomicMass.mass D ≤ 6 * atomicMass B * atomicMass C :=
  of_right_bounds P Q v p q k n m hq (atomicMass B) (atomicMass_nonneg B) B C
    (OppositeChosenCoefficientBounds.right_coefficients P Q v p q k n m hq (atomicMass B) B C hbudget le_rfl)

theorem left_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k n m : ℕ) (hp : P v = k + 1)
    (B : diagramSpan P Q (n + 1) m) (C : diagramSpan p q k (Q v))
    (hbudget : edgeBudget P Q (n + 1) m ≤ 1) :
    ∃ D : ABCAtomicMass.Blocks (degrees (fun i => Function.update P v k (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) n m,
      (∀ U : Inputs (Function.update P v k) Q v p q,
        ABCAtomicMass.assemble D U = rightLowerOutput n m
          (transferTensorLeft n m (leftTensorFamily P Q v p q k (n + 1) m hp B.val C.val U))) ∧
      ABCAtomicMass.mass D ≤ 6 * atomicMass B * atomicMass C :=
  of_left_bounds P Q v p q k n m hp (atomicMass B) (atomicMass_nonneg B) B C
    (OppositeChosenCoefficientBounds.left_coefficients P Q v p q k n m hp (atomicMass B) B C hbudget le_rfl)

end ProjectiveTwistorEinsteinGerms.OtherLowerABCWeightedMass
end
