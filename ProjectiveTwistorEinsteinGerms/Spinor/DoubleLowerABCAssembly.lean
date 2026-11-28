module

public import ProjectiveTwistorEinsteinGerms.Spinor.ABCAtomicMass
public import ProjectiveTwistorEinsteinGerms.Spinor.DoubleLowerOutputProjection
public import ProjectiveTwistorEinsteinGerms.Spinor.BiLowerStripPolynomial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.DoubleLowerABCAssembly

open FixedTangent Spinor BiTensorDiagonal ActualContractionTensor BiOpeningAlgebra BiSpinSwap
open FixedValenceDiagram FixedValenceAtomicMass FixedValenceOpeningAtoms
open DiagramBlockEmbedding AtomicFreeFactorExtension OuterPairRepresentationCore DoubleLowerOutputProjection ActualABCAssembly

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


/-- The original C block has its stipulated weight ONE; this is the SAME
weighted ABC mass, not a substitute coefficient norm. -/
theorem C_only_mass {a : ℕ} {P Q : Fin a → ℕ} {n m : ℕ}
    (T : diagramSpan P Q n m) :
    ABCAtomicMass.mass ((0, 0, T) : ABCAtomicMass.Blocks P Q n m) = atomicMass T := by
  simp [ABCAtomicMass.mass, atomicMass_zero]

/-- Exact original double raw-lower restoration on every full input. -/
theorem C_only_assemble {a : ℕ} {P Q : Fin a → ℕ} {n m : ℕ}
    (T : diagramSpan P Q n m) (U : ∀ i, MixedInput ℂ (P i) (Q i)) :
    ABCAtomicMass.assemble ((0, 0, T) : ABCAtomicMass.Blocks P Q n m) U =
      (fun ab => lowerBoth n m (T.val U) ab.1 ab.2) := by
  change restoreA n m 0 + restoreB n m 0 + restoreC n m (T.val U) = _
  rw [restoreA_zero, restoreB_zero, zero_add, zero_add]
  rfl

/-- The coefficient is DERIVED from the original specified-position
substitution in BOTH defining infima, and restored with its original two
raw lower inclusions. No output coefficient existence is postulated. -/
theorem of_coefficient_bound {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (n m : ℕ) (baseBound : ℝ)
    (B : diagramSpan P Q n m) (C : diagramSpan p q (P v) (Q v))
    (h : DoubleLowerOuterMass.CoefficientBound P Q v p q n m baseBound B C) :
    ∃ T : diagramSpan (degrees (fun i => P (v.succAbove i)) p)
        (degrees (fun i => Q (v.succAbove i)) q) n m,
      (∀ U : Inputs P Q v p q,
        ABCAtomicMass.assemble ((0, 0, T) : ABCAtomicMass.Blocks _ _ n m) U = fun ab => lowerBoth n m
          (B.val (insertFamily P Q v (P v) (Q v) rfl rfl
            (C.val (innerInputs _ _ p q U)) (externalInputs _ _ p q U))) ab.1 ab.2) ∧
      ABCAtomicMass.mass ((0, 0, T) : ABCAtomicMass.Blocks _ _ n m) ≤ baseBound * atomicMass C := by
  obtain ⟨T, he, hm⟩ := h
  refine ⟨T, ?_, ?_⟩
  · intro U
    have ht : T.val U = B.val (insertFamily P Q v (P v) (Q v) rfl rfl
        (C.val (innerInputs _ _ p q U)) (externalInputs _ _ p q U)) :=
      joint_diagonal_injective n m (he U)
    rw [C_only_assemble, ht]
  · rw [C_only_mass]
    exact hm

end ProjectiveTwistorEinsteinGerms.DoubleLowerABCAssembly
end
