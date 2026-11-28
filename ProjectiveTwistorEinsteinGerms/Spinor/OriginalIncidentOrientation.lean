module

public import ProjectiveTwistorEinsteinGerms.Spinor.IncidentKernelRepresentation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalIncidentOrientation

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceShiftAtoms
open NormalizedContractionDiagram ContractionEdgeAddition BiTensorDiagonal BiContractionSeparation
open BiOpeningAlgebra BiSpinSwap CrossEdgeSubstitution ActualContractionTensor
open OuterAtomReadout OrientedOuterEdge DiagramBlockEmbedding AtomicFreeFactorExtension
open SpecifiedRawLowerInputs OuterPairRepresentationCore

variable {a b : ℕ} {P Q : Fin (a + 1) → ℕ} {p q : Fin b → ℕ} {k n m : ℕ}

/-- Original one-edge readout with both orientations, on the actual
raw-lower inserted coefficient at its specified original input position. -/
theorem left_oriented (A : Atom P Q (n + 1) m) (v : Fin (a + 1)) (hp : P v = k + 1)
    (C : CoefficientMap p q k (Q v)) (hl : A.leftEdges = 1) (hr : A.rightEdges = 0)
    (i : Fin a) (hi : 0 < P (v.succAbove i)) (sgn : ℂ)
    (ho : (A.left.owner (uniqueEdge A.leftEdges hl, 0) = v.succAbove i ∧
        A.left.owner (uniqueEdge A.leftEdges hl, 1) = v ∧ sgn = 1) ∨
      (A.left.owner (uniqueEdge A.leftEdges hl, 0) = v ∧
        A.left.owner (uniqueEdge A.leftEdges hl, 1) = v.succAbove i ∧ sgn = -1)) :
    ∀ U : Inputs (Function.update P v k) Q v p q,
      ActualRawLowerComposition.leftFamily P Q v p q k (n + 1) m hp (atomMap A) C U =
        sgn • (fun c => leftKernel
          (fun j => Function.update P v k (v.succAbove j)) (fun j => Q (v.succAbove j))
          (fun j => jointDiagonal (Function.update P v k (v.succAbove j)) (Q (v.succAbove j))
            (externalInputs _ _ p q U j)) i (k + 1)
          (lowerLeft (jointDiagonal k (Q v) (C (innerInputs _ _ p q U))) c)) := by
  intro U
  funext c
  let W := C (innerInputs _ _ p q U)
  let V := leftExternal P Q v k p q U
  have hF : (fun j => jointDiagonal (P (v.succAbove j)) (Q (v.succAbove j)) (V j)) =
      (fun j => jointDiagonal (Function.update P v k (v.succAbove j)) (Q (v.succAbove j))
        (externalInputs _ _ p q U j)) := by
    funext j
    exact leftExternal_joint P Q v k p q U j
  have hs : (fun j => P (v.succAbove j)) =
      (fun j => Function.update P v k (v.succAbove j)) := by
    funext j
    rw [Function.update_of_ne (Fin.succAbove_ne v j)]
  have hk := SpecifiedCrossEdgeInsertion.outer_left_kernel P Q v (k + 1) (Q v) hp rfl
    (TensorLowerNorm.lower k (Q v) W c) V i hi
  rw [TensorLowerNorm.joint_lower, hF, hs] at hk
  rcases ho with ⟨h₀, h₁, hsgn⟩ | ⟨h₀, h₁, hsgn⟩
  · rw [hsgn, one_smul, ActualRawLowerComposition.leftFamily,
      ActualRawLowerComposition.leftTensorFamily, OuterAtomReadout.left_value A hl hr,
      h₀, h₁, jointValue_actual]
    exact hk
  · rw [hsgn]
    simp only [Pi.smul_apply, neg_smul, one_smul]
    rw [ActualRawLowerComposition.leftFamily,
      ActualRawLowerComposition.leftTensorFamily, OuterAtomReadout.left_value A hl hr,
      h₀, h₁, reverse_left P Q _ (v.succAbove i) v (Fin.ne_succAbove v i) hi (by omega),
      jointValue_actual]
    exact congrArg (fun H : BiPoly => -H) hk

theorem right_oriented (A : Atom P Q n (m + 1)) (v : Fin (a + 1)) (hq : Q v = k + 1)
    (C : CoefficientMap p q (P v) k) (hl : A.leftEdges = 0) (hr : A.rightEdges = 1)
    (i : Fin a) (hi : 0 < Q (v.succAbove i)) (sgn : ℂ)
    (ho : (A.right.owner (uniqueEdge A.rightEdges hr, 0) = v.succAbove i ∧
        A.right.owner (uniqueEdge A.rightEdges hr, 1) = v ∧ sgn = 1) ∨
      (A.right.owner (uniqueEdge A.rightEdges hr, 0) = v ∧
        A.right.owner (uniqueEdge A.rightEdges hr, 1) = v.succAbove i ∧ sgn = -1)) :
    ∀ U : Inputs P (Function.update Q v k) v p q,
      ActualRawLowerComposition.rightFamily P Q v p q k n (m + 1) hq (atomMap A) C U =
        sgn • (fun c => rightKernel
          (fun j => P (v.succAbove j)) (fun j => Function.update Q v k (v.succAbove j))
          (fun j => jointDiagonal (P (v.succAbove j)) (Function.update Q v k (v.succAbove j))
            (externalInputs _ _ p q U j)) i (k + 1)
          (lowerRight (jointDiagonal (P v) k (C (innerInputs _ _ p q U))) c)) := by
  intro U
  funext c
  let W := C (innerInputs _ _ p q U)
  let V := rightExternal P Q v k p q U
  have hF : (fun j => jointDiagonal (P (v.succAbove j)) (Q (v.succAbove j)) (V j)) =
      (fun j => jointDiagonal (P (v.succAbove j)) (Function.update Q v k (v.succAbove j))
        (externalInputs _ _ p q U j)) := by
    funext j
    exact rightExternal_joint P Q v k p q U j
  have hs : (fun j => Q (v.succAbove j)) =
      (fun j => Function.update Q v k (v.succAbove j)) := by
    funext j
    rw [Function.update_of_ne (Fin.succAbove_ne v j)]
  have hk := SpecifiedCrossEdgeInsertion.outer_right_kernel P Q v (P v) (k + 1) rfl hq
    (TensorRightLowerNorm.rightLower (P v) k W c) V i hi
  rw [TensorRightLowerNorm.joint_rightLower, hF, hs] at hk
  rcases ho with ⟨h₀, h₁, hsgn⟩ | ⟨h₀, h₁, hsgn⟩
  · rw [hsgn, one_smul, ActualRawLowerComposition.rightFamily,
      ActualRawLowerComposition.rightTensorFamily, OuterAtomReadout.right_value A hl hr,
      h₀, h₁, jointValue_actual]
    exact hk
  · rw [hsgn]
    simp only [Pi.smul_apply, neg_smul, one_smul]
    rw [ActualRawLowerComposition.rightFamily,
      ActualRawLowerComposition.rightTensorFamily, OuterAtomReadout.right_value A hl hr,
      h₀, h₁, reverse_right P Q _ (v.succAbove i) v (Fin.ne_succAbove v i) hi (by omega),
      jointValue_actual]
    exact congrArg (fun H : BiPoly => -H) hk

end ProjectiveTwistorEinsteinGerms.OriginalIncidentOrientation
end
