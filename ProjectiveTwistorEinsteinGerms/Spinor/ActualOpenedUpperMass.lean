module

public import ProjectiveTwistorEinsteinGerms.Spinor.ActualRawLowerComposition
public import ProjectiveTwistorEinsteinGerms.Spinor.ActualChosenFactorTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualOpenedUpperMass

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceAtomicMass
open BiTensorDiagonal DiagramBlockEmbedding OuterPairRepresentationCore ActualRawLowerComposition
open ActualChosenFactorTransfer TensorUpperIsometry
open scoped BigOperators

theorem left_coefficient {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k n m : ℕ) (hp : P v = k + 1)
    (B : CoefficientMap P Q (n + 1) m) (C : CoefficientMap p q k (Q v))
    (T : CoefficientMap (degrees (fun i => Function.update P v k (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) (n + 2) m)
    (hT : ∀ U : Inputs (Function.update P v k) Q v p q,
      AtomicCrossEdgeMass.observation _ _ p q (n + 2) m U T =
        leftSource P Q v p q k (n + 1) m hp B C U)
    (U : Inputs (Function.update P v k) Q v p q) :
    contractTensorLeft (n + 1) m
        (transferTensorLeft n m (leftTensorFamily P Q v p q k (n + 1) m hp B C U)) = T U := by
  rw [contractTensorLeft_transfer]
  apply joint_diagonal_injective _ _
  rw [contractTensorLeft_joint]
  change leftSource P Q v p q k (n + 1) m hp B C U = jointDiagonal (n + 2) m (T U)
  exact (hT U).symm

theorem right_coefficient {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k n m : ℕ) (hq : Q v = k + 1)
    (B : CoefficientMap P Q n (m + 1)) (C : CoefficientMap p q (P v) k)
    (T : CoefficientMap (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Function.update Q v k (v.succAbove i)) q) n (m + 2))
    (hT : ∀ U : Inputs P (Function.update Q v k) v p q,
      AtomicCrossEdgeMass.observation _ _ p q n (m + 2) U T =
        rightSource P Q v p q k n (m + 1) hq B C U)
    (U : Inputs P (Function.update Q v k) v p q) :
    contractTensorRight n (m + 1)
        (transferTensorRight n m (rightTensorFamily P Q v p q k n (m + 1) hq B C U)) = T U := by
  rw [contractTensorRight_transfer]
  apply joint_diagonal_injective _ _
  rw [contractTensorRight_joint]
  change rightSource P Q v p q k n (m + 1) hq B C U = jointDiagonal n (m + 2) (T U)
  exact (hT U).symm

/-- The ACTUAL factorial-averaged upper projection is the original
normalized upper inclusion of the same mass-bounded coefficient E. -/
theorem left_projection {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k n m : ℕ) (hp : P v = k + 1)
    (B : CoefficientMap P Q (n + 1) m) (C : CoefficientMap p q k (Q v))
    (T : CoefficientMap (degrees (fun i => Function.update P v k (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) (n + 2) m)
    (hT : ∀ U : Inputs (Function.update P v k) Q v p q,
      AtomicCrossEdgeMass.observation _ _ p q (n + 2) m U T =
        leftSource P Q v p q k (n + 1) m hp B C U)
    (U : Inputs (Function.update P v k) Q v p q) (a0 : SpinIndex) :
    upperProjectLeft (n + 1) m
        (transferTensorLeft n m (leftTensorFamily P Q v p q k (n + 1) m hp B C U)) a0 =
      leftUpper (n + 1) m (T U) a0 := by
  rw [upperProjectLeft, left_coefficient P Q v p q k n m hp B C T hT U]

theorem right_projection {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k n m : ℕ) (hq : Q v = k + 1)
    (B : CoefficientMap P Q n (m + 1)) (C : CoefficientMap p q (P v) k)
    (T : CoefficientMap (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Function.update Q v k (v.succAbove i)) q) n (m + 2))
    (hT : ∀ U : Inputs P (Function.update Q v k) v p q,
      AtomicCrossEdgeMass.observation _ _ p q n (m + 2) U T =
        rightSource P Q v p q k n (m + 1) hq B C U)
    (U : Inputs P (Function.update Q v k) v p q) (a0 : SpinIndex) :
    upperProjectRight n (m + 1)
        (transferTensorRight n m (rightTensorFamily P Q v p q k n (m + 1) hq B C U)) a0 =
      rightUpper n (m + 1) (T U) a0 := by
  rw [upperProjectRight, right_coefficient P Q v p q k n m hq B C T hT U]

theorem left_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k n m : ℕ) (hp : P v = k + 1)
    (hbudget : ((∑ i, P i) + (∑ i, Q i) - ((n + 1) + m)) / 2 ≤ 2)
    (B : diagramSpan P Q (n + 1) m) (C : diagramSpan p q k (Q v)) :
    ∃ T : diagramSpan (degrees (fun i => Function.update P v k (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) (n + 2) m,
      (∀ U : Inputs (Function.update P v k) Q v p q,
        AtomicCrossEdgeMass.observation _ _ p q (n + 2) m U T.val =
          leftSource P Q v p q k (n + 1) m hp B.val C.val U) ∧
      (∀ U : Inputs (Function.update P v k) Q v p q,
        contractTensorLeft (n + 1) m
          (transferTensorLeft n m (leftTensorFamily P Q v p q k (n + 1) m hp B.val C.val U)) = T.val U) ∧
      (∀ (U : Inputs (Function.update P v k) Q v p q) (a0 : SpinIndex),
        upperProjectLeft (n + 1) m
          (transferTensorLeft n m (leftTensorFamily P Q v p q k (n + 1) m hp B.val C.val U)) a0 =
            leftUpper (n + 1) m (T.val U) a0) ∧
      atomicMass T ≤ (2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C := by
  obtain ⟨T, hT, hb⟩ := ActualRawLowerComposition.left_exists P Q v p q k (n + 1) m hp hbudget B C
  exact ⟨T, hT, left_coefficient P Q v p q k n m hp B.val C.val T.val hT,
    left_projection P Q v p q k n m hp B.val C.val T.val hT, hb⟩

theorem right_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k n m : ℕ) (hq : Q v = k + 1)
    (hbudget : ((∑ i, P i) + (∑ i, Q i) - (n + (m + 1))) / 2 ≤ 2)
    (B : diagramSpan P Q n (m + 1)) (C : diagramSpan p q (P v) k) :
    ∃ T : diagramSpan (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Function.update Q v k (v.succAbove i)) q) n (m + 2),
      (∀ U : Inputs P (Function.update Q v k) v p q,
        AtomicCrossEdgeMass.observation _ _ p q n (m + 2) U T.val =
          rightSource P Q v p q k n (m + 1) hq B.val C.val U) ∧
      (∀ U : Inputs P (Function.update Q v k) v p q,
        contractTensorRight n (m + 1)
          (transferTensorRight n m (rightTensorFamily P Q v p q k n (m + 1) hq B.val C.val U)) = T.val U) ∧
      (∀ (U : Inputs P (Function.update Q v k) v p q) (a0 : SpinIndex),
        upperProjectRight n (m + 1)
          (transferTensorRight n m (rightTensorFamily P Q v p q k n (m + 1) hq B.val C.val U)) a0 =
            rightUpper n (m + 1) (T.val U) a0) ∧
      atomicMass T ≤ (2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C := by
  obtain ⟨T, hT, hb⟩ := ActualRawLowerComposition.right_exists P Q v p q k n (m + 1) hq hbudget B C
  exact ⟨T, hT, right_coefficient P Q v p q k n m hq B.val C.val T.val hT,
    right_projection P Q v p q k n m hq B.val C.val T.val hT, hb⟩

end ProjectiveTwistorEinsteinGerms.ActualOpenedUpperMass
end
