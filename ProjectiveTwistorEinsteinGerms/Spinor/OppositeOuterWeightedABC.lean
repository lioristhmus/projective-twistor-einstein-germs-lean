module

public import ProjectiveTwistorEinsteinGerms.Spinor.OppositeABCSharpMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OppositeOuterWeightedABC

open FixedTangent Spinor BiTensorDiagonal ActualContractionTensor BiOpeningAlgebra BiSpinSwap
open FixedValenceDiagram FixedValenceAtomicMass FixedValenceOpeningAtoms TensorUpperIsometry
open ActualFirstOpening ActualPrimedReplacement MixedLowerReplacement
open DiagramBlockEmbedding AtomicFreeFactorExtension OuterPairRepresentationCore
open ActualChosenFactorTransfer ActualRawLowerComposition ActualOutputABCDecomposition

/-- Original chosen-upper/other-lower OUTER block. Derive the actual
ABC and retain BOTH original inverse degrees, never replacing 4/p+2/N
by a constant before the actual degree gates. Same S in both source
readbacks, arbitrary full inputs, and alternatives for the chosen spin. -/
theorem left_after_right_shift {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k n m : ℕ) (hp : P v = k + 1)
    (hbudget : edgeBudget P Q (n + 1) m ≤ 1) (B : diagramSpan P Q (n + 1) m)
    (C : diagramSpan p q k (Function.update Q v (Q v + 1) v)) :
    ∃ S : diagramSpan P (Function.update Q v (Q v + 1)) (n + 1) (m + 1),
    ∃ D : ABCAtomicMass.Blocks
        (degrees (fun i => (Function.update P v k) (v.succAbove i)) p)
        (degrees (fun i => (Function.update Q v (Q v + 1)) (v.succAbove i)) q) n (m + 1),
      (∀ U : Inputs (Function.update P v k) (Function.update Q v (Q v + 1)) v p q,
        ABCAtomicMass.assemble D U = rightLowerOutput n (m + 1) (transferTensorLeft n (m + 1) (leftTensorFamily P (Function.update Q v (Q v + 1)) v p q k (n + 1) (m + 1) hp S.val C.val U))) ∧
      ABCAtomicMass.mass D ≤ (4 / ((k + 1 : ℕ) : ℝ) + 2 / ((n + 1 : ℕ) : ℝ)) *
        atomicMass B * atomicMass C ∧
      (∀ t : ℕ, 0 < t → t ≤ k + 1 → t + 1 ≤ n + 1 →
        ABCAtomicMass.mass D ≤ (10 / ((t + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C) ∧
      ∀ (U : ∀ i, MixedInput ℂ (P i) (Q i)) (W : MixedInput ℂ k (Q v + 1)) (c : SpinIndex),
        jointDiagonal (n + 1) (m + 1) (S.val (lowerReplacement P (Function.update Q v (Q v + 1))
          (baseRight P Q U v (Q v + 1)) v k hp (innerRight Q v k (Q v + 1) W) c)) =
        contractRight (fun d => jointDiagonal (n + 1) m
          (B.val (lowerReplacement P Q U v k hp (rightUpper k (Q v) W d) c))) := by
  obtain ⟨S, hb, hs⟩ := OppositeChosenCoefficientBounds.left_after_right_shift P Q v p q k n m hp hbudget B C
  obtain ⟨D, he, hm⟩ := OppositeABCSharpMass.of_left_bounds
    P (Function.update Q v (Q v + 1)) v p q k n (m + 1) hp (atomicMass B) S C hb
  refine ⟨S, D, he, hm, ?_, hs⟩
  intro t ht htk htN
  exact hm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (OppositeABCSharpMass.inverse_degree_gain t k n ht htk htN)
      (atomicMass_nonneg B)) (atomicMass_nonneg C))

theorem right_after_left_shift {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k n m : ℕ) (hq : Q v = k + 1)
    (hbudget : edgeBudget P Q n (m + 1) ≤ 1) (B : diagramSpan P Q n (m + 1))
    (C : diagramSpan p q (Function.update P v (P v + 1) v) k) :
    ∃ S : diagramSpan (Function.update P v (P v + 1)) Q (n + 1) (m + 1),
    ∃ D : ABCAtomicMass.Blocks
        (degrees (fun i => (Function.update P v (P v + 1)) (v.succAbove i)) p)
        (degrees (fun i => (Function.update Q v k) (v.succAbove i)) q) (n + 1) m,
      (∀ U : Inputs (Function.update P v (P v + 1)) (Function.update Q v k) v p q,
        ABCAtomicMass.assemble D U = leftLowerOutput (n + 1) m (transferTensorRight (n + 1) m (rightTensorFamily (Function.update P v (P v + 1)) Q v p q k (n + 1) (m + 1) hq S.val C.val U))) ∧
      ABCAtomicMass.mass D ≤ (4 / ((k + 1 : ℕ) : ℝ) + 2 / ((m + 1 : ℕ) : ℝ)) *
        atomicMass B * atomicMass C ∧
      (∀ t : ℕ, 0 < t → t ≤ k + 1 → t + 1 ≤ m + 1 →
        ABCAtomicMass.mass D ≤ (10 / ((t + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C) ∧
      ∀ (U : ∀ i, MixedInput ℂ (P i) (Q i)) (W : MixedInput ℂ (P v + 1) k) (d : SpinIndex),
        jointDiagonal (n + 1) (m + 1) (S.val (lowerReplacementRight (Function.update P v (P v + 1)) Q
          (baseLeft P Q U v (P v + 1)) v k hq (innerLeft P v (P v + 1) k W) d)) =
        contractLeft (fun c => jointDiagonal n (m + 1)
          (B.val (lowerReplacementRight P Q U v k hq (leftUpper (P v) k W c) d))) := by
  obtain ⟨S, hb, hs⟩ := OppositeChosenCoefficientBounds.right_after_left_shift P Q v p q k n m hq hbudget B C
  obtain ⟨D, he, hm⟩ := OppositeABCSharpMass.of_right_bounds
    (Function.update P v (P v + 1)) Q v p q k (n + 1) m hq (atomicMass B) S C hb
  refine ⟨S, D, he, hm, ?_, hs⟩
  intro t ht htk htN
  exact hm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (OppositeABCSharpMass.inverse_degree_gain t k m ht htk htN)
      (atomicMass_nonneg B)) (atomicMass_nonneg C))

theorem left_after_right_open {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k l n m : ℕ) (hp : P v = k + 1) (hq : Q v = l + 1)
    (hbudget : edgeBudget P Q (n + 1) m ≤ 1) (B : diagramSpan P Q (n + 1) m)
    (C : diagramSpan p q k (Function.update Q v l v)) :
    ∃ S : diagramSpan P (Function.update Q v l) (n + 1) (m + 1),
    ∃ D : ABCAtomicMass.Blocks
        (degrees (fun i => (Function.update P v k) (v.succAbove i)) p)
        (degrees (fun i => (Function.update Q v (l)) (v.succAbove i)) q) n (m + 1),
      (∀ U : Inputs (Function.update P v k) (Function.update Q v (l)) v p q,
        ABCAtomicMass.assemble D U = rightLowerOutput n (m + 1) (transferTensorLeft n (m + 1) (leftTensorFamily P (Function.update Q v (l)) v p q k (n + 1) (m + 1) hp S.val C.val U))) ∧
      ABCAtomicMass.mass D ≤ (4 / ((k + 1 : ℕ) : ℝ) + 2 / ((n + 1 : ℕ) : ℝ)) *
        atomicMass B * atomicMass C ∧
      (∀ t : ℕ, 0 < t → t ≤ k + 1 → t + 1 ≤ n + 1 →
        ABCAtomicMass.mass D ≤ (10 / ((t + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C) ∧
      ∀ (U : ∀ i, MixedInput ℂ (P i) (Q i)) (W : MixedInput ℂ k l) (c : SpinIndex),
        jointDiagonal (n + 1) (m + 1) (S.val (lowerReplacement P (Function.update Q v l)
          (baseRight P Q U v l) v k hp (innerRight Q v k l W) c)) =
        contractRight (fun d => jointDiagonal (n + 1) m
          (B.val (lowerReplacement P Q U v k hp
            (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower k l W d)) c))) := by
  obtain ⟨S, hb, hs⟩ := OppositeChosenCoefficientBounds.left_after_right_open P Q v p q k l n m hp hq hbudget B C
  obtain ⟨D, he, hm⟩ := OppositeABCSharpMass.of_left_bounds
    P (Function.update Q v (l)) v p q k n (m + 1) hp (atomicMass B) S C hb
  refine ⟨S, D, he, hm, ?_, hs⟩
  intro t ht htk htN
  exact hm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (OppositeABCSharpMass.inverse_degree_gain t k n ht htk htN)
      (atomicMass_nonneg B)) (atomicMass_nonneg C))

theorem right_after_left_open {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (l k n m : ℕ) (hp : P v = l + 1) (hq : Q v = k + 1)
    (hbudget : edgeBudget P Q n (m + 1) ≤ 1) (B : diagramSpan P Q n (m + 1))
    (C : diagramSpan p q (Function.update P v l v) k) :
    ∃ S : diagramSpan (Function.update P v l) Q (n + 1) (m + 1),
    ∃ D : ABCAtomicMass.Blocks
        (degrees (fun i => (Function.update P v (l)) (v.succAbove i)) p)
        (degrees (fun i => (Function.update Q v k) (v.succAbove i)) q) (n + 1) m,
      (∀ U : Inputs (Function.update P v (l)) (Function.update Q v k) v p q,
        ABCAtomicMass.assemble D U = leftLowerOutput (n + 1) m (transferTensorRight (n + 1) m (rightTensorFamily (Function.update P v (l)) Q v p q k (n + 1) (m + 1) hq S.val C.val U))) ∧
      ABCAtomicMass.mass D ≤ (4 / ((k + 1 : ℕ) : ℝ) + 2 / ((m + 1 : ℕ) : ℝ)) *
        atomicMass B * atomicMass C ∧
      (∀ t : ℕ, 0 < t → t ≤ k + 1 → t + 1 ≤ m + 1 →
        ABCAtomicMass.mass D ≤ (10 / ((t + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C) ∧
      ∀ (U : ∀ i, MixedInput ℂ (P i) (Q i)) (W : MixedInput ℂ l k) (d : SpinIndex),
        jointDiagonal (n + 1) (m + 1) (S.val (lowerReplacementRight (Function.update P v l) Q
          (baseLeft P Q U v l) v k hq (innerLeft P v l k W) d)) =
        contractLeft (fun c => jointDiagonal n (m + 1)
          (B.val (lowerReplacementRight P Q U v k hq
            (castTensor hp.symm rfl (TensorLowerNorm.lower l k W c)) d))) := by
  obtain ⟨S, hb, hs⟩ := OppositeChosenCoefficientBounds.right_after_left_open P Q v p q l k n m hp hq hbudget B C
  obtain ⟨D, he, hm⟩ := OppositeABCSharpMass.of_right_bounds
    (Function.update P v (l)) Q v p q k (n + 1) m hq (atomicMass B) S C hb
  refine ⟨S, D, he, hm, ?_, hs⟩
  intro t ht htk htN
  exact hm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (OppositeABCSharpMass.inverse_degree_gain t k m ht htk htN)
      (atomicMass_nonneg B)) (atomicMass_nonneg C))

end ProjectiveTwistorEinsteinGerms.OppositeOuterWeightedABC
end
