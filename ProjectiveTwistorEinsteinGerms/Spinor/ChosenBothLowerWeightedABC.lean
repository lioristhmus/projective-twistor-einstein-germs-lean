module

public import ProjectiveTwistorEinsteinGerms.Spinor.OtherLowerABCWeightedMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ChosenBothLowerWeightedABC

open FixedTangent Spinor BiTensorDiagonal ActualContractionTensor BiOpeningAlgebra BiSpinSwap BiOutputTransfer
open FixedValenceDiagram FixedValenceAtomicMass FixedValenceOpeningAtoms TensorUpperIsometry
open ActualChosenFactorTransfer ActualFirstOpening ActualPrimedReplacement ActualUpperShift
open MixedLowerReplacement DiagramBlockEmbedding OuterPairRepresentationCore
open ActualRawLowerComposition ActualOutputABCDecomposition

/-- The INNER coefficient has both lower signs; the selected OUTER
factor is lower and its other factor upper. Each selected-spin theorem
is an alternative, never a sum over the two opening choices. -/
theorem left_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k l N m : ℕ) (hp : P v = k + 1) (hq : Q v = l + 1)
    (hbudget : edgeBudget P Q N (m + 1) ≤ 1) (B : diagramSpan P Q N (m + 1))
    (C : diagramSpan p q (Function.update P v k v) l) :
    ∃ S : diagramSpan (Function.update P v k) Q (N + 1) (m + 1),
    ∃ D : ABCAtomicMass.Blocks
        (degrees (fun i => Function.update P v k (v.succAbove i)) p)
        (degrees (fun i => Function.update Q v l (v.succAbove i)) q) (N + 1) m,
      (∀ U : Inputs (Function.update P v k) (Function.update Q v l) v p q,
        ABCAtomicMass.assemble D U = leftLowerOutput (N + 1) m
          (transferTensorRight (N + 1) m (rightTensorFamily (Function.update P v k) Q v p q
            l (N + 1) (m + 1) hq S.val C.val U))) ∧
      ABCAtomicMass.mass D ≤ (12 / ((k + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C ∧
      (∀ t : ℕ, 0 < t → t ≤ k + 1 →
        ABCAtomicMass.mass D ≤ (24 / ((t + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C) ∧
      ∀ (U : ∀ i, MixedInput ℂ (P i) (Q i)) (W : MixedInput ℂ k l) (d : SpinIndex),
        jointDiagonal (N + 1) (m + 1) (transferTensorRight (N + 1) m
          (fun e => S.val (lowerReplacementRight (Function.update P v k) Q (baseLeft P Q U v k) v l hq
            (innerLeft P v k l W) e)) d) =
        transferRight (m + 1) (fun e => contractLeft (fun c => jointDiagonal N (m + 1)
          (B.val (lowerReplacement P Q U v k hp
            (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower k l W e)) c)))) d := by
  obtain ⟨S, hb, hs⟩ := ChosenLowerOtherUpperMass.left_selected_other_lower P Q v p q k l N m hp hq hbudget B C
  obtain ⟨D, he, hm⟩ := OtherLowerABCWeightedMass.of_right_bounds
    (Function.update P v k) Q v p q l (N + 1) m hq
    ((2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B)
    (mul_nonneg (by positivity) (atomicMass_nonneg B)) S C hb
  have hmass : ABCAtomicMass.mass D ≤ (12 / ((k + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C := by
    calc
      _ ≤ 6 * ((2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B) * atomicMass C := hm
      _ = _ := by ring
  refine ⟨S, D, he, hmass, ?_, hs⟩
  intro t ht htk
  have hg := AtomicOpeningMass.inverse_degree_bound t k ht htk
  have hg' : (12 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 24 / ((t + 1 : ℕ) : ℝ) := by
    calc
      _ = 6 * (2 / ((k + 1 : ℕ) : ℝ)) := by ring
      _ ≤ 6 * (4 / ((t + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hg (by norm_num)
      _ = _ := by ring
  exact hmass.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hg' (atomicMass_nonneg B)) (atomicMass_nonneg C))

theorem right_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (l k n M : ℕ) (hp : P v = l + 1) (hq : Q v = k + 1)
    (hbudget : edgeBudget P Q (n + 1) M ≤ 1) (B : diagramSpan P Q (n + 1) M)
    (C : diagramSpan p q l (Function.update Q v k v)) :
    ∃ S : diagramSpan P (Function.update Q v k) (n + 1) (M + 1),
    ∃ D : ABCAtomicMass.Blocks
        (degrees (fun i => Function.update P v l (v.succAbove i)) p)
        (degrees (fun i => Function.update Q v k (v.succAbove i)) q) n (M + 1),
      (∀ U : Inputs (Function.update P v l) (Function.update Q v k) v p q,
        ABCAtomicMass.assemble D U = rightLowerOutput n (M + 1)
          (transferTensorLeft n (M + 1) (leftTensorFamily P (Function.update Q v k) v p q
            l (n + 1) (M + 1) hp S.val C.val U))) ∧
      ABCAtomicMass.mass D ≤ (12 / ((k + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C ∧
      (∀ t : ℕ, 0 < t → t ≤ k + 1 →
        ABCAtomicMass.mass D ≤ (24 / ((t + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C) ∧
      ∀ (U : ∀ i, MixedInput ℂ (P i) (Q i)) (W : MixedInput ℂ l k) (c : SpinIndex),
        jointDiagonal (n + 1) (M + 1) (transferTensorLeft n (M + 1)
          (fun e => S.val (lowerReplacement P (Function.update Q v k) (baseRight P Q U v k) v l hp
            (innerRight Q v l k W) e)) c) =
        transferLeft (n + 1) (fun e => contractRight (fun d => jointDiagonal (n + 1) M
          (B.val (lowerReplacementRight P Q U v k hq
            (castTensor hp.symm rfl (TensorLowerNorm.lower l k W e)) d)))) c := by
  obtain ⟨S, hb, hs⟩ := ChosenLowerOtherUpperMass.right_selected_other_lower P Q v p q l k n M hp hq hbudget B C
  obtain ⟨D, he, hm⟩ := OtherLowerABCWeightedMass.of_left_bounds
    P (Function.update Q v k) v p q l n (M + 1) hp
    ((2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B)
    (mul_nonneg (by positivity) (atomicMass_nonneg B)) S C hb
  have hmass : ABCAtomicMass.mass D ≤ (12 / ((k + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C := by
    calc
      _ ≤ 6 * ((2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B) * atomicMass C := hm
      _ = _ := by ring
  refine ⟨S, D, he, hmass, ?_, hs⟩
  intro t ht htk
  have hg := AtomicOpeningMass.inverse_degree_bound t k ht htk
  have hg' : (12 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 24 / ((t + 1 : ℕ) : ℝ) := by
    calc
      _ = 6 * (2 / ((k + 1 : ℕ) : ℝ)) := by ring
      _ ≤ 6 * (4 / ((t + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hg (by norm_num)
      _ = _ := by ring
  exact hmass.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hg' (atomicMass_nonneg B)) (atomicMass_nonneg C))

end ProjectiveTwistorEinsteinGerms.ChosenBothLowerWeightedABC
end
