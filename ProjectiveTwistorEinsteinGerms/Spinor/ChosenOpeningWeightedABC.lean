module

public import ProjectiveTwistorEinsteinGerms.Spinor.ActualChosenABCWeightedMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ChosenOpeningWeightedABC

open FixedTangent Spinor BiTensorDiagonal BiOpeningAlgebra BiSpinSwap BiOutputTransfer
open FixedValenceDiagram FixedValenceAtomicMass FixedValenceOpeningAtoms
open ActualChosenFactorTransfer ActualFirstOpening ActualPrimedReplacement ActualUpperShift
open MixedLowerReplacement DiagramBlockEmbedding OuterPairRepresentationCore
open ActualUpperInputComposition ActualOutputABCDecomposition

/-- The actual opened S and the weighted A,0,C coefficient triple are
derived from the original B and C. The original two-free-index source is
retained as an equality for all full old inputs and independent inner W. -/
theorem left_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k N m : ℕ) (hp : P v = k + 1)
    (hbudget : edgeBudget P Q N (m + 1) ≤ 1) (B : diagramSpan P Q N (m + 1))
    (C : diagramSpan p q (Function.update P v k v) (Q v + 1)) :
    ∃ S : diagramSpan (Function.update P v k) Q (N + 1) (m + 1),
    ∃ D : ABCAtomicMass.Blocks
        (degrees (fun i => Function.update P v k (v.succAbove i)) p)
        (degrees (fun i => Function.update Q v (Q v + 1) (v.succAbove i)) q) (N + 1) m,
      (∀ U : Inputs (Function.update P v k) (Function.update Q v (Q v + 1)) v p q,
        ABCAtomicMass.assemble D U = leftLowerOutput (N + 1) m
          (transferTensorRight (N + 1) m
            (rightTensorFamily (Function.update P v k) Q v p q (N + 1) (m + 1) S.val C.val U))) ∧
      ABCAtomicMass.mass D ≤ (6 / ((k + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C ∧
      (∀ t : ℕ, 0 < t → t ≤ k + 1 →
        ABCAtomicMass.mass D ≤ (12 / ((t + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C) ∧
      ∀ (U : ∀ i, MixedInput ℂ (P i) (Q i)) (W : MixedInput ℂ k (Q v + 1)) (d : SpinIndex),
        jointDiagonal (N + 1) (m + 1) (transferTensorRight (N + 1) m
          (fun e => S.val (upperReplacementRight (Function.update P v k) Q (baseLeft P Q U v k) v
            (innerLeft P v k (Q v + 1) W) e)) d) =
        transferRight (m + 1) (fun e => contractLeft (fun c => jointDiagonal N (m + 1)
          (B.val (lowerReplacement P Q U v k hp (TensorUpperIsometry.rightUpper k (Q v) W e) c)))) d := by
  obtain ⟨S, hb, hs⟩ := ChosenLowerOtherUpperMass.left_selected_other_upper P Q v p q k N m hp hbudget B C
  obtain ⟨D, he, hm⟩ := ActualChosenABCWeightedMass.of_right_bounds
    (Function.update P v k) Q v p q (N + 1) m
    ((2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B) S C hb
  have hmass : ABCAtomicMass.mass D ≤ (6 / ((k + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C := by
    calc
      _ ≤ 3 * ((2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B) * atomicMass C := hm
      _ = _ := by ring
  refine ⟨S, D, he, hmass, ?_, hs⟩
  intro t ht htk
  have hg := AtomicOpeningMass.inverse_degree_bound t k ht htk
  have hg' : (6 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 12 / ((t + 1 : ℕ) : ℝ) := by
    calc
      _ = 3 * (2 / ((k + 1 : ℕ) : ℝ)) := by ring
      _ ≤ 3 * (4 / ((t + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hg (by norm_num)
      _ = _ := by ring
  exact hmass.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hg' (atomicMass_nonneg B)) (atomicMass_nonneg C))

theorem right_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k n M : ℕ) (hq : Q v = k + 1)
    (hbudget : edgeBudget P Q (n + 1) M ≤ 1) (B : diagramSpan P Q (n + 1) M)
    (C : diagramSpan p q (P v + 1) (Function.update Q v k v)) :
    ∃ S : diagramSpan P (Function.update Q v k) (n + 1) (M + 1),
    ∃ D : ABCAtomicMass.Blocks
        (degrees (fun i => Function.update P v (P v + 1) (v.succAbove i)) p)
        (degrees (fun i => Function.update Q v k (v.succAbove i)) q) n (M + 1),
      (∀ U : Inputs (Function.update P v (P v + 1)) (Function.update Q v k) v p q,
        ABCAtomicMass.assemble D U = rightLowerOutput n (M + 1)
          (transferTensorLeft n (M + 1)
            (leftTensorFamily P (Function.update Q v k) v p q (n + 1) (M + 1) S.val C.val U))) ∧
      ABCAtomicMass.mass D ≤ (6 / ((k + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C ∧
      (∀ t : ℕ, 0 < t → t ≤ k + 1 →
        ABCAtomicMass.mass D ≤ (12 / ((t + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C) ∧
      ∀ (U : ∀ i, MixedInput ℂ (P i) (Q i)) (W : MixedInput ℂ (P v + 1) k) (c : SpinIndex),
        jointDiagonal (n + 1) (M + 1) (transferTensorLeft n (M + 1)
          (fun e => S.val (upperReplacementLeft P (Function.update Q v k) (baseRight P Q U v k) v
            (innerRight Q v (P v + 1) k W) e)) c) =
        transferLeft (n + 1) (fun e => contractRight (fun d => jointDiagonal (n + 1) M
          (B.val (lowerReplacementRight P Q U v k hq
            (TensorUpperIsometry.leftUpper (P v) k W e) d)))) c := by
  obtain ⟨S, hb, hs⟩ := ChosenLowerOtherUpperMass.right_selected_other_upper P Q v p q k n M hq hbudget B C
  obtain ⟨D, he, hm⟩ := ActualChosenABCWeightedMass.of_left_bounds
    P (Function.update Q v k) v p q n (M + 1)
    ((2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B) S C hb
  have hmass : ABCAtomicMass.mass D ≤ (6 / ((k + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C := by
    calc
      _ ≤ 3 * ((2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B) * atomicMass C := hm
      _ = _ := by ring
  refine ⟨S, D, he, hmass, ?_, hs⟩
  intro t ht htk
  have hg := AtomicOpeningMass.inverse_degree_bound t k ht htk
  have hg' : (6 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 12 / ((t + 1 : ℕ) : ℝ) := by
    calc
      _ = 3 * (2 / ((k + 1 : ℕ) : ℝ)) := by ring
      _ ≤ 3 * (4 / ((t + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hg (by norm_num)
      _ = _ := by ring
  exact hmass.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hg' (atomicMass_nonneg B)) (atomicMass_nonneg C))

end ProjectiveTwistorEinsteinGerms.ChosenOpeningWeightedABC
end
