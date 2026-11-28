module

public import ProjectiveTwistorEinsteinGerms.Spinor.ActualUpperInputMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ChosenLowerOtherUpperMass

open FixedTangent Spinor BiTensorDiagonal ActualContractionTensor BiOpeningAlgebra BiSpinSwap BiOutputTransfer
open FixedValenceDiagram FixedValenceAtomicMass FixedValenceOpeningAtoms TensorUpperIsometry
open ActualFirstOpening ActualPrimedReplacement ActualUpperShift MixedLowerReplacement
open ActualChosenFactorTransfer DoubleLowerOutputProjection

/-- Selected left lower, other input upper: both other final coefficients
are DERIVED after the chosen opening; the literal normalized source is retained. -/
theorem left_selected_other_upper {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k N m : ℕ) (hp : P v = k + 1)
    (hbudget : edgeBudget P Q N (m + 1) ≤ 1) (B : diagramSpan P Q N (m + 1))
    (C : diagramSpan p q (Function.update P v k v) (Q v + 1)) :
    ∃ S : diagramSpan (Function.update P v k) Q (N + 1) (m + 1),
      ActualUpperInputMass.RightBounds (Function.update P v k) Q v p q (N + 1) m
        ((2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B) S C ∧
      ∀ (U : ∀ i, MixedInput ℂ (P i) (Q i)) (W : MixedInput ℂ k (Q v + 1)) (d : SpinIndex),
        jointDiagonal (N + 1) (m + 1) (transferTensorRight (N + 1) m
          (fun e => S.val (upperReplacementRight (Function.update P v k) Q (baseLeft P Q U v k) v
            (innerLeft P v k (Q v + 1) W) e)) d) =
        transferRight (m + 1) (fun e => contractLeft (fun c => jointDiagonal N (m + 1)
          (B.val (lowerReplacement P Q U v k hp (rightUpper k (Q v) W e) c)))) d := by
  obtain ⟨S, hm, _, hs⟩ := ChosenLowerOuterOpening.left_exists P Q v k N (m + 1) hp
    (by omega) B
  have hz := ChosenLowerOuterOpening.opened_left_budget_zero P Q v k N (m + 1) hp hbudget
  refine ⟨S, ActualUpperInputMass.right_exists _ Q v p q (N + 1) m _ S C hz hm, ?_⟩
  intro U W d
  rw [transferTensorRight_joint]
  apply congrArg (fun F => transferRight (m + 1) F d)
  funext e
  rw [ChosenLowerOuterOpening.upper_replace_left]
  exact hs U (rightUpper k (Q v) W e)

theorem right_selected_other_upper {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k n M : ℕ) (hq : Q v = k + 1)
    (hbudget : edgeBudget P Q (n + 1) M ≤ 1) (B : diagramSpan P Q (n + 1) M)
    (C : diagramSpan p q (P v + 1) (Function.update Q v k v)) :
    ∃ S : diagramSpan P (Function.update Q v k) (n + 1) (M + 1),
      ActualUpperInputMass.LeftBounds P (Function.update Q v k) v p q n (M + 1)
        ((2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B) S C ∧
      ∀ (U : ∀ i, MixedInput ℂ (P i) (Q i)) (W : MixedInput ℂ (P v + 1) k) (c : SpinIndex),
        jointDiagonal (n + 1) (M + 1) (transferTensorLeft n (M + 1)
          (fun e => S.val (upperReplacementLeft P (Function.update Q v k) (baseRight P Q U v k) v
            (innerRight Q v (P v + 1) k W) e)) c) =
        transferLeft (n + 1) (fun e => contractRight (fun d => jointDiagonal (n + 1) M
          (B.val (lowerReplacementRight P Q U v k hq (leftUpper (P v) k W e) d)))) c := by
  obtain ⟨S, hm, _, hs⟩ := ChosenLowerOuterOpening.right_exists P Q v k (n + 1) M hq
    (by omega) B
  have hz := ChosenLowerOuterOpening.opened_right_budget_zero P Q v k (n + 1) M hq hbudget
  refine ⟨S, ActualUpperInputMass.left_exists P _ v p q n (M + 1) _ S C hz hm, ?_⟩
  intro U W c
  rw [transferTensorLeft_joint]
  apply congrArg (fun F => transferLeft (n + 1) F c)
  funext e
  rw [ChosenLowerOuterOpening.upper_replace_right]
  exact hs U (leftUpper (P v) k W e)

/-- Selected left lower, other input lower: the other raw-lower upper
and lower coefficients keep the same original chosen 2/p gain. -/
theorem left_selected_other_lower {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k l N m : ℕ) (hp : P v = k + 1) (hq : Q v = l + 1)
    (hbudget : edgeBudget P Q N (m + 1) ≤ 1) (B : diagramSpan P Q N (m + 1))
    (C : diagramSpan p q (Function.update P v k v) l) :
    ∃ S : diagramSpan (Function.update P v k) Q (N + 1) (m + 1),
      OppositeChosenCoefficientBounds.RightBounds (Function.update P v k) Q v p q l (N + 1) m hq
        ((2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B) S C ∧
      ∀ (U : ∀ i, MixedInput ℂ (P i) (Q i)) (W : MixedInput ℂ k l) (d : SpinIndex),
        jointDiagonal (N + 1) (m + 1) (transferTensorRight (N + 1) m
          (fun e => S.val (lowerReplacementRight (Function.update P v k) Q (baseLeft P Q U v k) v l hq
            (innerLeft P v k l W) e)) d) =
        transferRight (m + 1) (fun e => contractLeft (fun c => jointDiagonal N (m + 1)
          (B.val (lowerReplacement P Q U v k hp
            (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower k l W e)) c)))) d := by
  obtain ⟨S, hm, hb, hs⟩ := ChosenLowerOuterOpening.left_exists P Q v k N (m + 1) hp
    (by omega) B
  refine ⟨S, OppositeChosenCoefficientBounds.right_coefficients _ Q v p q l (N + 1) m hq _ S C hb hm, ?_⟩
  intro U W d
  rw [transferTensorRight_joint]
  apply congrArg (fun F => transferRight (m + 1) F d)
  funext e
  rw [lower_replace_left]
  exact hs U (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower k l W e))

theorem right_selected_other_lower {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (l k n M : ℕ) (hp : P v = l + 1) (hq : Q v = k + 1)
    (hbudget : edgeBudget P Q (n + 1) M ≤ 1) (B : diagramSpan P Q (n + 1) M)
    (C : diagramSpan p q l (Function.update Q v k v)) :
    ∃ S : diagramSpan P (Function.update Q v k) (n + 1) (M + 1),
      OppositeChosenCoefficientBounds.LeftBounds P (Function.update Q v k) v p q l n (M + 1) hp
        ((2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B) S C ∧
      ∀ (U : ∀ i, MixedInput ℂ (P i) (Q i)) (W : MixedInput ℂ l k) (c : SpinIndex),
        jointDiagonal (n + 1) (M + 1) (transferTensorLeft n (M + 1)
          (fun e => S.val (lowerReplacement P (Function.update Q v k) (baseRight P Q U v k) v l hp
            (innerRight Q v l k W) e)) c) =
        transferLeft (n + 1) (fun e => contractRight (fun d => jointDiagonal (n + 1) M
          (B.val (lowerReplacementRight P Q U v k hq
            (castTensor hp.symm rfl (TensorLowerNorm.lower l k W e)) d)))) c := by
  obtain ⟨S, hm, hb, hs⟩ := ChosenLowerOuterOpening.right_exists P Q v k (n + 1) M hq
    (by omega) B
  refine ⟨S, OppositeChosenCoefficientBounds.left_coefficients P _ v p q l n (M + 1) hp _ S C hb hm, ?_⟩
  intro U W c
  rw [transferTensorLeft_joint]
  apply congrArg (fun F => transferLeft (n + 1) F c)
  funext e
  rw [lower_replace_right]
  exact hs U (castTensor hp.symm rfl (TensorLowerNorm.lower l k W e))

/-- Final lower coefficients in the independent factor commute with the
selected original raw lower. Together with the already proved upper
commutation and raw-lower strip identity, this restores both actual projections. -/
theorem strip_right_lower_left (n m : ℕ) (T : SpinIndex → MixedInput ℂ n (m + 1)) (a : SpinIndex) :
    stripTensorRight (n + 1) m (fun d => TensorLowerNorm.lower n (m + 1) (T d) a) =
      TensorLowerNorm.lower n m (stripTensorRight n m T) a := by
  apply joint_diagonal_injective (n + 1) m
  rw [stripTensorRight_joint, TensorLowerNorm.joint_lower, stripTensorRight_joint]
  simp_rw [TensorLowerNorm.joint_lower]
  exact OppositeOutputProjection.strip_right_lower_left (m + 1)
    (fun d => jointDiagonal n (m + 1) (T d)) a

theorem strip_left_lower_right (n m : ℕ) (T : SpinIndex → MixedInput ℂ (n + 1) m) (b : SpinIndex) :
    stripTensorLeft n (m + 1) (fun c => TensorRightLowerNorm.rightLower (n + 1) m (T c) b) =
      TensorRightLowerNorm.rightLower n m (stripTensorLeft n m T) b := by
  apply joint_diagonal_injective n (m + 1)
  rw [stripTensorLeft_joint, TensorRightLowerNorm.joint_rightLower, stripTensorLeft_joint]
  simp_rw [TensorRightLowerNorm.joint_rightLower]
  exact OppositeOutputProjection.strip_left_lower_right (n + 1)
    (fun c => jointDiagonal (n + 1) m (T c)) b

end ProjectiveTwistorEinsteinGerms.ChosenLowerOtherUpperMass
end
