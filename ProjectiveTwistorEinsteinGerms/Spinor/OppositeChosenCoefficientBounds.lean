module

public import ProjectiveTwistorEinsteinGerms.Spinor.OppositeOutputProjection
public import ProjectiveTwistorEinsteinGerms.Spinor.ActualOpenedUpperMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OppositeChosenCoefficientBounds

open FixedTangent Spinor BiTensorDiagonal ActualContractionTensor BiOpeningAlgebra BiSpinSwap
open FixedValenceDiagram FixedValenceAtomicMass FixedValenceOpeningAtoms TensorUpperIsometry
open ActualFirstOpening ActualPrimedReplacement ActualChosenFactorTransfer MixedLowerReplacement
open DiagramBlockEmbedding AtomicFreeFactorExtension SpecifiedRawLowerInputs OuterPairRepresentationCore
open scoped BigOperators

/-- Actual upper and lower coefficients of the SAME original transferred
family. The two mass bounds use the original outer mass, not an assumed new norm. -/
def LeftBounds {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k n m : ℕ) (hp : P v = k + 1) (baseMass : ℝ)
    (S : diagramSpan P Q (n + 1) m) (C : diagramSpan p q k (Q v)) : Prop :=
  ∃ (Tp : diagramSpan (degrees (fun i => Function.update P v k (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) (n + 2) m)
    (Tm : diagramSpan (degrees (fun i => Function.update P v k (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) n m),
    (∀ U : Inputs (Function.update P v k) Q v p q,
      contractTensorLeft (n + 1) m (transferTensorLeft n m
        (ActualRawLowerComposition.leftTensorFamily P Q v p q k (n + 1) m hp S.val C.val U)) = Tp.val U) ∧
    (∀ (U : Inputs (Function.update P v k) Q v p q) (c : SpinIndex),
      upperProjectLeft (n + 1) m (transferTensorLeft n m
        (ActualRawLowerComposition.leftTensorFamily P Q v p q k (n + 1) m hp S.val C.val U)) c =
        leftUpper (n + 1) m (Tp.val U) c) ∧
    (∀ U : Inputs (Function.update P v k) Q v p q,
      ((((n + 1 : ℕ) : ℂ) / ((n + 2 : ℕ) : ℂ)) •
        (leftUpper n m (transferTensorLeft n m
          (ActualRawLowerComposition.leftTensorFamily P Q v p q k (n + 1) m hp S.val C.val U) 1) 0 -
         leftUpper n m (transferTensorLeft n m
          (ActualRawLowerComposition.leftTensorFamily P Q v p q k (n + 1) m hp S.val C.val U) 0) 1)) = Tm.val U) ∧
    atomicMass Tp ≤ (2 / ((k + 1 : ℕ) : ℝ)) * baseMass * atomicMass C ∧
    atomicMass Tm ≤ (2 / ((n + 1 : ℕ) : ℝ)) * baseMass * atomicMass C

def RightBounds {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k n m : ℕ) (hq : Q v = k + 1) (baseMass : ℝ)
    (S : diagramSpan P Q n (m + 1)) (C : diagramSpan p q (P v) k) : Prop :=
  ∃ (Tp : diagramSpan (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Function.update Q v k (v.succAbove i)) q) n (m + 2))
    (Tm : diagramSpan (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Function.update Q v k (v.succAbove i)) q) n m),
    (∀ U : Inputs P (Function.update Q v k) v p q,
      contractTensorRight n (m + 1) (transferTensorRight n m
        (ActualRawLowerComposition.rightTensorFamily P Q v p q k n (m + 1) hq S.val C.val U)) = Tp.val U) ∧
    (∀ (U : Inputs P (Function.update Q v k) v p q) (d : SpinIndex),
      upperProjectRight n (m + 1) (transferTensorRight n m
        (ActualRawLowerComposition.rightTensorFamily P Q v p q k n (m + 1) hq S.val C.val U)) d =
        rightUpper n (m + 1) (Tp.val U) d) ∧
    (∀ U : Inputs P (Function.update Q v k) v p q,
      ((((m + 1 : ℕ) : ℂ) / ((m + 2 : ℕ) : ℂ)) •
        (rightUpper n m (transferTensorRight n m
          (ActualRawLowerComposition.rightTensorFamily P Q v p q k n (m + 1) hq S.val C.val U) 1) 0 -
         rightUpper n m (transferTensorRight n m
          (ActualRawLowerComposition.rightTensorFamily P Q v p q k n (m + 1) hq S.val C.val U) 0) 1)) = Tm.val U) ∧
    atomicMass Tp ≤ (2 / ((k + 1 : ℕ) : ℝ)) * baseMass * atomicMass C ∧
    atomicMass Tm ≤ (2 / ((m + 1 : ℕ) : ℝ)) * baseMass * atomicMass C

private theorem mass_mono {a b : ℕ} {P Q : Fin a → ℕ} {p q : Fin b → ℕ}
    {N M L R : ℕ} (S : diagramSpan P Q N M) (C : diagramSpan p q L R)
    (c baseMass : ℝ) (hc : 0 ≤ c) (hS : atomicMass S ≤ baseMass) :
    c * atomicMass S * atomicMass C ≤ c * baseMass * atomicMass C :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hc) (atomicMass_nonneg C)

theorem left_coefficients {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k n m : ℕ) (hp : P v = k + 1) (baseMass : ℝ)
    (S : diagramSpan P Q (n + 1) m) (C : diagramSpan p q k (Q v))
    (hbudget : edgeBudget P Q (n + 1) m ≤ 1) (hS : atomicMass S ≤ baseMass) :
    LeftBounds P Q v p q k n m hp baseMass S C := by
  obtain ⟨Tp, _, hTp, hPp, hmp⟩ := ActualOpenedUpperMass.left_exists P Q v p q k n m hp
    (by change edgeBudget P Q (n + 1) m ≤ 2; omega) S C
  obtain ⟨Tm, hTm, hmm⟩ := OriginalLowerSubstitutionMass.left_exists v hp hbudget S C
  refine ⟨Tp, Tm, hTp, hPp, ?_, ?_, ?_⟩
  · intro U
    apply joint_diagonal_injective n m
    rw [OppositeOutputProjection.actual_strip_left_joint]
    exact (hTm U).symm
  · exact hmp.trans (mass_mono S C _ baseMass (by positivity) hS)
  · exact hmm.trans (mass_mono S C _ baseMass (by positivity) hS)

theorem right_coefficients {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k n m : ℕ) (hq : Q v = k + 1) (baseMass : ℝ)
    (S : diagramSpan P Q n (m + 1)) (C : diagramSpan p q (P v) k)
    (hbudget : edgeBudget P Q n (m + 1) ≤ 1) (hS : atomicMass S ≤ baseMass) :
    RightBounds P Q v p q k n m hq baseMass S C := by
  obtain ⟨Tp, _, hTp, hPp, hmp⟩ := ActualOpenedUpperMass.right_exists P Q v p q k n m hq
    (by change edgeBudget P Q n (m + 1) ≤ 2; omega) S C
  obtain ⟨Tm, hTm, hmm⟩ := OriginalLowerSubstitutionMass.right_exists v hq hbudget S C
  refine ⟨Tp, Tm, hTp, hPp, ?_, ?_, ?_⟩
  · intro U
    apply joint_diagonal_injective n m
    rw [OppositeOutputProjection.actual_strip_right_joint]
    exact (hTm U).symm
  · exact hmp.trans (mass_mono S C _ baseMass (by positivity) hS)
  · exact hmm.trans (mass_mono S C _ baseMass (by positivity) hS)

/-- No assumed mass-transfer field: BOTH original infima are obtained
after the proved coefficient-one other-spin shift of the literal raw source. -/
theorem left_after_right_shift {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k n m : ℕ) (hp : P v = k + 1)
    (hbudget : edgeBudget P Q (n + 1) m ≤ 1) (B : diagramSpan P Q (n + 1) m)
    (C : diagramSpan p q k (Function.update Q v (Q v + 1) v)) :
    ∃ S : diagramSpan P (Function.update Q v (Q v + 1)) (n + 1) (m + 1),
      LeftBounds P (Function.update Q v (Q v + 1)) v p q k n (m + 1) hp (atomicMass B) S C ∧
      ∀ (U : ∀ i, MixedInput ℂ (P i) (Q i)) (W : MixedInput ℂ k (Q v + 1)) (c : SpinIndex),
        jointDiagonal (n + 1) (m + 1) (S.val (lowerReplacement P (Function.update Q v (Q v + 1))
          (baseRight P Q U v (Q v + 1)) v k hp (innerRight Q v k (Q v + 1) W) c)) =
        contractRight (fun d => jointDiagonal (n + 1) m
          (B.val (lowerReplacement P Q U v k hp (rightUpper k (Q v) W d) c))) := by
  obtain ⟨S, hm, hb, he⟩ := OppositeContractionTransport.right_shift_through_left_lower
    P Q v k (n + 1) m hp hbudget B
  exact ⟨S, left_coefficients P _ v p q k n (m + 1) hp _ S C hb hm, he⟩

theorem right_after_left_shift {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k n m : ℕ) (hq : Q v = k + 1)
    (hbudget : edgeBudget P Q n (m + 1) ≤ 1) (B : diagramSpan P Q n (m + 1))
    (C : diagramSpan p q (Function.update P v (P v + 1) v) k) :
    ∃ S : diagramSpan (Function.update P v (P v + 1)) Q (n + 1) (m + 1),
      RightBounds (Function.update P v (P v + 1)) Q v p q k (n + 1) m hq (atomicMass B) S C ∧
      ∀ (U : ∀ i, MixedInput ℂ (P i) (Q i)) (W : MixedInput ℂ (P v + 1) k) (d : SpinIndex),
        jointDiagonal (n + 1) (m + 1) (S.val (lowerReplacementRight (Function.update P v (P v + 1)) Q
          (baseLeft P Q U v (P v + 1)) v k hq (innerLeft P v (P v + 1) k W) d)) =
        contractLeft (fun c => jointDiagonal n (m + 1)
          (B.val (lowerReplacementRight P Q U v k hq (leftUpper (P v) k W c) d))) := by
  obtain ⟨S, hm, hb, he⟩ := OppositeContractionTransport.left_shift_through_right_lower
    P Q v k n (m + 1) hq hbudget B
  exact ⟨S, right_coefficients _ Q v p q k (n + 1) m hq _ S C hb hm, he⟩

theorem left_after_right_open {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (k l n m : ℕ) (hp : P v = k + 1) (hq : Q v = l + 1)
    (hbudget : edgeBudget P Q (n + 1) m ≤ 1) (B : diagramSpan P Q (n + 1) m)
    (C : diagramSpan p q k (Function.update Q v l v)) :
    ∃ S : diagramSpan P (Function.update Q v l) (n + 1) (m + 1),
      LeftBounds P (Function.update Q v l) v p q k n (m + 1) hp (atomicMass B) S C ∧
      ∀ (U : ∀ i, MixedInput ℂ (P i) (Q i)) (W : MixedInput ℂ k l) (c : SpinIndex),
        jointDiagonal (n + 1) (m + 1) (S.val (lowerReplacement P (Function.update Q v l)
          (baseRight P Q U v l) v k hp (innerRight Q v k l W) c)) =
        contractRight (fun d => jointDiagonal (n + 1) m
          (B.val (lowerReplacement P Q U v k hp
            (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower k l W d)) c))) := by
  obtain ⟨S, hm, hb, he⟩ := OppositeContractionTransport.right_open_through_left_lower
    P Q v k l (n + 1) m hp hq hbudget B
  exact ⟨S, left_coefficients P _ v p q k n (m + 1) hp _ S C hb hm, he⟩

theorem right_after_left_open {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (l k n m : ℕ) (hp : P v = l + 1) (hq : Q v = k + 1)
    (hbudget : edgeBudget P Q n (m + 1) ≤ 1) (B : diagramSpan P Q n (m + 1))
    (C : diagramSpan p q (Function.update P v l v) k) :
    ∃ S : diagramSpan (Function.update P v l) Q (n + 1) (m + 1),
      RightBounds (Function.update P v l) Q v p q k (n + 1) m hq (atomicMass B) S C ∧
      ∀ (U : ∀ i, MixedInput ℂ (P i) (Q i)) (W : MixedInput ℂ l k) (d : SpinIndex),
        jointDiagonal (n + 1) (m + 1) (S.val (lowerReplacementRight (Function.update P v l) Q
          (baseLeft P Q U v l) v k hq (innerLeft P v l k W) d)) =
        contractLeft (fun c => jointDiagonal n (m + 1)
          (B.val (lowerReplacementRight P Q U v k hq
            (castTensor hp.symm rfl (TensorLowerNorm.lower l k W c)) d))) := by
  obtain ⟨S, hm, hb, he⟩ := OppositeContractionTransport.left_open_through_right_lower
    P Q v l k n (m + 1) hp hq hbudget B
  exact ⟨S, right_coefficients _ Q v p q k (n + 1) m hq _ S C hb hm, he⟩

end ProjectiveTwistorEinsteinGerms.OppositeChosenCoefficientBounds
end
