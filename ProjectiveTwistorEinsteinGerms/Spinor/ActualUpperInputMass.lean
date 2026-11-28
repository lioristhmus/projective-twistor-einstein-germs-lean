module

public import ProjectiveTwistorEinsteinGerms.Spinor.ActualUpperInputComposition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualUpperInputMass

open FixedTangent Spinor BiTensorDiagonal BiOpeningAlgebra BiSpinSwap BiOutputTransfer
open FixedValenceDiagram FixedValenceAtomicMass FixedValenceOpeningAtoms TensorUpperIsometry
open ActualChosenFactorTransfer ActualUpperInputComposition DoubleLowerOutputProjection
open DiagramBlockEmbedding AtomicFreeFactorExtension OuterPairRepresentationCore
open scoped BigOperators

theorem raised_left_leak_budget {a : ℕ} (P Q : Fin a → ℕ) (v : Fin a) (n m : ℕ)
    (hbudget : edgeBudget P Q (n + 1) m = 0) :
    edgeBudget (Function.update P v (P v + 1)) Q n m ≤ 1 := by
  have hs := ContractionOutputDegree.sum_updated_degree
    (Function.update P v (P v + 1)) v (P v) (Function.update_self v (P v + 1) P)
  have he : Function.update (Function.update P v (P v + 1)) v (P v) = P := by
    funext i
    by_cases hi : i = v <;> simp [hi]
  rw [he] at hs
  change (∑ i, P i) + 1 = ∑ i, Function.update P v (P v + 1) i at hs
  unfold edgeBudget at *
  omega

theorem raised_right_leak_budget {a : ℕ} (P Q : Fin a → ℕ) (v : Fin a) (n m : ℕ)
    (hbudget : edgeBudget P Q n (m + 1) = 0) :
    edgeBudget P (Function.update Q v (Q v + 1)) n m ≤ 1 := by
  have hs := ContractionOutputDegree.sum_updated_degree
    (Function.update Q v (Q v + 1)) v (Q v) (Function.update_self v (Q v + 1) Q)
  have he : Function.update (Function.update Q v (Q v + 1)) v (Q v) = Q := by
    funext i
    by_cases hi : i = v <;> simp [hi]
  rw [he] at hs
  change (∑ i, Q i) + 1 = ∑ i, Function.update Q v (Q v + 1) i at hs
  unfold edgeBudget at *
  omega

/-- Both actual final coefficients, with the original source/target
coefficient spaces and the original infimum of the arbitrary inner C. -/
def LeftBounds {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (n m : ℕ) (baseMass : ℝ)
    (B : diagramSpan P Q (n + 1) m) (C : diagramSpan p q (P v + 1) (Q v)) : Prop :=
  ∃ (Tp : diagramSpan (degrees (fun i => Function.update P v (P v + 1) (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) (n + 2) m)
    (Tm : diagramSpan (degrees (fun i => Function.update P v (P v + 1) (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) n m),
    (∀ U : Inputs (Function.update P v (P v + 1)) Q v p q,
      contractTensorLeft (n + 1) m (transferTensorLeft n m
        (leftTensorFamily P Q v p q (n + 1) m B.val C.val U)) = Tp.val U) ∧
    (∀ (U : Inputs (Function.update P v (P v + 1)) Q v p q) (a0 : SpinIndex),
      upperProjectLeft (n + 1) m (transferTensorLeft n m
        (leftTensorFamily P Q v p q (n + 1) m B.val C.val U)) a0 =
        leftUpper (n + 1) m (Tp.val U) a0) ∧
    (∀ U : Inputs (Function.update P v (P v + 1)) Q v p q,
      stripTensorLeft n m (transferTensorLeft n m
        (leftTensorFamily P Q v p q (n + 1) m B.val C.val U)) = Tm.val U) ∧
    atomicMass Tp ≤ baseMass * atomicMass C ∧
    atomicMass Tm ≤ (1 / ((n + 2 : ℕ) : ℝ)) * baseMass * atomicMass C

def RightBounds {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (n m : ℕ) (baseMass : ℝ)
    (B : diagramSpan P Q n (m + 1)) (C : diagramSpan p q (P v) (Q v + 1)) : Prop :=
  ∃ (Tp : diagramSpan (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Function.update Q v (Q v + 1) (v.succAbove i)) q) n (m + 2))
    (Tm : diagramSpan (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Function.update Q v (Q v + 1) (v.succAbove i)) q) n m),
    (∀ U : Inputs P (Function.update Q v (Q v + 1)) v p q,
      contractTensorRight n (m + 1) (transferTensorRight n m
        (rightTensorFamily P Q v p q n (m + 1) B.val C.val U)) = Tp.val U) ∧
    (∀ (U : Inputs P (Function.update Q v (Q v + 1)) v p q) (a0 : SpinIndex),
      upperProjectRight n (m + 1) (transferTensorRight n m
        (rightTensorFamily P Q v p q n (m + 1) B.val C.val U)) a0 =
        rightUpper n (m + 1) (Tp.val U) a0) ∧
    (∀ U : Inputs P (Function.update Q v (Q v + 1)) v p q,
      stripTensorRight n m (transferTensorRight n m
        (rightTensorFamily P Q v p q n (m + 1) B.val C.val U)) = Tm.val U) ∧
    atomicMass Tp ≤ baseMass * atomicMass C ∧
    atomicMass Tm ≤ (1 / ((m + 2 : ℕ) : ℝ)) * baseMass * atomicMass C

theorem left_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (n m : ℕ) (baseMass : ℝ)
    (B : diagramSpan P Q (n + 1) m) (C : diagramSpan p q (P v + 1) (Q v))
    (hbudget : edgeBudget P Q (n + 1) m = 0) (hB : atomicMass B ≤ baseMass) :
    LeftBounds P Q v p q n m baseMass B C := by
  obtain ⟨Sp, hSp, hmp⟩ := AtomicSlotMass.shiftLeft_exists v B
  obtain ⟨Sm, hSm, hmm⟩ := AtomicSlotMass.leakLeft_exists v (by omega) B
  obtain ⟨Tp, hTp, hmtp⟩ := OneEdgeSubstitutionMass.substitution_exists
    (Function.update P v (P v + 1)) Q v p q (P v + 1) (Q v) (n + 2) m
    (Function.update_self v (P v + 1) P) rfl
    (by change edgeBudget (Function.update P v (P v + 1)) Q ((n + 1) + 1) m ≤ 1
        rw [OppositeContractionTransport.shifted_left_budget, hbudget]; omega) Sp C
  obtain ⟨Tm, hTm, hmtm⟩ := OneEdgeSubstitutionMass.substitution_exists
    (Function.update P v (P v + 1)) Q v p q (P v + 1) (Q v) n m
    (Function.update_self v (P v + 1) P) rfl (raised_left_leak_budget P Q v n m hbudget) Sm C
  have hc (U : Inputs (Function.update P v (P v + 1)) Q v p q) :
      contractTensorLeft (n + 1) m (transferTensorLeft n m
        (leftTensorFamily P Q v p q (n + 1) m B.val C.val U)) = Tp.val U := by
    rw [contractTensorLeft_transfer]
    apply joint_diagonal_injective (n + 2) m
    rw [contractTensorLeft_joint]
    have he := hTp U
    change jointDiagonal (n + 2) m (Tp.val U) = _ at he
    exact (he.trans (left_shift_observation P Q v p q n m B.val C.val Sp.val hSp U)).symm
  refine ⟨Tp, Tm, hc, ?_, ?_, ?_, ?_⟩
  · intro U a0
    rw [upperProjectLeft, hc U]
  · intro U
    apply joint_diagonal_injective n m
    rw [stripTensorLeft_joint]
    have he := hTm U
    change jointDiagonal n m (Tm.val U) = _ at he
    exact (he.trans (left_leak_observation P Q v p q n m B.val C.val Sm.val hSm U)).symm
  · exact hmtp.trans (mul_le_mul_of_nonneg_right (hmp.trans hB) (atomicMass_nonneg C))
  · exact hmtm.trans (mul_le_mul_of_nonneg_right
      (hmm.trans (mul_le_mul_of_nonneg_left hB (by positivity))) (atomicMass_nonneg C))

theorem right_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (n m : ℕ) (baseMass : ℝ)
    (B : diagramSpan P Q n (m + 1)) (C : diagramSpan p q (P v) (Q v + 1))
    (hbudget : edgeBudget P Q n (m + 1) = 0) (hB : atomicMass B ≤ baseMass) :
    RightBounds P Q v p q n m baseMass B C := by
  obtain ⟨Sp, hSp, hmp⟩ := AtomicSlotMass.shiftRight_exists v B
  obtain ⟨Sm, hSm, hmm⟩ := AtomicSlotMass.leakRight_exists v (by omega) B
  obtain ⟨Tp, hTp, hmtp⟩ := OneEdgeSubstitutionMass.substitution_exists
    P (Function.update Q v (Q v + 1)) v p q (P v) (Q v + 1) n (m + 2)
    rfl (Function.update_self v (Q v + 1) Q)
    (by change edgeBudget P (Function.update Q v (Q v + 1)) n ((m + 1) + 1) ≤ 1
        rw [OppositeContractionTransport.shifted_right_budget, hbudget]; omega) Sp C
  obtain ⟨Tm, hTm, hmtm⟩ := OneEdgeSubstitutionMass.substitution_exists
    P (Function.update Q v (Q v + 1)) v p q (P v) (Q v + 1) n m
    rfl (Function.update_self v (Q v + 1) Q) (raised_right_leak_budget P Q v n m hbudget) Sm C
  have hc (U : Inputs P (Function.update Q v (Q v + 1)) v p q) :
      contractTensorRight n (m + 1) (transferTensorRight n m
        (rightTensorFamily P Q v p q n (m + 1) B.val C.val U)) = Tp.val U := by
    rw [contractTensorRight_transfer]
    apply joint_diagonal_injective n (m + 2)
    rw [contractTensorRight_joint]
    have he := hTp U
    change jointDiagonal n (m + 2) (Tp.val U) = _ at he
    exact (he.trans (right_shift_observation P Q v p q n m B.val C.val Sp.val hSp U)).symm
  refine ⟨Tp, Tm, hc, ?_, ?_, ?_, ?_⟩
  · intro U a0
    rw [upperProjectRight, hc U]
  · intro U
    apply joint_diagonal_injective n m
    rw [stripTensorRight_joint]
    have he := hTm U
    change jointDiagonal n m (Tm.val U) = _ at he
    exact (he.trans (right_leak_observation P Q v p q n m B.val C.val Sm.val hSm U)).symm
  · exact hmtp.trans (mul_le_mul_of_nonneg_right (hmp.trans hB) (atomicMass_nonneg C))
  · exact hmtm.trans (mul_le_mul_of_nonneg_right
      (hmm.trans (mul_le_mul_of_nonneg_left hB (by positivity))) (atomicMass_nonneg C))

end ProjectiveTwistorEinsteinGerms.ActualUpperInputMass
end
