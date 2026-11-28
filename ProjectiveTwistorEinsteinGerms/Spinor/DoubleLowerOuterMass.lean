module

public import ProjectiveTwistorEinsteinGerms.Spinor.DoubleLowerOuterTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.DoubleLowerOuterMass

open FixedTangent Spinor BiTensorDiagonal ActualContractionTensor BiOpeningAlgebra BiSpinSwap
open FixedValenceDiagram FixedValenceAtomicMass FixedValenceOpeningAtoms TensorUpperIsometry
open ActualFirstOpening ActualPrimedReplacement MixedLowerReplacement
open DiagramBlockEmbedding AtomicFreeFactorExtension OuterPairRepresentationCore

/-- The literal specified-position substitution, on all original mixed
inputs. The bound is in the ORIGINAL defining infimum of the inner coefficient. -/
def CoefficientBound {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M : ℕ) (baseBound : ℝ)
    (B : diagramSpan P Q N M) (C : diagramSpan p q (P v) (Q v)) : Prop :=
  ∃ T : diagramSpan (degrees (fun i => P (v.succAbove i)) p)
      (degrees (fun i => Q (v.succAbove i)) q) N M,
    (∀ U : Inputs P Q v p q, AtomicCrossEdgeMass.observation _ _ p q N M U T.val =
      jointDiagonal N M (B.val (insertFamily P Q v (P v) (Q v) rfl rfl
        (C.val (innerInputs _ _ p q U)) (externalInputs _ _ p q U)))) ∧
      atomicMass T ≤ baseBound * atomicMass C

theorem coefficient_bound {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M : ℕ) (baseBound : ℝ)
    (B : diagramSpan P Q N M) (C : diagramSpan p q (P v) (Q v))
    (hbudget : edgeBudget P Q N M ≤ 1) (hB : atomicMass B ≤ baseBound) :
    CoefficientBound P Q v p q N M baseBound B C := by
  obtain ⟨T, he, hm⟩ := OneEdgeSubstitutionMass.substitution_exists P Q v p q
    (P v) (Q v) N M rfl rfl hbudget B C
  exact ⟨T, he, hm.trans (mul_le_mul_of_nonneg_right hB (atomicMass_nonneg C))⟩

theorem left_then_right_shift {a b : ℕ} (p q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k N M : ℕ) (hp : p v = k + 1) (hbudget : edgeBudget p q N M ≤ 2)
    (B : diagramSpan p q N M) (r s : Fin b → ℕ)
    (C : diagramSpan r s ((Function.update p v k) v) ((Function.update q v (q v + 1)) v)) :
    ∃ T : diagramSpan (Function.update p v k) (Function.update q v (q v + 1)) (N + 1) (M + 1),
      CoefficientBound (Function.update p v k) (Function.update q v (q v + 1)) v r s (N + 1) (M + 1)
        ((2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B) T C ∧
      ∀ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ k (q v + 1)),
        jointDiagonal (N + 1) (M + 1) (T.val
          (replaceInputFamilyRight (Function.update p v k) q (baseLeft p q U v k) v (q v + 1)
            (innerLeft p v k (q v + 1) W))) =
        contractRight (fun d => contractLeft (fun c => jointDiagonal N M
          (B.val (lowerReplacement p q U v k hp (rightUpper k (q v) W d) c)))) := by
  obtain ⟨T, hm, hb, he⟩ := DoubleLowerOuterTransfer.left_then_right_shift p q v k N M hp hbudget B
  exact ⟨T, coefficient_bound _ _ v r s (N + 1) (M + 1) _ T C hb hm, he⟩

theorem right_then_left_shift {a b : ℕ} (p q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k N M : ℕ) (hq : q v = k + 1) (hbudget : edgeBudget p q N M ≤ 2)
    (B : diagramSpan p q N M) (r s : Fin b → ℕ)
    (C : diagramSpan r s ((Function.update p v (p v + 1)) v) ((Function.update q v k) v)) :
    ∃ T : diagramSpan (Function.update p v (p v + 1)) (Function.update q v k) (N + 1) (M + 1),
      CoefficientBound (Function.update p v (p v + 1)) (Function.update q v k) v r s (N + 1) (M + 1)
        ((2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B) T C ∧
      ∀ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ (p v + 1) k),
        jointDiagonal (N + 1) (M + 1) (T.val
          (replaceInputFamily p (Function.update q v k) (baseRight p q U v k) v (p v + 1)
            (innerRight q v (p v + 1) k W))) =
        contractLeft (fun c => contractRight (fun d => jointDiagonal N M
          (B.val (lowerReplacementRight p q U v k hq (leftUpper (p v) k W c) d)))) := by
  obtain ⟨T, hm, hb, he⟩ := DoubleLowerOuterTransfer.right_then_left_shift p q v k N M hq hbudget B
  exact ⟨T, coefficient_bound _ _ v r s (N + 1) (M + 1) _ T C hb hm, he⟩

theorem left_then_right_open {a b : ℕ} (p q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k l N M : ℕ) (hp : p v = k + 1) (hq : q v = l + 1)
    (hbudget : edgeBudget p q N M ≤ 2) (B : diagramSpan p q N M) (r s : Fin b → ℕ)
    (C : diagramSpan r s ((Function.update p v k) v) ((Function.update q v l) v)) :
    ∃ T : diagramSpan (Function.update p v k) (Function.update q v l) (N + 1) (M + 1),
      CoefficientBound (Function.update p v k) (Function.update q v l) v r s (N + 1) (M + 1)
        ((2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B) T C ∧
      ∀ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ k l),
        jointDiagonal (N + 1) (M + 1) (T.val
          (replaceInputFamilyRight (Function.update p v k) q (baseLeft p q U v k) v l
            (innerLeft p v k l W))) =
        contractRight (fun d => contractLeft (fun c => jointDiagonal N M
          (B.val (lowerReplacement p q U v k hp
            (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower k l W d)) c)))) := by
  obtain ⟨T, hm, hb, he⟩ := DoubleLowerOuterTransfer.left_then_right_open p q v k l N M hp hq hbudget B
  exact ⟨T, coefficient_bound _ _ v r s (N + 1) (M + 1) _ T C hb hm, he⟩

theorem right_then_left_open {a b : ℕ} (p q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (l k N M : ℕ) (hp : p v = l + 1) (hq : q v = k + 1)
    (hbudget : edgeBudget p q N M ≤ 2) (B : diagramSpan p q N M) (r s : Fin b → ℕ)
    (C : diagramSpan r s ((Function.update p v l) v) ((Function.update q v k) v)) :
    ∃ T : diagramSpan (Function.update p v l) (Function.update q v k) (N + 1) (M + 1),
      CoefficientBound (Function.update p v l) (Function.update q v k) v r s (N + 1) (M + 1)
        ((2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B) T C ∧
      ∀ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ l k),
        jointDiagonal (N + 1) (M + 1) (T.val
          (replaceInputFamily p (Function.update q v k) (baseRight p q U v k) v l
            (innerRight q v l k W))) =
        contractLeft (fun c => contractRight (fun d => jointDiagonal N M
          (B.val (lowerReplacementRight p q U v k hq
            (castTensor hp.symm rfl (TensorLowerNorm.lower l k W c)) d)))) := by
  obtain ⟨T, hm, hb, he⟩ := DoubleLowerOuterTransfer.right_then_left_open p q v l k N M hp hq hbudget B
  exact ⟨T, coefficient_bound _ _ v r s (N + 1) (M + 1) _ T C hb hm, he⟩

end ProjectiveTwistorEinsteinGerms.DoubleLowerOuterMass
end
