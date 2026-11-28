module

public import ProjectiveTwistorEinsteinGerms.Spinor.DoubleLowerABCAssembly

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.DoubleLowerWeightedABC

open FixedTangent Spinor BiTensorDiagonal ActualContractionTensor BiOpeningAlgebra BiSpinSwap
open FixedValenceDiagram FixedValenceAtomicMass FixedValenceOpeningAtoms TensorUpperIsometry
open ActualFirstOpening ActualPrimedReplacement MixedLowerReplacement
open DiagramBlockEmbedding AtomicFreeFactorExtension OuterPairRepresentationCore DoubleLowerOutputProjection

/-- Double-lower OUTER: all four original other-input shift/open cases.
The returned ABC is literally (0,0,T); C has weight ONE, and the two
chosen-spin alternatives are never summed. Original double-contraction
source and both original defining infima are retained through the same S. -/
theorem left_then_right_shift {a b : ℕ} (p q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k N M : ℕ) (hp : p v = k + 1) (hbudget : edgeBudget p q N M ≤ 2)
    (B : diagramSpan p q N M) (r s : Fin b → ℕ)
    (C : diagramSpan r s ((Function.update p v k) v) ((Function.update q v (q v + 1)) v)) :
    ∃ S : diagramSpan (Function.update p v k) (Function.update q v (q v + 1)) (N + 1) (M + 1),
    ∃ T : diagramSpan (degrees (fun i => (Function.update p v k) (v.succAbove i)) r)
        (degrees (fun i => (Function.update q v (q v + 1)) (v.succAbove i)) s) (N + 1) (M + 1),
      (∀ U : Inputs (Function.update p v k) (Function.update q v (q v + 1)) v r s,
        ABCAtomicMass.assemble ((0, 0, T) : ABCAtomicMass.Blocks _ _ (N + 1) (M + 1)) U =
          fun ab => lowerBoth (N + 1) (M + 1)
            (S.val (insertFamily (Function.update p v k) (Function.update q v (q v + 1)) v ((Function.update p v k) v) ((Function.update q v (q v + 1)) v) rfl rfl
              (C.val (innerInputs _ _ r s U)) (externalInputs _ _ r s U))) ab.1 ab.2) ∧
      ABCAtomicMass.mass ((0, 0, T) : ABCAtomicMass.Blocks _ _ (N + 1) (M + 1)) ≤
        (2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C ∧
      (∀ t : ℕ, 0 < t → t ≤ k + 1 →
        ABCAtomicMass.mass ((0, 0, T) : ABCAtomicMass.Blocks _ _ (N + 1) (M + 1)) ≤
          (4 / ((t + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C) ∧
      ∀ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ k (q v + 1)),
        jointDiagonal (N + 1) (M + 1) (S.val
          (replaceInputFamilyRight (Function.update p v k) q (baseLeft p q U v k) v (q v + 1)
            (innerLeft p v k (q v + 1) W))) =
        contractRight (fun d => contractLeft (fun c => jointDiagonal N M
          (B.val (lowerReplacement p q U v k hp (rightUpper k (q v) W d) c)))) := by
  obtain ⟨S, hb, hs⟩ := DoubleLowerOuterMass.left_then_right_shift p q v k N M hp hbudget B r s C
  obtain ⟨T, he, hm⟩ := DoubleLowerABCAssembly.of_coefficient_bound
    (Function.update p v k) (Function.update q v (q v + 1)) v r s (N + 1) (M + 1)
    ((2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B) S C hb
  refine ⟨S, T, he, hm, ?_, hs⟩
  intro t ht htk
  exact hm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (AtomicOpeningMass.inverse_degree_bound t k ht htk)
      (atomicMass_nonneg B)) (atomicMass_nonneg C))

theorem right_then_left_shift {a b : ℕ} (p q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k N M : ℕ) (hq : q v = k + 1) (hbudget : edgeBudget p q N M ≤ 2)
    (B : diagramSpan p q N M) (r s : Fin b → ℕ)
    (C : diagramSpan r s ((Function.update p v (p v + 1)) v) ((Function.update q v k) v)) :
    ∃ S : diagramSpan (Function.update p v (p v + 1)) (Function.update q v k) (N + 1) (M + 1),
    ∃ T : diagramSpan (degrees (fun i => (Function.update p v (p v + 1)) (v.succAbove i)) r)
        (degrees (fun i => (Function.update q v k) (v.succAbove i)) s) (N + 1) (M + 1),
      (∀ U : Inputs (Function.update p v (p v + 1)) (Function.update q v k) v r s,
        ABCAtomicMass.assemble ((0, 0, T) : ABCAtomicMass.Blocks _ _ (N + 1) (M + 1)) U =
          fun ab => lowerBoth (N + 1) (M + 1)
            (S.val (insertFamily (Function.update p v (p v + 1)) (Function.update q v k) v ((Function.update p v (p v + 1)) v) ((Function.update q v k) v) rfl rfl
              (C.val (innerInputs _ _ r s U)) (externalInputs _ _ r s U))) ab.1 ab.2) ∧
      ABCAtomicMass.mass ((0, 0, T) : ABCAtomicMass.Blocks _ _ (N + 1) (M + 1)) ≤
        (2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C ∧
      (∀ t : ℕ, 0 < t → t ≤ k + 1 →
        ABCAtomicMass.mass ((0, 0, T) : ABCAtomicMass.Blocks _ _ (N + 1) (M + 1)) ≤
          (4 / ((t + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C) ∧
      ∀ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ (p v + 1) k),
        jointDiagonal (N + 1) (M + 1) (S.val
          (replaceInputFamily p (Function.update q v k) (baseRight p q U v k) v (p v + 1)
            (innerRight q v (p v + 1) k W))) =
        contractLeft (fun c => contractRight (fun d => jointDiagonal N M
          (B.val (lowerReplacementRight p q U v k hq (leftUpper (p v) k W c) d)))) := by
  obtain ⟨S, hb, hs⟩ := DoubleLowerOuterMass.right_then_left_shift p q v k N M hq hbudget B r s C
  obtain ⟨T, he, hm⟩ := DoubleLowerABCAssembly.of_coefficient_bound
    (Function.update p v (p v + 1)) (Function.update q v k) v r s (N + 1) (M + 1)
    ((2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B) S C hb
  refine ⟨S, T, he, hm, ?_, hs⟩
  intro t ht htk
  exact hm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (AtomicOpeningMass.inverse_degree_bound t k ht htk)
      (atomicMass_nonneg B)) (atomicMass_nonneg C))

theorem left_then_right_open {a b : ℕ} (p q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k l N M : ℕ) (hp : p v = k + 1) (hq : q v = l + 1)
    (hbudget : edgeBudget p q N M ≤ 2) (B : diagramSpan p q N M) (r s : Fin b → ℕ)
    (C : diagramSpan r s ((Function.update p v k) v) ((Function.update q v l) v)) :
    ∃ S : diagramSpan (Function.update p v k) (Function.update q v l) (N + 1) (M + 1),
    ∃ T : diagramSpan (degrees (fun i => (Function.update p v k) (v.succAbove i)) r)
        (degrees (fun i => (Function.update q v l) (v.succAbove i)) s) (N + 1) (M + 1),
      (∀ U : Inputs (Function.update p v k) (Function.update q v l) v r s,
        ABCAtomicMass.assemble ((0, 0, T) : ABCAtomicMass.Blocks _ _ (N + 1) (M + 1)) U =
          fun ab => lowerBoth (N + 1) (M + 1)
            (S.val (insertFamily (Function.update p v k) (Function.update q v l) v ((Function.update p v k) v) ((Function.update q v l) v) rfl rfl
              (C.val (innerInputs _ _ r s U)) (externalInputs _ _ r s U))) ab.1 ab.2) ∧
      ABCAtomicMass.mass ((0, 0, T) : ABCAtomicMass.Blocks _ _ (N + 1) (M + 1)) ≤
        (2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C ∧
      (∀ t : ℕ, 0 < t → t ≤ k + 1 →
        ABCAtomicMass.mass ((0, 0, T) : ABCAtomicMass.Blocks _ _ (N + 1) (M + 1)) ≤
          (4 / ((t + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C) ∧
      ∀ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ k l),
        jointDiagonal (N + 1) (M + 1) (S.val
          (replaceInputFamilyRight (Function.update p v k) q (baseLeft p q U v k) v l
            (innerLeft p v k l W))) =
        contractRight (fun d => contractLeft (fun c => jointDiagonal N M
          (B.val (lowerReplacement p q U v k hp
            (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower k l W d)) c)))) := by
  obtain ⟨S, hb, hs⟩ := DoubleLowerOuterMass.left_then_right_open p q v k l N M hp hq hbudget B r s C
  obtain ⟨T, he, hm⟩ := DoubleLowerABCAssembly.of_coefficient_bound
    (Function.update p v k) (Function.update q v l) v r s (N + 1) (M + 1)
    ((2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B) S C hb
  refine ⟨S, T, he, hm, ?_, hs⟩
  intro t ht htk
  exact hm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (AtomicOpeningMass.inverse_degree_bound t k ht htk)
      (atomicMass_nonneg B)) (atomicMass_nonneg C))

theorem right_then_left_open {a b : ℕ} (p q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (l k N M : ℕ) (hp : p v = l + 1) (hq : q v = k + 1)
    (hbudget : edgeBudget p q N M ≤ 2) (B : diagramSpan p q N M) (r s : Fin b → ℕ)
    (C : diagramSpan r s ((Function.update p v l) v) ((Function.update q v k) v)) :
    ∃ S : diagramSpan (Function.update p v l) (Function.update q v k) (N + 1) (M + 1),
    ∃ T : diagramSpan (degrees (fun i => (Function.update p v l) (v.succAbove i)) r)
        (degrees (fun i => (Function.update q v k) (v.succAbove i)) s) (N + 1) (M + 1),
      (∀ U : Inputs (Function.update p v l) (Function.update q v k) v r s,
        ABCAtomicMass.assemble ((0, 0, T) : ABCAtomicMass.Blocks _ _ (N + 1) (M + 1)) U =
          fun ab => lowerBoth (N + 1) (M + 1)
            (S.val (insertFamily (Function.update p v l) (Function.update q v k) v ((Function.update p v l) v) ((Function.update q v k) v) rfl rfl
              (C.val (innerInputs _ _ r s U)) (externalInputs _ _ r s U))) ab.1 ab.2) ∧
      ABCAtomicMass.mass ((0, 0, T) : ABCAtomicMass.Blocks _ _ (N + 1) (M + 1)) ≤
        (2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C ∧
      (∀ t : ℕ, 0 < t → t ≤ k + 1 →
        ABCAtomicMass.mass ((0, 0, T) : ABCAtomicMass.Blocks _ _ (N + 1) (M + 1)) ≤
          (4 / ((t + 1 : ℕ) : ℝ)) * atomicMass B * atomicMass C) ∧
      ∀ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ l k),
        jointDiagonal (N + 1) (M + 1) (S.val
          (replaceInputFamily p (Function.update q v k) (baseRight p q U v k) v l
            (innerRight q v l k W))) =
        contractLeft (fun c => contractRight (fun d => jointDiagonal N M
          (B.val (lowerReplacementRight p q U v k hq
            (castTensor hp.symm rfl (TensorLowerNorm.lower l k W c)) d)))) := by
  obtain ⟨S, hb, hs⟩ := DoubleLowerOuterMass.right_then_left_open p q v l k N M hp hq hbudget B r s C
  obtain ⟨T, he, hm⟩ := DoubleLowerABCAssembly.of_coefficient_bound
    (Function.update p v l) (Function.update q v k) v r s (N + 1) (M + 1)
    ((2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B) S C hb
  refine ⟨S, T, he, hm, ?_, hs⟩
  intro t ht htk
  exact hm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (AtomicOpeningMass.inverse_degree_bound t k ht htk)
      (atomicMass_nonneg B)) (atomicMass_nonneg C))

end ProjectiveTwistorEinsteinGerms.DoubleLowerWeightedABC
end
