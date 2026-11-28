module

public import ProjectiveTwistorEinsteinGerms.Spinor.OppositeChosenCoefficientBounds

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ChosenLowerOuterOpening

open FixedTangent Spinor BiTensorDiagonal ActualContractionTensor BiOpeningAlgebra BiSpinSwap
open FixedValenceDiagram FixedValenceAtomicMass FixedValenceOpeningAtoms TensorUpperIsometry
open ActualFirstOpening ActualPrimedReplacement ActualUpperShift MixedLowerReplacement
open scoped BigOperators

theorem upper_replace_left {a : ℕ} (p q : Fin a → ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a) (k : ℕ)
    (W : MixedInput ℂ k (q v + 1)) (d : SpinIndex) :
    upperReplacementRight (Function.update p v k) q (baseLeft p q U v k) v
        (innerLeft p v k (q v + 1) W) d =
      replaceInputFamily p q U v k (rightUpper k (q v) W d) := by
  funext i
  apply joint_diagonal_injective (Function.update p v k i) (q i)
  rw [congrFun (joint_upperReplacementRight (Function.update p v k) q (baseLeft p q U v k) v
    (innerLeft p v k (q v + 1) W) d) i,
    congrFun (joint_replaceInputFamily p q U v k (rightUpper k (q v) W d)) i]
  by_cases hi : i = v
  · subst i
    conv_lhs => rw [Function.update_self]
    conv_rhs => rw [Function.update_self]
    rw [joint_rightUpper]
    simp only [innerLeft, joint_castTensor]
  · conv_lhs => rw [Function.update_of_ne hi]
    conv_rhs => rw [Function.update_of_ne hi]
    exact (congrFun (joint_replaceInputFamily p q U v k 0) i).trans (Function.update_of_ne hi _ _)

theorem upper_replace_right {a : ℕ} (p q : Fin a → ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a) (k : ℕ)
    (W : MixedInput ℂ (p v + 1) k) (c : SpinIndex) :
    upperReplacementLeft p (Function.update q v k) (baseRight p q U v k) v
        (innerRight q v (p v + 1) k W) c =
      replaceInputFamilyRight p q U v k (leftUpper (p v) k W c) := by
  funext i
  apply joint_diagonal_injective (p i) (Function.update q v k i)
  rw [congrFun (joint_upperReplacementLeft p (Function.update q v k) (baseRight p q U v k) v
    (innerRight q v (p v + 1) k W) c) i,
    congrFun (joint_replaceInputFamilyRight p q U v k (leftUpper (p v) k W c)) i]
  by_cases hi : i = v
  · subst i
    conv_lhs => rw [Function.update_self]
    conv_rhs => rw [Function.update_self]
    rw [joint_leftUpper]
    simp only [innerRight, joint_castTensor]
  · conv_lhs => rw [Function.update_of_ne hi]
    conv_rhs => rw [Function.update_of_ne hi]
    exact (congrFun (joint_replaceInputFamilyRight p q U v k 0) i).trans (Function.update_of_ne hi _ _)

theorem opened_left_budget_zero {a : ℕ} (p q : Fin a → ℕ) (v : Fin a) (k N M : ℕ)
    (hp : p v = k + 1) (hbudget : edgeBudget p q N M ≤ 1) :
    edgeBudget (Function.update p v k) q (N + 1) M = 0 := by
  have hs := ContractionOutputDegree.sum_updated_degree p v k hp
  change (∑ i, Function.update p v k i) + 1 = ∑ i, p i at hs
  unfold edgeBudget at *
  omega

theorem opened_right_budget_zero {a : ℕ} (p q : Fin a → ℕ) (v : Fin a) (k N M : ℕ)
    (hq : q v = k + 1) (hbudget : edgeBudget p q N M ≤ 1) :
    edgeBudget p (Function.update q v k) N (M + 1) = 0 := by
  have hs := ContractionOutputDegree.sum_updated_degree q v k hq
  change (∑ i, Function.update q v k i) + 1 = ∑ i, q i at hs
  unfold edgeBudget at *
  omega

/-- The original chosen lower is contracted FIRST. The opened coefficient
exists in the original span; its inverse degree and valence budget are derived. -/
theorem left_exists {a : ℕ} (p q : Fin (a + 1) → ℕ) (v : Fin (a + 1)) (k N M : ℕ)
    (hp : p v = k + 1) (hbudget : edgeBudget p q N M ≤ 2) (B : diagramSpan p q N M) :
    ∃ S : diagramSpan (Function.update p v k) q (N + 1) M,
      atomicMass S ≤ (2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B ∧
      edgeBudget (Function.update p v k) q (N + 1) M ≤ 1 ∧
      ∀ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ k (q v)),
        jointDiagonal (N + 1) M (S.val (replaceInputFamily p q U v k W)) =
          contractLeft (fun c => jointDiagonal N M (B.val (lowerReplacement p q U v k hp W c))) := by
  obtain ⟨S, he, hm⟩ := AtomicOpeningMass.openingLeft_two_exists v k hp B hbudget
  refine ⟨S, hm, OneEdgeSubstitutionMass.opened_left_budget p q v k N M hp hbudget, ?_⟩
  intro U W
  exact he (U, W)

theorem right_exists {a : ℕ} (p q : Fin (a + 1) → ℕ) (v : Fin (a + 1)) (k N M : ℕ)
    (hq : q v = k + 1) (hbudget : edgeBudget p q N M ≤ 2) (B : diagramSpan p q N M) :
    ∃ S : diagramSpan p (Function.update q v k) N (M + 1),
      atomicMass S ≤ (2 / ((k + 1 : ℕ) : ℝ)) * atomicMass B ∧
      edgeBudget p (Function.update q v k) N (M + 1) ≤ 1 ∧
      ∀ (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ (p v) k),
        jointDiagonal N (M + 1) (S.val (replaceInputFamilyRight p q U v k W)) =
          contractRight (fun d => jointDiagonal N M (B.val (lowerReplacementRight p q U v k hq W d))) := by
  obtain ⟨S, he, hm⟩ := AtomicOpeningMass.openingRight_two_exists v k hq B hbudget
  refine ⟨S, hm, OneEdgeSubstitutionMass.opened_right_budget p q v k N M hq hbudget, ?_⟩
  intro U W
  exact he (U, W)

end ProjectiveTwistorEinsteinGerms.ChosenLowerOuterOpening
end
