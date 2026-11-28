module

public import ProjectiveTwistorEinsteinGerms.Spinor.OpenedOneEdgeSubstitution

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.SpecifiedRawLowerInputs

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceShiftAtoms
open BiTensorDiagonal ActualContractionTensor DiagramBlockEmbedding AtomicFreeFactorExtension
open ActualFirstOpening ActualPrimedReplacement OuterPairRepresentationCore

def leftExternal {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k : ℕ) (p q : Fin b → ℕ) (U : Inputs (Function.update P v k) Q v p q) :
    ∀ i : Fin a, MixedInput ℂ (P (v.succAbove i)) (Q (v.succAbove i)) := fun i =>
  castTensor (Function.update_of_ne (Fin.succAbove_ne v i) k P) rfl
    (externalInputs _ _ p q U i)

def rightExternal {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k : ℕ) (p q : Fin b → ℕ) (U : Inputs P (Function.update Q v k) v p q) :
    ∀ i : Fin a, MixedInput ℂ (P (v.succAbove i)) (Q (v.succAbove i)) := fun i =>
  castTensor rfl (Function.update_of_ne (Fin.succAbove_ne v i) k Q)
    (externalInputs _ _ p q U i)

theorem leftExternal_joint {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k : ℕ) (p q : Fin b → ℕ) (U : Inputs (Function.update P v k) Q v p q) (i : Fin a) :
    jointDiagonal (P (v.succAbove i)) (Q (v.succAbove i)) (leftExternal P Q v k p q U i) =
      jointDiagonal (Function.update P v k (v.succAbove i)) (Q (v.succAbove i))
        (externalInputs _ _ p q U i) := cast_joint _ rfl _

theorem rightExternal_joint {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k : ℕ) (p q : Fin b → ℕ) (U : Inputs P (Function.update Q v k) v p q) (i : Fin a) :
    jointDiagonal (P (v.succAbove i)) (Q (v.succAbove i)) (rightExternal P Q v k p q U i) =
      jointDiagonal (P (v.succAbove i)) (Function.update Q v k (v.succAbove i))
        (externalInputs _ _ p q U i) := cast_joint rfl _ _

/-- The zero at the ORIGINAL replaced slot is overwritten before every
evaluation. No new scalar input or dummy occurrence is introduced. -/
def baseFamily {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (V : ∀ i : Fin a, MixedInput ℂ (P (v.succAbove i)) (Q (v.succAbove i))) :
    ∀ i, MixedInput ℂ (P i) (Q i) := Fin.insertNth v 0 V

theorem left_replace_insert {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k : ℕ) (p q : Fin b → ℕ) (U : Inputs (Function.update P v k) Q v p q)
    (W : MixedInput ℂ k (Q v)) :
    replaceInputFamily P Q (baseFamily P Q v (leftExternal P Q v k p q U)) v k W =
      insertFamily (Function.update P v k) Q v k (Q v) (Function.update_self v k P) rfl W
        (externalInputs _ _ p q U) := by
  funext j
  apply joint_diagonal_injective _ _
  rw [congrFun (joint_replaceInputFamily P Q
    (baseFamily P Q v (leftExternal P Q v k p q U)) v k W) j]
  rcases Fin.eq_self_or_eq_succAbove v j with rfl | ⟨i, rfl⟩
  · rw [Function.update_self, insert_joint_same]
  · rw [Function.update_of_ne (Fin.succAbove_ne v i)]
    change jointDiagonal (P (v.succAbove i)) (Q (v.succAbove i))
      (Fin.insertNth (α := fun j => MixedInput ℂ (P j) (Q j)) v 0 (leftExternal P Q v k p q U) (v.succAbove i)) = _
    rw [Fin.insertNth_apply_succAbove, insert_joint_other]
    exact leftExternal_joint P Q v k p q U i

theorem right_replace_insert {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k : ℕ) (p q : Fin b → ℕ) (U : Inputs P (Function.update Q v k) v p q)
    (W : MixedInput ℂ (P v) k) :
    replaceInputFamilyRight P Q (baseFamily P Q v (rightExternal P Q v k p q U)) v k W =
      insertFamily P (Function.update Q v k) v (P v) k rfl (Function.update_self v k Q) W
        (externalInputs _ _ p q U) := by
  funext j
  apply joint_diagonal_injective _ _
  rw [congrFun (joint_replaceInputFamilyRight P Q
    (baseFamily P Q v (rightExternal P Q v k p q U)) v k W) j]
  rcases Fin.eq_self_or_eq_succAbove v j with rfl | ⟨i, rfl⟩
  · rw [Function.update_self, insert_joint_same]
  · rw [Function.update_of_ne (Fin.succAbove_ne v i)]
    change jointDiagonal (P (v.succAbove i)) (Q (v.succAbove i))
      (Fin.insertNth (α := fun j => MixedInput ℂ (P j) (Q j)) v 0 (rightExternal P Q v k p q U) (v.succAbove i)) = _
    rw [Fin.insertNth_apply_succAbove, insert_joint_other]
    exact rightExternal_joint P Q v k p q U i

theorem lower_left_insert {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k : ℕ) (hp : P v = k + 1)
    (V : ∀ i : Fin a, MixedInput ℂ (P (v.succAbove i)) (Q (v.succAbove i)))
    (W : MixedInput ℂ k (Q v)) (c : SpinIndex) :
    lowerReplacement P Q (baseFamily P Q v V) v k hp W c =
      insertFamily P Q v (k + 1) (Q v) hp rfl (TensorLowerNorm.lower k (Q v) W c) V := by
  exact Fin.update_insertNth (α := fun j => MixedInput ℂ (P j) (Q j)) v _ _ V

theorem lower_right_insert {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (k : ℕ) (hq : Q v = k + 1)
    (V : ∀ i : Fin a, MixedInput ℂ (P (v.succAbove i)) (Q (v.succAbove i)))
    (W : MixedInput ℂ (P v) k) (c : SpinIndex) :
    lowerReplacementRight P Q (baseFamily P Q v V) v k hq W c =
      insertFamily P Q v (P v) (k + 1) rfl hq
        (TensorRightLowerNorm.rightLower (P v) k W c) V := by
  exact Fin.update_insertNth (α := fun j => MixedInput ℂ (P j) (Q j)) v _ _ V

end ProjectiveTwistorEinsteinGerms.SpecifiedRawLowerInputs
end
