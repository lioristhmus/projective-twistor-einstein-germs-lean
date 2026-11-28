module

public import ProjectiveTwistorEinsteinGerms.Spinor.SpecifiedRawLowerInputs
public import ProjectiveTwistorEinsteinGerms.Spinor.MixedLowerReplacement

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.SpecifiedComposedInputs

open FixedTangent Spinor BiTensorDiagonal ActualContractionTensor
open ActualFirstOpening ActualPrimedReplacement MixedLowerReplacement
open DiagramBlockEmbedding AtomicFreeFactorExtension OuterPairRepresentationCore
open SpecifiedRawLowerInputs

/-- Spectators of the ORIGINAL specified occurrence, for arbitrary
changes of its two ranks. Only proved equalities transport the ranks. -/
def oldExternal {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (K L : ℕ) (p q : Fin b → ℕ)
    (U : Inputs (Function.update P v K) (Function.update Q v L) v p q) :
    ∀ i : Fin a, MixedInput ℂ (P (v.succAbove i)) (Q (v.succAbove i)) := fun i =>
  castTensor (Function.update_of_ne (Fin.succAbove_ne v i) K P)
    (Function.update_of_ne (Fin.succAbove_ne v i) L Q)
    (externalInputs _ _ p q U i)

def oldBase {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (K L : ℕ) (p q : Fin b → ℕ)
    (U : Inputs (Function.update P v K) (Function.update Q v L) v p q) :
    ∀ i, MixedInput ℂ (P i) (Q i) :=
  baseFamily P Q v (oldExternal P Q v K L p q U)

def valueAt {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1)) (K L : ℕ)
    (W : MixedInput ℂ (Function.update P v K v) (Function.update Q v L v)) : MixedInput ℂ K L :=
  castTensor (Function.update_self v K P) (Function.update_self v L Q) W

theorem leftBase {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (K L : ℕ) (p q : Fin b → ℕ)
    (U : Inputs (Function.update P v K) (Function.update Q v L) v p q) :
    baseLeft P Q (oldBase P Q v K L p q U) v K =
      baseFamily (Function.update P v K) Q v
        (rightExternal (Function.update P v K) Q v L p q U) := by
  unfold oldBase
  funext j
  apply joint_diagonal_injective _ _
  unfold baseLeft
  rw [congrFun (joint_replaceInputFamily P Q
    (baseFamily P Q v (oldExternal P Q v K L p q U)) v K 0) j]
  rcases Fin.eq_self_or_eq_succAbove v j with rfl | ⟨i, rfl⟩
  · simp only [baseFamily, Fin.insertNth_apply_same, Function.update_self,
      ← TensorAverageAdjoint.jointLinear_apply, map_zero]
  · rw [Function.update_of_ne (Fin.succAbove_ne v i)]
    simp only [baseFamily, Fin.insertNth_apply_succAbove, oldExternal, rightExternal, joint_castTensor]

theorem rightBase {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (K L : ℕ) (p q : Fin b → ℕ)
    (U : Inputs (Function.update P v K) (Function.update Q v L) v p q) :
    baseRight P Q (oldBase P Q v K L p q U) v L =
      baseFamily P (Function.update Q v L) v
        (leftExternal P (Function.update Q v L) v K p q U) := by
  unfold oldBase
  funext j
  apply joint_diagonal_injective _ _
  unfold baseRight
  rw [congrFun (joint_replaceInputFamilyRight P Q
    (baseFamily P Q v (oldExternal P Q v K L p q U)) v L 0) j]
  rcases Fin.eq_self_or_eq_succAbove v j with rfl | ⟨i, rfl⟩
  · simp only [baseFamily, Fin.insertNth_apply_same, Function.update_self,
      ← TensorAverageAdjoint.jointLinear_apply, map_zero]
  · rw [Function.update_of_ne (Fin.succAbove_ne v i)]
    simp only [baseFamily, Fin.insertNth_apply_succAbove, oldExternal, leftExternal, joint_castTensor]

theorem valueAt_left {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1)) (K L : ℕ)
    (W : MixedInput ℂ (Function.update P v K v) (Function.update Q v L v)) :
    innerLeft P v K L (valueAt P Q v K L W) =
      castTensor rfl (Function.update_self v L Q) W := by
  apply joint_diagonal_injective _ _
  simp only [innerLeft, valueAt, joint_castTensor]

theorem valueAt_right {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1)) (K L : ℕ)
    (W : MixedInput ℂ (Function.update P v K v) (Function.update Q v L v)) :
    innerRight Q v K L (valueAt P Q v K L W) =
      castTensor (Function.update_self v K P) rfl W := by
  apply joint_diagonal_injective _ _
  simp only [innerRight, valueAt, joint_castTensor]

private theorem insert_cast {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (K L : ℕ) (hp : P v = K) (hq : Q v = L) (W : MixedInput ℂ (P v) (Q v))
    (V : ∀ i : Fin a, MixedInput ℂ (P (v.succAbove i)) (Q (v.succAbove i))) :
    insertFamily P Q v K L hp hq (castTensor hp hq W) V =
      insertFamily P Q v (P v) (Q v) rfl rfl W V := by
  funext j
  apply joint_diagonal_injective _ _
  rcases Fin.eq_self_or_eq_succAbove v j with rfl | ⟨i, rfl⟩
  · rw [insert_joint_same, insert_joint_same, joint_castTensor]
  · rw [insert_joint_other, insert_joint_other]

/-- Both successive rank changes give exactly the original insertion
at the SAME specified position, for every composed input and full W. -/
theorem replace_left_right {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (K L : ℕ) (p q : Fin b → ℕ)
    (U : Inputs (Function.update P v K) (Function.update Q v L) v p q)
    (W : MixedInput ℂ (Function.update P v K v) (Function.update Q v L v)) :
    replaceInputFamilyRight (Function.update P v K) Q
      (baseLeft P Q (oldBase P Q v K L p q U) v K) v L
      (innerLeft P v K L (valueAt P Q v K L W)) =
      insertFamily (Function.update P v K) (Function.update Q v L) v
        (Function.update P v K v) (Function.update Q v L v) rfl rfl W
        (externalInputs _ _ p q U) := by
  rw [leftBase, valueAt_left, right_replace_insert]
  exact insert_cast _ _ v _ L rfl (Function.update_self v L Q) W _

theorem replace_right_left {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (K L : ℕ) (p q : Fin b → ℕ)
    (U : Inputs (Function.update P v K) (Function.update Q v L) v p q)
    (W : MixedInput ℂ (Function.update P v K v) (Function.update Q v L v)) :
    replaceInputFamily P (Function.update Q v L)
      (baseRight P Q (oldBase P Q v K L p q U) v L) v K
      (innerRight Q v K L (valueAt P Q v K L W)) =
      insertFamily (Function.update P v K) (Function.update Q v L) v
        (Function.update P v K v) (Function.update Q v L v) rfl rfl W
        (externalInputs _ _ p q U) := by
  rw [rightBase, valueAt_right, left_replace_insert]
  exact insert_cast _ _ v K _ (Function.update_self v K P) rfl W _

end ProjectiveTwistorEinsteinGerms.SpecifiedComposedInputs
end
