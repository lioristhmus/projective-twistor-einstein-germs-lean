module

public import ProjectiveTwistorEinsteinGerms.Spinor.MixedSpinSlotOperations

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.MixedLowerReplacement

open FixedTangent Spinor BiTensorDiagonal ActualContractionTensor
open ActualFirstOpening ActualPrimedReplacement

/-- The designated input is overwritten later; all other original inputs remain. -/
def baseRight {a : ℕ} (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (v : Fin a) (M : ℕ) : ∀ i, MixedInput ℂ (p i) (Function.update q v M i) :=
  replaceInputFamilyRight p q U v M 0

def baseLeft {a : ℕ} (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (v : Fin a) (L : ℕ) : ∀ i, MixedInput ℂ (Function.update p v L i) (q i) :=
  replaceInputFamily p q U v L 0

def innerRight {a : ℕ} (q : Fin a → ℕ) (v : Fin a) (k M : ℕ)
    (W : MixedInput ℂ k M) : MixedInput ℂ k (Function.update q v M v) :=
  castTensor rfl (Function.update_self v M q).symm W

def innerLeft {a : ℕ} (p : Fin a → ℕ) (v : Fin a) (L k : ℕ)
    (W : MixedInput ℂ L k) : MixedInput ℂ (Function.update p v L v) k :=
  castTensor (Function.update_self v L p).symm rfl W

/-- Exact commutation of two rank changes at the original specified position.
No extra input, pure-tensor assumption or change to any spectator is used. -/
theorem lower_replace_right {a : ℕ} (p q : Fin a → ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a) (k M : ℕ)
    (hp : p v = k + 1) (W : MixedInput ℂ k M) (c : SpinIndex) :
    lowerReplacement p (Function.update q v M) (baseRight p q U v M) v k hp
        (innerRight q v k M W) c =
      replaceInputFamilyRight p q U v M
        (castTensor hp.symm rfl (TensorLowerNorm.lower k M W c)) := by
  funext i
  apply joint_diagonal_injective (p i) (Function.update q v M i)
  rw [congrFun (joint_lowerReplacement p (Function.update q v M)
    (baseRight p q U v M) v k hp (innerRight q v k M W) c) i,
    congrFun (joint_replaceInputFamilyRight p q U v M
      (castTensor hp.symm rfl (TensorLowerNorm.lower k M W c))) i]
  by_cases hi : i = v
  · subst i
    conv_lhs => rw [Function.update_self]
    conv_rhs => rw [Function.update_self]
    simp only [innerRight, joint_castTensor, TensorLowerNorm.joint_lower]
    rfl
  · conv_lhs => rw [Function.update_of_ne hi]
    conv_rhs => rw [Function.update_of_ne hi]
    exact (congrFun (joint_replaceInputFamilyRight p q U v M 0) i).trans
      (Function.update_of_ne hi _ _)

theorem lower_replace_left {a : ℕ} (p q : Fin a → ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a) (L k : ℕ)
    (hq : q v = k + 1) (W : MixedInput ℂ L k) (d : SpinIndex) :
    lowerReplacementRight (Function.update p v L) q (baseLeft p q U v L) v k hq
        (innerLeft p v L k W) d =
      replaceInputFamily p q U v L
        (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower L k W d)) := by
  funext i
  apply joint_diagonal_injective (Function.update p v L i) (q i)
  rw [congrFun (joint_lowerReplacementRight (Function.update p v L) q
    (baseLeft p q U v L) v k hq (innerLeft p v L k W) d) i,
    congrFun (joint_replaceInputFamily p q U v L
      (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower L k W d))) i]
  by_cases hi : i = v
  · subst i
    conv_lhs => rw [Function.update_self]
    conv_rhs => rw [Function.update_self]
    simp only [innerLeft, joint_castTensor, TensorRightLowerNorm.joint_rightLower]
    rfl
  · conv_lhs => rw [Function.update_of_ne hi]
    conv_rhs => rw [Function.update_of_ne hi]
    exact (congrFun (joint_replaceInputFamily p q U v L 0) i).trans
      (Function.update_of_ne hi _ _)

end ProjectiveTwistorEinsteinGerms.MixedLowerReplacement
end
