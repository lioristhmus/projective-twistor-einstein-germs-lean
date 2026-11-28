module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiSpinSwap

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualPrimedReplacement

open FixedTangent Spinor MvPolynomial
open BiTensorDiagonal FiniteTensorProduct NormalizedContractionDiagram ActualContractionTensor
open BiContractionSeparation BiSpinSwap BiTensorDifferentiation
open scoped BigOperators

/-- Change only the chosen ORIGINAL primed input rank, transporting its spectator factor. -/
def replaceInputFamilyRight {a : ℕ} (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (v : Fin a) (n : ℕ) (W : MixedInput ℂ (p v) n) :
    ∀ i, MixedInput ℂ (p i) (Function.update q v n i) := fun i =>
  if hi : i = v then castTensor (by simp [hi]) (by simp [hi]) W
  else castTensor rfl (by simp [Function.update, hi]) (U i)

theorem joint_replaceInputFamilyRight {a : ℕ} (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (v : Fin a) (n : ℕ) (W : MixedInput ℂ (p v) n) :
    (fun i => jointDiagonal (p i) (Function.update q v n i) (replaceInputFamilyRight p q U v n W i)) =
      Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v (jointDiagonal (p v) n W) := by
  funext i
  by_cases hi : i = v
  · subst i
    have hn : n = Function.update q v n v := (Function.update_self v n q).symm
    calc
      _ = jointDiagonal (p v) (Function.update q v n v) (castTensor rfl hn W) := by
        apply congrArg (jointDiagonal (p v) (Function.update q v n v))
        simp [replaceInputFamilyRight]
      _ = jointDiagonal (p v) n W := joint_castTensor rfl hn W
      _ = _ := (Function.update_self v (jointDiagonal (p v) n W)
        (fun i => jointDiagonal (p i) (q i) (U i))).symm
  · have hn : q i = Function.update q v n i := (Function.update_of_ne hi n q).symm
    calc
      _ = jointDiagonal (p i) (Function.update q v n i) (castTensor rfl hn (U i)) := by
        apply congrArg (jointDiagonal (p i) (Function.update q v n i))
        simp only [replaceInputFamilyRight, dite_eq_right hi]
      _ = jointDiagonal (p i) (q i) (U i) := joint_castTensor rfl hn (U i)
      _ = _ := (Function.update_of_ne hi (jointDiagonal (p v) n W)
        (fun i => jointDiagonal (p i) (q i) (U i))).symm

def lowerReplacementRight {a : ℕ} (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (v : Fin a) (n : ℕ) (hq : q v = n + 1) (W : MixedInput ℂ (p v) n) (c : SpinIndex) :
    ∀ i, MixedInput ℂ (p i) (q i) :=
  Function.update U v (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower (p v) n W c))

theorem joint_lowerReplacementRight {a : ℕ} (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (v : Fin a) (n : ℕ) (hq : q v = n + 1) (W : MixedInput ℂ (p v) n) (c : SpinIndex) :
    (fun i => jointDiagonal (p i) (q i) (lowerReplacementRight p q U v n hq W c i)) =
      Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v (lowerRight (jointDiagonal (p v) n W) c) := by
  funext i
  by_cases hi : i = v
  · subst i
    calc
      _ = jointDiagonal (p v) (q v) (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower (p v) n W c)) :=
        congrArg (jointDiagonal (p v) (q v)) (Function.update_self v _ U)
      _ = jointDiagonal (p v) (n + 1) (TensorRightLowerNorm.rightLower (p v) n W c) :=
        joint_castTensor rfl hq.symm _
      _ = lowerRight (jointDiagonal (p v) n W) c := TensorRightLowerNorm.joint_rightLower (p v) n W c
      _ = _ := (Function.update_self v (lowerRight (jointDiagonal (p v) n W) c)
        (fun i => jointDiagonal (p i) (q i) (U i))).symm
  · calc
      _ = jointDiagonal (p i) (q i) (U i) := congrArg (jointDiagonal (p i) (q i))
        (Function.update_of_ne hi (castTensor rfl hq.symm (TensorRightLowerNorm.rightLower (p v) n W c)) U)
      _ = _ := (Function.update_of_ne hi (lowerRight (jointDiagonal (p v) n W) c)
        (fun i => jointDiagonal (p i) (q i) (U i))).symm

theorem lower_right_jointValue_actual {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (v : Fin a) (n : ℕ) (hq : q v = n + 1) (W : MixedInput ℂ (p v) n) (c : SpinIndex)
    (hD : Admissible D p) (hE : Admissible E q) :
    jointValue D E p q (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
      (lowerRight (jointDiagonal (p v) n W) c)) =
      jointDiagonal (rankSum (residual D p) (List.finRange a))
        (rankSum (residual E q) (List.finRange a)) (diagram D E p q (lowerReplacementRight p q U v n hq W c)) := by
  rw [joint_diagram D E p q (lowerReplacementRight p q U v n hq W c) hD hE,
    ← jointValue_actual, joint_lowerReplacementRight]

end ProjectiveTwistorEinsteinGerms.ActualPrimedReplacement
end

