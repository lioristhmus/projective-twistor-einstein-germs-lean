module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiUpperShift
public import ProjectiveTwistorEinsteinGerms.Spinor.ActualFirstOpening
public import ProjectiveTwistorEinsteinGerms.Spinor.ActualPrimedReplacement

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualUpperShift

open FixedTangent Spinor MvPolynomial
open BiTensorDiagonal BiTensorDifferentiation FiniteTensorProduct
open NormalizedContractionDiagram ActualContractionTensor BiContractionSeparation
open BiOpeningAlgebra BiSpinSwap BiUpperShift TensorUpperIsometry
open ActualFirstOpening ActualPrimedReplacement
open scoped BigOperators

def upperReplacementLeft {a : ℕ} (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (v : Fin a) (W : MixedInput ℂ (p v + 1) (q v)) (c : SpinIndex) :
    ∀ i, MixedInput ℂ (p i) (q i) := Function.update U v (leftUpper (p v) (q v) W c)

def upperReplacementRight {a : ℕ} (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (v : Fin a) (W : MixedInput ℂ (p v) (q v + 1)) (c : SpinIndex) :
    ∀ i, MixedInput ℂ (p i) (q i) := Function.update U v (rightUpper (p v) (q v) W c)

theorem joint_upperReplacementLeft {a : ℕ} (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (v : Fin a) (W : MixedInput ℂ (p v + 1) (q v)) (c : SpinIndex) :
    (fun i => jointDiagonal (p i) (q i) (upperReplacementLeft p q U v W c i)) =
      Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
        (leftNormalized (p v + 1) [c] (jointDiagonal (p v + 1) (q v) W)) := by
  funext i
  by_cases hi : i = v
  · subst i
    simpa only [upperReplacementLeft, Function.update_self] using joint_leftUpper (p v) (q v) W c
  · simp only [upperReplacementLeft, Function.update_of_ne hi]

theorem joint_upperReplacementRight {a : ℕ} (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (v : Fin a) (W : MixedInput ℂ (p v) (q v + 1)) (c : SpinIndex) :
    (fun i => jointDiagonal (p i) (q i) (upperReplacementRight p q U v W c i)) =
      Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
        (rightNormalized (q v + 1) [c] (jointDiagonal (p v) (q v + 1) W)) := by
  funext i
  by_cases hi : i = v
  · subst i
    simpa only [upperReplacementRight, Function.update_self] using joint_rightUpper (p v) (q v) W c
  · simp only [upperReplacementRight, Function.update_of_ne hi]

/-- Exactly the original actual diagram with the one unprimed input degree raised. -/
theorem actual_linear_shift_left {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a)
    (W : MixedInput ℂ (p v + 1) (q v)) (hD : Admissible D p) (hE : Admissible E q) :
    contractLeft (fun c => jointDiagonal (rankSum (residual D p) (List.finRange a))
      (rankSum (residual E q) (List.finRange a)) (diagram D E p q (upperReplacementLeft p q U v W c))) =
      jointDiagonal (rankSum (residual D (Function.update p v (p v + 1))) (List.finRange a))
        (rankSum (residual E q) (List.finRange a))
        (diagram D E (Function.update p v (p v + 1)) q (replaceInputFamily p q U v (p v + 1) W)) := by
  have h := linear_shift_joint_inputs D E v p q U W hD
  have hx : (fun c => jointValue D E p q
      (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
        (leftNormalized (p v + 1) [c] (jointDiagonal (p v + 1) (q v) W)))) =
      (fun c => jointDiagonal (rankSum (residual D p) (List.finRange a))
        (rankSum (residual E q) (List.finRange a)) (diagram D E p q (upperReplacementLeft p q U v W c))) := by
    funext c
    rw [joint_diagram D E p q (upperReplacementLeft p q U v W c) hD hE,
      ← jointValue_actual, joint_upperReplacementLeft]
  rw [hx] at h
  rw [joint_diagram D E (Function.update p v (p v + 1)) q (replaceInputFamily p q U v (p v + 1) W)
    (NormalizedUpperShift.admissible_raise D p v hD) hE, ← jointValue_actual, joint_replaceInputFamily]
  exact h

/-- Exactly the original actual diagram with the one primed input degree raised. -/
theorem actual_linear_shift_right {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a)
    (W : MixedInput ℂ (p v) (q v + 1)) (hD : Admissible D p) (hE : Admissible E q) :
    contractRight (fun c => jointDiagonal (rankSum (residual D p) (List.finRange a))
      (rankSum (residual E q) (List.finRange a)) (diagram D E p q (upperReplacementRight p q U v W c))) =
      jointDiagonal (rankSum (residual D p) (List.finRange a))
        (rankSum (residual E (Function.update q v (q v + 1))) (List.finRange a))
        (diagram D E p (Function.update q v (q v + 1)) (replaceInputFamilyRight p q U v (q v + 1) W)) := by
  have h := linear_shift_primed_joint_inputs D E v p q U W hE
  have hx : (fun c => jointValue D E p q
      (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
        (rightNormalized (q v + 1) [c] (jointDiagonal (p v) (q v + 1) W)))) =
      (fun c => jointDiagonal (rankSum (residual D p) (List.finRange a))
        (rankSum (residual E q) (List.finRange a)) (diagram D E p q (upperReplacementRight p q U v W c))) := by
    funext c
    rw [joint_diagram D E p q (upperReplacementRight p q U v W c) hD hE,
      ← jointValue_actual, joint_upperReplacementRight]
  rw [hx] at h
  rw [joint_diagram D E p (Function.update q v (q v + 1)) (replaceInputFamilyRight p q U v (q v + 1) W)
    hD (NormalizedUpperShift.admissible_raise E q v hE), ← jointValue_actual, joint_replaceInputFamilyRight]
  exact h

theorem raised_actual_output_rank {a e : ℕ} (D : Diagram a e) (p : Fin a → ℕ)
    (v : Fin a) (hD : Admissible D p) :
    rankSum (residual D (Function.update p v (p v + 1))) (List.finRange a) =
      rankSum (residual D p) (List.finRange a) + 1 := by
  rw [actual_output_rank, actual_output_rank]
  exact NormalizedUpperShift.outputDegree_raise D p v hD

end ProjectiveTwistorEinsteinGerms.ActualUpperShift
end
