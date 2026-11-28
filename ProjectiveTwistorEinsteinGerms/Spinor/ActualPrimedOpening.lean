module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiPrimedOpening
public import ProjectiveTwistorEinsteinGerms.Spinor.ActualPrimedReplacement

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualPrimedOpening

open FixedTangent Spinor MvPolynomial
open BiTensorDiagonal FiniteTensorProduct NormalizedContractionDiagram ActualContractionTensor
open BiContractionSeparation BiSpinSwap BiPrimedOpening BiTensorDifferentiation
open ContractionEdgeDeletion ContractionOpeningFormula
open ActualPrimedReplacement
open scoped BigOperators

def openedActualRightJoint {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) (n : ℕ) (t : Port f)
    (W : MixedInput ℂ (p (E.owner t)) n) : BiPoly := by
  cases f with
  | zero => exact Fin.elim0 t.1
  | succ k =>
    exact jointDiagonal (rankSum (residual D p) (List.finRange a))
      (rankSum (residual (deleteDiagram E t.1) (Function.update q (E.owner t) n)) (List.finRange a))
      (diagram D (deleteDiagram E t.1) p (Function.update q (E.owner t) n)
        (replaceInputFamilyRight p q U (E.owner t) n W))

theorem openedRightJoint_actual {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) (n : ℕ) (t : Port f)
    (W : MixedInput ℂ (p (E.owner t)) n) (hq : q (E.owner t) = n + 1)
    (hD : Admissible D p) (hE : Admissible E q) :
    openedRightJointValue D E p q (fun i => jointDiagonal (p i) (q i) (U i)) n
      (jointDiagonal (p (E.owner t)) n W) t = openedActualRightJoint D E p q U n t W := by
  cases f with
  | zero => exact Fin.elim0 t.1
  | succ k =>
    rcases t with ⟨edge, side⟩
    change jointValue D (deleteDiagram E edge) p (Function.update q (E.owner (edge, side)) n)
      (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) (E.owner (edge, side))
        (jointDiagonal (p (E.owner (edge, side))) n W)) =
      jointDiagonal (rankSum (residual D p) (List.finRange a))
        (rankSum (residual (deleteDiagram E edge) (Function.update q (E.owner (edge, side)) n)) (List.finRange a))
        (diagram D (deleteDiagram E edge) p (Function.update q (E.owner (edge, side)) n)
          (replaceInputFamilyRight p q U (E.owner (edge, side)) n W))
    rw [joint_diagram D (deleteDiagram E edge) p _ _ hD
      (ContractionGeneralValidity.deleted_admissible E edge side q n hq hE),
      ← jointValue_actual, joint_replaceInputFamilyRight]

def openedAtVertexRight {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a) (n : ℕ)
    (W : MixedInput ℂ (p v) n) (t : Port f) : BiPoly :=
  if ht : E.owner t = v then openedActualRightJoint D E p q U n t (castTensor (congrArg p ht.symm) rfl W) else 0

theorem opened_at_vertex_right_actual {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a) (n : ℕ)
    (W : MixedInput ℂ (p v) n) (hq : q v = n + 1) (hD : Admissible D p) (hE : Admissible E q)
    (t : Port f) (ht : E.owner t = v) :
    openedRightJointValue D E p q (fun i => jointDiagonal (p i) (q i) (U i)) n
      (jointDiagonal (p v) n W) t = openedAtVertexRight D E p q U v n W t := by
  have hq' : q (E.owner t) = n + 1 := by rw [ht]; exact hq
  have h := openedRightJoint_actual D E p q U n t (castTensor (congrArg p ht.symm) rfl W) hq' hD hE
  rw [joint_castTensor] at h
  simpa [openedAtVertexRight, ht] using h

theorem deleted_actual_right_output_rank {a k : ℕ} (E : Diagram a (k + 1)) (t : Port (k + 1))
    (q : Fin a → ℕ) (n : ℕ) (hq : q (E.owner t) = n + 1) (hE : Admissible E q) :
    rankSum (residual (deleteDiagram E t.1) (Function.update q (E.owner t) n)) (List.finRange a) =
      rankSum (residual E q) (List.finRange a) + 1 :=
  ActualFirstOpening.deleted_actual_output_rank E t q n hq hE

/-- FIRST opening in the PRIMED factor of the ORIGINAL actual joint outputs. -/
theorem actual_first_opening_primed {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a) (n : ℕ)
    (W : MixedInput ℂ (p v) n) (hq : q v = n + 1) (hD : Admissible D p) (hE : Admissible E q) :
    contractRight (fun c => jointDiagonal (rankSum (residual D p) (List.finRange a))
      (rankSum (residual E q) (List.finRange a)) (diagram D E p q (lowerReplacementRight p q U v n hq W c))) =
      (((n + 1 : ℕ) : ℂ))⁻¹ • ((incidentPorts E v).map
        (fun t => portSign t • openedAtVertexRight D E p q U v n W t)).sum := by
  have h := first_opening_primed_joint_inputs D E v p q U n hq W hE
  have hx : (fun c => jointValue D E p q
      (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
        (lowerRight (jointDiagonal (p v) n W) c))) =
      (fun c => jointDiagonal (rankSum (residual D p) (List.finRange a))
        (rankSum (residual E q) (List.finRange a)) (diagram D E p q (lowerReplacementRight p q U v n hq W c))) := by
    funext c
    exact lower_right_jointValue_actual D E p q U v n hq W c hD hE
  rw [hx] at h
  refine h.trans ?_
  apply congrArg (fun P : BiPoly => (((n + 1 : ℕ) : ℂ))⁻¹ • P)
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  exact congrArg (fun P : BiPoly => portSign t • P)
    (opened_at_vertex_right_actual D E p q U v n W hq hD hE t ((incidentPorts_mem E v t).mp ht))

/-- SECOND opening with the original actual PRIMED free-output degree M. -/
theorem actual_second_opening_primed {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a) (n : ℕ)
    (W : MixedInput ℂ (p v) n) (hq : q v = n + 1) (hD : Admissible D p) (hE : Admissible E q)
    (hM : 0 < rankSum (residual E q) (List.finRange a)) (a0 : SpinIndex) :
    let N := rankSum (residual D p) (List.finRange a)
    let M := rankSum (residual E q) (List.finRange a)
    ((M : ℂ))⁻¹ • contractRight (fun c => pderiv a0
      (jointDiagonal N M (diagram D E p q (lowerReplacementRight p q U v n hq W c)))) =
      ((((M + 1 : ℕ) : ℂ)) / (M : ℂ)) • rightNormalized (M + 1) [a0]
        ((((n + 1 : ℕ) : ℂ))⁻¹ • ((incidentPorts E v).map
          (fun t => portSign t • openedAtVertexRight D E p q U v n W t)).sum) -
        ((M : ℂ))⁻¹ • jointDiagonal N M (diagram D E p q (lowerReplacementRight p q U v n hq W a0)) := by
  dsimp only
  have h := normalized_opened_derivative_primed
    (rankSum (residual E q) (List.finRange a))
    (fun c => jointDiagonal (rankSum (residual D p) (List.finRange a))
      (rankSum (residual E q) (List.finRange a)) (diagram D E p q (lowerReplacementRight p q U v n hq W c))) hM a0
  rw [actual_first_opening_primed D E p q U v n W hq hD hE] at h
  exact h

end ProjectiveTwistorEinsteinGerms.ActualPrimedOpening
end

