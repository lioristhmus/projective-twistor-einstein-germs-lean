module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiSpinSwap
public import ProjectiveTwistorEinsteinGerms.Spinor.BiFirstOpening
public import ProjectiveTwistorEinsteinGerms.Spinor.ActualSecondOpening

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BiPrimedOpening

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open BiTensorDiagonal BiTensorDifferentiation BiContractionSeparation
open NormalizedContractionDiagram ContractionEdgeDeletion ContractionOpeningFormula
open BiOpeningAlgebra BiOpenedDiagram BiFirstOpening BiSpinSwap ActualSecondOpening
open scoped BigOperators

/-- Delete the SAME primed edge and update only its marked input rank. -/
def openedRightJointValue {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (F : Fin a → BiPoly) (n : ℕ) (G : BiPoly) (t : Port f) : BiPoly := by
  cases f with
  | zero => exact Fin.elim0 t.1
  | succ k =>
    exact jointValue D (deleteDiagram E t.1) p (Function.update q (E.owner t) n)
      (Function.update F (E.owner t) G)

theorem flip_openedJoint {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (F : Fin a → BiPoly) (n : ℕ) (G : BiPoly) (t : Port e) :
    flip (openedJointValue D E p q F n G t) =
      openedRightJointValue E D q p (fun i => flip (F i)) n (flip G) t := by
  cases e with
  | zero => exact Fin.elim0 t.1
  | succ k =>
    rcases t with ⟨edge, side⟩
    change flip (jointValue (deleteDiagram D edge) E (Function.update p (D.owner (edge, side)) n) q
      (Function.update F (D.owner (edge, side)) G)) =
      jointValue E (deleteDiagram D edge) q (Function.update p (D.owner (edge, side)) n)
        (Function.update (fun i => flip (F i)) (D.owner (edge, side)) (flip G))
    rw [flip_jointValue, flip_update]

theorem flip_list_sum {α : Type*} (L : List α) (F : α → BiPoly) :
    flip (L.map F).sum = (L.map (fun t => flip (F t))).sum := by
  induction L with
  | nil => simp
  | cons t L ih => simp only [List.map_cons, List.sum_cons, map_add, ih]

theorem first_opening_primed_joint_inputs {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (v : Fin a) (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (n : ℕ) (hq : q v = n + 1) (W : MixedInput ℂ (p v) n) (hE : Admissible E q) :
    contractRight (fun c => jointValue D E p q
      (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
        (lowerRight (jointDiagonal (p v) n W) c))) =
      (((n + 1 : ℕ) : ℂ))⁻¹ • ((incidentPorts E v).map
        (fun t => portSign t • openedRightJointValue D E p q
          (fun i => jointDiagonal (p i) (q i) (U i)) n (jointDiagonal (p v) n W) t)).sum := by
  have h := first_opening_joint_inputs E D v q p
    (fun i => TensorRightLowerNorm.swap (p i) (q i) (U i)) n hq
    (TensorRightLowerNorm.swap (p v) n W) hE
  simp only [← flip_joint] at h
  have hf := congrArg BiSpinSwap.flip h
  simpa only [flip_contractLeft, flip_jointValue, flip_update, flip_lowerLeft,
    flip_involutive, map_smul, flip_list_sum, flip_openedJoint] using hf

theorem leftNormalized_one (a : SpinIndex) (P : BiPoly) :
    leftNormalized 1 [a] P = derivativeLeft a P := by
  apply MvPolynomial.ext
  intro d
  simp [leftNormalized_coeff, derivativeLeft_coeff, normalized, wordDerivative]

theorem flip_derivativeLeft (a : SpinIndex) (P : BiPoly) :
    flip (derivativeLeft a P) = pderiv a (flip P) := by
  rw [← leftNormalized_one, flip_leftNormalized]
  simp [rightNormalized, rightWordDerivative]

/-- The second source identity in the independent PRIMED variables. -/
theorem normalized_opened_derivative_primed (N : ℕ) (T : SpinIndex → BiPoly)
    (hN : 0 < N) (a : SpinIndex) :
    ((N : ℂ))⁻¹ • contractRight (fun c => pderiv a (T c)) =
      ((((N + 1 : ℕ) : ℂ)) / (N : ℂ)) • rightNormalized (N + 1) [a] (contractRight T) -
        ((N : ℂ))⁻¹ • T a := by
  have h := normalized_opened_derivative_pos N (fun c => flip (T c)) hN a
  have hf := congrArg BiSpinSwap.flip h
  simpa only [flip_contractLeft, map_smul, map_sub, flip_derivativeLeft,
    flip_involutive, flip_leftNormalized] using hf

end ProjectiveTwistorEinsteinGerms.BiPrimedOpening
end
