module

public import ProjectiveTwistorEinsteinGerms.Spinor.NormalizedUpperShift
public import ProjectiveTwistorEinsteinGerms.Spinor.BiSpinSwap

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BiUpperShift

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open TensorSlotDiagonal ActualTensorSlotDiagonal BiTensorDiagonal BiTensorDifferentiation
open BiTensorSeparation BiContractionSeparation BiOpeningAlgebra BiSpinSwap
open NormalizedContractionDiagram
open scoped BigOperators

theorem linear_shift_expanded {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (v : Fin a) (p q : Fin a → ℕ) {κ : Fin a → Type*} [∀ i, Fintype (κ i)]
    (A B : ∀ i, κ i → Poly) (G : κ v → Poly) (hD : Admissible D p)
    (hG : ∀ k, (G k).IsHomogeneous (p v + 1)) :
    contractLeft (fun c => jointValue D E p q
      (Function.update (fun i => ∑ k, separate (A i k) (B i k)) v
        (leftNormalized (p v + 1) [c] (∑ k, separate (G k) (B v k))))) =
      jointValue D E (Function.update p v (p v + 1)) q
        (Function.update (fun i => ∑ k, separate (A i k) (B i k)) v
          (∑ k, separate (G k) (B v k))) := by
  have hx : (fun c => jointValue D E p q
      (Function.update (fun i => ∑ k, separate (A i k) (B i k)) v
        (leftNormalized (p v + 1) [c] (∑ k, separate (G k) (B v k))))) =
      (fun c => ∑ r : ∀ i, κ i, separate
        (value D p (Function.update (fun i => A i (r i)) v (upper (p v) (G (r v)) c)))
        (value E q (fun i => B i (r i)))) := by
    funext c
    simp_rw [map_sum, leftNormalized_separate, TensorLowerNorm.normalized_single]
    rw [jointValue_update_sum]
    apply Finset.sum_congr rfl
    intro r _
    exact jointValue_update_separate D E p q _ _ v _
  rw [hx, contractLeft_sum, jointValue_update_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [contractLeft_separate,
    NormalizedUpperShift.linear_shift_unit D p (fun i => A i (r i)) v (G (r v)) (hG (r v)) hD,
    jointValue_update_separate]

/-- The exact unit coefficient on arbitrary ORIGINAL mixed inputs, not only pure tensors. -/
theorem linear_shift_joint_inputs {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (v : Fin a) (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (W : MixedInput ℂ (p v + 1) (q v)) (hD : Admissible D p) :
    contractLeft (fun c => jointValue D E p q
      (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
        (leftNormalized (p v + 1) [c] (jointDiagonal (p v + 1) (q v) W)))) =
      jointValue D E (Function.update p v (p v + 1)) q
        (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
          (jointDiagonal (p v + 1) (q v) W)) := by
  let A := fun (i : Fin a) (t : Fin (q i) → SpinIndex) =>
    diagonal (p i) (leftComponents (p i) (q i) (U i) t)
  let B := fun (i : Fin a) (t : Fin (q i) → SpinIndex) => (monomial (slotExponent (q i) t) 1 : Poly)
  let G := fun t : Fin (q v) → SpinIndex => diagonal (p v + 1) (leftComponents (p v + 1) (q v) W t)
  have hF : (fun i => jointDiagonal (p i) (q i) (U i)) =
      (fun i => ∑ t : Fin (q i) → SpinIndex, separate (A i t) (B i t)) := by
    funext i
    exact joint_separate_expansion (p i) (q i) (U i)
  have hG : jointDiagonal (p v + 1) (q v) W =
      ∑ t : Fin (q v) → SpinIndex, separate (G t) (B v t) := joint_separate_expansion (p v + 1) (q v) W
  rw [hF, hG]
  exact linear_shift_expanded D E v p q A B G hD
    (fun t => diagonal_homogeneous (p v + 1) (leftComponents (p v + 1) (q v) W t))

theorem linear_shift_primed_joint_inputs {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (v : Fin a) (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (W : MixedInput ℂ (p v) (q v + 1)) (hE : Admissible E q) :
    contractRight (fun c => jointValue D E p q
      (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
        (rightNormalized (q v + 1) [c] (jointDiagonal (p v) (q v + 1) W)))) =
      jointValue D E p (Function.update q v (q v + 1))
        (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
          (jointDiagonal (p v) (q v + 1) W)) := by
  have h := linear_shift_joint_inputs E D v q p
    (fun i => TensorRightLowerNorm.swap (p i) (q i) (U i))
    (TensorRightLowerNorm.swap (p v) (q v + 1) W) hE
  simp only [← flip_joint] at h
  have hf := congrArg BiSpinSwap.flip h
  simpa only [flip_contractLeft, flip_jointValue, flip_update, flip_involutive,
    flip_leftNormalized] using hf

end ProjectiveTwistorEinsteinGerms.BiUpperShift
end
