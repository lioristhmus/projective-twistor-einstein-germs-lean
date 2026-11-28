module

public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionUpperLeakage
public import ProjectiveTwistorEinsteinGerms.Spinor.BiOutputTransfer

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BiUpperLeakage

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open TensorSlotDiagonal ActualTensorSlotDiagonal BiTensorDiagonal BiTensorDifferentiation
open BiTensorSeparation BiContractionSeparation BiOpeningAlgebra BiSpinSwap BiOutputTransfer
open ActualSecondOpening NormalizedContractionDiagram ContractionEdgeAddition ContractionUpperLeakage
open scoped BigOperators

theorem derivativeLeft_separate (a : SpinIndex) (f g : Poly) :
    derivativeLeft a (separate f g) = separate (pderiv a f) g := by
  rw [← BiPrimedOpening.leftNormalized_one, leftNormalized_separate]
  simp [normalized, wordDerivative]

theorem separate_sub_left (f h g : Poly) : separate (f - h) g = separate f g - separate h g := by
  simp only [separate, map_sub, sub_mul]

theorem separate_finset_sum {ι : Type*} (S : Finset ι) (F : ι → Poly) (g : Poly) :
    separate (∑ i ∈ S, F i) g = ∑ i ∈ S, separate (F i) g := by
  simp only [separate, map_sum, Finset.sum_mul]

theorem stripLeft_separate (N : ℕ) (T : SpinIndex → Poly) (g : Poly) :
    stripLeft N (fun c => separate (T c) g) = separate (strip N T) g := by
  rw [stripLeft_apply, derivativeLeft_separate, derivativeLeft_separate,
    ← separate_sub_left, ← separate_smul_left]
  rfl

theorem stripLeft_sum {ι : Type*} [Fintype ι] (N : ℕ) (T : ι → SpinIndex → BiPoly) :
    stripLeft N (fun c => ∑ i, T i c) = ∑ i, stripLeft N (T i) := by
  have hs : (fun c => ∑ i, T i c) = ∑ i, T i := by
    funext c
    simp only [Finset.sum_apply]
  rw [hs]
  exact map_sum (stripLeft N) T Finset.univ

theorem upper_replacement_expansion {n e f : ℕ} (D : Diagram n e) (E : Diagram n f)
    (v : Fin n) (p q : Fin n → ℕ) {κ : Fin n → Type*} [∀ i, Fintype (κ i)]
    (A B : ∀ i, κ i → Poly) (G : κ v → Poly) :
    (fun c => jointValue D E p q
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

theorem inverse_strip_expanded {n e f : ℕ} (N : ℕ) (D : Diagram n e) (E : Diagram n f)
    (v : Fin n) (p q : Fin n → ℕ) {κ : Fin n → Type*} [∀ i, Fintype (κ i)]
    (A B : ∀ i, κ i → Poly) (G : κ v → Poly) (hD : Admissible D p)
    (hA : ∀ i k, (A i k).IsHomogeneous (p i)) (hG : ∀ k, (G k).IsHomogeneous (p v + 1)) :
    -((N : ℂ))⁻¹ • stripLeft N (fun c => jointValue D E p q
      (Function.update (fun i => ∑ k, separate (A i k) (B i k)) v
        (leftNormalized (p v + 1) [c] (∑ k, separate (G k) (B v k))))) =
      ∑ j ∈ eligibleInputs D p v,
        (-(((p j - (incidentPorts D j).length : ℕ) : ℂ)) /
          ((N : ℂ) * (((N + 1 : ℕ) : ℂ)))) •
          jointValue (addDiagram D v j) E (Function.update p v (p v + 1)) q
            (Function.update (fun i => ∑ k, separate (A i k) (B i k)) v
              (∑ k, separate (G k) (B v k))) := by
  have hEach (r : ∀ i, κ i) :
      -((N : ℂ))⁻¹ • stripLeft N (fun c => separate
        (value D p (Function.update (fun i => A i (r i)) v (upper (p v) (G (r v)) c)))
        (value E q (fun i => B i (r i)))) =
      ∑ j ∈ eligibleInputs D p v,
        (-(((p j - (incidentPorts D j).length : ℕ) : ℂ)) /
          ((N : ℂ) * (((N + 1 : ℕ) : ℂ)))) • separate
          (value (addDiagram D v j) (Function.update p v (p v + 1))
            (Function.update (fun i => A i (r i)) v (G (r v))))
          (value E q (fun i => B i (r i))) := by
    rw [stripLeft_separate, ← separate_smul_left,
      inverse_strip_added_edges N D p (fun i => A i (r i)) v (G (r v)) (hG (r v)) hD
        (fun i => hA i (r i)), separate_finset_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact separate_smul_left _ _ _
  rw [upper_replacement_expansion D E v p q A B G, stripLeft_sum, Finset.smul_sum]
  simp_rw [hEach]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [jointValue_update_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [jointValue_update_separate]

/-- Exact leakage on arbitrary ORIGINAL mixed inputs and their faithful
joint polynomial; no pure-tensor restriction or component rescaling. -/
theorem inverse_strip_joint_inputs {n e f : ℕ} (N : ℕ) (D : Diagram n e) (E : Diagram n f)
    (v : Fin n) (p q : Fin n → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (W : MixedInput ℂ (p v + 1) (q v)) (hD : Admissible D p) :
    -((N : ℂ))⁻¹ • stripLeft N (fun c => jointValue D E p q
      (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
        (leftNormalized (p v + 1) [c] (jointDiagonal (p v + 1) (q v) W)))) =
      ∑ j ∈ eligibleInputs D p v,
        (-(((p j - (incidentPorts D j).length : ℕ) : ℂ)) /
          ((N : ℂ) * (((N + 1 : ℕ) : ℂ)))) •
          jointValue (addDiagram D v j) E (Function.update p v (p v + 1)) q
            (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
              (jointDiagonal (p v + 1) (q v) W)) := by
  let A := fun (i : Fin n) (t : Fin (q i) → SpinIndex) =>
    diagonal (p i) (leftComponents (p i) (q i) (U i) t)
  let B := fun (i : Fin n) (t : Fin (q i) → SpinIndex) => (monomial (slotExponent (q i) t) 1 : Poly)
  let G := fun t : Fin (q v) → SpinIndex => diagonal (p v + 1) (leftComponents (p v + 1) (q v) W t)
  have hF : (fun i => jointDiagonal (p i) (q i) (U i)) =
      (fun i => ∑ t : Fin (q i) → SpinIndex, separate (A i t) (B i t)) := by
    funext i
    exact joint_separate_expansion (p i) (q i) (U i)
  have hG : jointDiagonal (p v + 1) (q v) W =
      ∑ t : Fin (q v) → SpinIndex, separate (G t) (B v t) := joint_separate_expansion (p v + 1) (q v) W
  rw [hF, hG]
  exact inverse_strip_expanded N D E v p q A B G hD
    (fun i t => diagonal_homogeneous (p i) (leftComponents (p i) (q i) (U i) t))
    (fun t => diagonal_homogeneous (p v + 1) (leftComponents (p v + 1) (q v) W t))

theorem inverse_strip_primed_joint_inputs {n e f : ℕ} (N : ℕ) (D : Diagram n e) (E : Diagram n f)
    (v : Fin n) (p q : Fin n → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (W : MixedInput ℂ (p v) (q v + 1)) (hE : Admissible E q) :
    -((N : ℂ))⁻¹ • stripRight N (fun c => jointValue D E p q
      (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
        (rightNormalized (q v + 1) [c] (jointDiagonal (p v) (q v + 1) W)))) =
      ∑ j ∈ eligibleInputs E q v,
        (-(((q j - (incidentPorts E j).length : ℕ) : ℂ)) /
          ((N : ℂ) * (((N + 1 : ℕ) : ℂ)))) •
          jointValue D (addDiagram E v j) p (Function.update q v (q v + 1))
            (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
              (jointDiagonal (p v) (q v + 1) W)) := by
  have h := inverse_strip_joint_inputs N E D v q p
    (fun i => TensorRightLowerNorm.swap (p i) (q i) (U i))
    (TensorRightLowerNorm.swap (p v) (q v + 1) W) hE
  simp only [← flip_joint] at h
  have hf := congrArg BiSpinSwap.flip h
  simpa only [map_smul, flip_stripLeft, flip_jointValue, flip_update,
    flip_leftNormalized, flip_involutive, map_sum] using hf

end ProjectiveTwistorEinsteinGerms.BiUpperLeakage
end
