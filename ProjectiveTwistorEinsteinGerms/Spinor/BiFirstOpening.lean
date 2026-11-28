module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiOpenedDiagram
public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionGeneralOpening

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BiFirstOpening

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open TensorSlotDiagonal ActualTensorSlotDiagonal BiTensorDiagonal BiTensorSeparation
open BiContractionSeparation BiOpeningAlgebra BiOpenedDiagram
open NormalizedContractionDiagram ActualContractionTensor ContractionOpeningFormula
open ContractionGeneralOpening
open scoped BigOperators

/-- First opening with the original 1/p and oriented port signs, for
arbitrary finite separated input expansions. The other spin diagram is
retained in EVERY term. This is not a pure-tensor-only endpoint. -/
theorem first_opening_expanded {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (v : Fin a) (p q : Fin a → ℕ) {κ : Fin a → Type*} [∀ i, Fintype (κ i)]
    (A B : ∀ i, κ i → Poly) (n : ℕ) (hp : p v = n + 1) (G : κ v → Poly)
    (hD : Admissible D p) (hA : ∀ i k, (A i k).IsHomogeneous (p i)) :
    contractLeft (fun c => jointValue D E p q
      (Function.update (fun i => ∑ k, separate (A i k) (B i k)) v
        (lowerLeft (∑ k, separate (G k) (B v k)) c))) =
      (((n + 1 : ℕ) : ℂ))⁻¹ • ((incidentPorts D v).map (fun t => portSign t •
        openedJointValue D E p q (fun i => ∑ k, separate (A i k) (B i k)) n
          (∑ k, separate (G k) (B v k)) t)).sum := by
  have hx : (fun c => jointValue D E p q
      (Function.update (fun i => ∑ k, separate (A i k) (B i k)) v
        (lowerLeft (∑ k, separate (G k) (B v k)) c))) =
      (fun c => ∑ r : ∀ i, κ i, separate
        (value D p (Function.update (fun i => A i (r i)) v (lower (G (r v)) c)))
        (value E q (fun i => B i (r i)))) := by
    funext c
    exact lower_replacement_expansion D E p q A B v G c
  rw [hx, contractLeft_sum, opened_sum_expansion, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [contractLeft_separate,
    original_opening D v p (fun i => A i (r i)) n hp (G (r v)) hD (fun i => hA i (r i)),
    separate_smul_left, separate_opened_sum]

/-- The SAME first opening identity on the full faithful joint
polynomials of arbitrary ORIGINAL mixed inputs. Both independent spin
factors and all ordered component multiplicities remain present. -/
theorem first_opening_joint_inputs {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (v : Fin a) (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (n : ℕ) (hp : p v = n + 1) (W : MixedInput ℂ n (q v)) (hD : Admissible D p) :
    contractLeft (fun c => jointValue D E p q
      (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
        (lowerLeft (jointDiagonal n (q v) W) c))) =
      (((n + 1 : ℕ) : ℂ))⁻¹ • ((incidentPorts D v).map (fun t => portSign t •
        openedJointValue D E p q (fun i => jointDiagonal (p i) (q i) (U i)) n
          (jointDiagonal n (q v) W) t)).sum := by
  let A := fun (i : Fin a) (t : Fin (q i) → SpinIndex) =>
    diagonal (p i) (leftComponents (p i) (q i) (U i) t)
  let B := fun (i : Fin a) (t : Fin (q i) → SpinIndex) => (monomial (slotExponent (q i) t) 1 : Poly)
  let G := fun t : Fin (q v) → SpinIndex => diagonal n (leftComponents n (q v) W t)
  have hF : (fun i => jointDiagonal (p i) (q i) (U i)) =
      (fun i => ∑ t : Fin (q i) → SpinIndex, separate (A i t) (B i t)) := by
    funext i
    exact joint_separate_expansion (p i) (q i) (U i)
  have hG : jointDiagonal n (q v) W = ∑ t : Fin (q v) → SpinIndex, separate (G t) (B v t) :=
    joint_separate_expansion n (q v) W
  rw [hF, hG]
  exact first_opening_expanded D E v p q A B n hp G hD
    (fun i t => diagonal_homogeneous (p i) (leftComponents (p i) (q i) (U i) t))

end ProjectiveTwistorEinsteinGerms.BiFirstOpening
end
