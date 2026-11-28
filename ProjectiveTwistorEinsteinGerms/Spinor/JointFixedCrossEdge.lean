module

public import ProjectiveTwistorEinsteinGerms.Spinor.JointDiagramDerivative
public import ProjectiveTwistorEinsteinGerms.Spinor.FixedCrossEdge

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.JointFixedCrossEdge

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open TensorSlotDiagonal ActualTensorSlotDiagonal BiTensorDiagonal BiTensorDifferentiation
open NormalizedContractionDiagram ContractionOutputDegree BiContractionSeparation
open BiTensorSeparation BiSpinSwap ActualContractionTensor JointDiagramDerivative
open ContractionAddedEdgeValue ContractionEdgeAddition FixedCrossEdge FixedValenceDiagram
open DiagramBlockEmbedding
open scoped BigOperators

def pairHeads {n : ℕ} (v j : Fin n) (a b : SpinIndex) (i : Fin n) : List SpinIndex :=
  if i = v then [a] else if i = j then [b] else []

theorem prod_two_positions {M : Type*} [CommMonoid M] {n : ℕ} (G : Fin n → M)
    (v j : Fin n) (hjn : j ≠ v) :
    (∏ i : Fin n, G i) = G v * G j * ∏ i ∈ (Finset.univ.erase v).erase j, G i := by
  rw [← Finset.prod_erase_mul _ G (Finset.mem_univ v),
    ← Finset.prod_erase_mul _ G (by simp only [Finset.mem_erase, Finset.mem_univ, and_true]; exact hjn)]
  ac_rfl

theorem oneValue_pair {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ)
    (F : Fin n → Poly) (v j : Fin n) (hjn : j ≠ v) (a b : SpinIndex) :
    oneValue D p F (pairHeads v j a b) =
      ∑ s : Assignment e, edgeWeight s *
        (normalized (p v) (a :: incidentWord D v s) (F v) *
          normalized (p j) (b :: incidentWord D j s) (F j) * pairRemainingProduct D v j p F s) := by
  unfold oneValue
  apply Finset.sum_congr rfl
  intro s _
  rw [prod_two_positions _ v j hjn]
  have hr : (∏ i ∈ (Finset.univ.erase v).erase j,
      normalized (p i) (pairHeads v j a b i ++ incidentWord D i s) (F i)) =
      pairRemainingProduct D v j p F s := by
    apply Finset.prod_congr rfl
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    have hiv : i ≠ v := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
    simp only [pairHeads, ite_eq_right hiv, ite_eq_right hij, List.nil_append]
  rw [hr]
  simp only [pairHeads, ite_true, ite_eq_right hjn, List.singleton_append]
  rw [← C_mul']
  rfl

/-- The fixed-degree added edge is exactly the original epsilon sum of
two normalized slot selections, preserving the old ordered incident words. -/
theorem value_added_selected {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ)
    (F : Fin n → Poly) (v j : Fin n) (hjn : j ≠ v) (hv : 0 < p v) :
    value (addDiagram D v j) p F =
      ∑ a : SpinIndex, ∑ b : SpinIndex,
        epsilonUpper a b • oneValue D p F (pairHeads v j a b) := by
  rw [fixed_added_value D p F v j hjn hv]
  simp_rw [oneValue_pair D p F v j hjn, Finset.smul_sum, ← C_mul']
  calc
    _ = ∑ a : SpinIndex, ∑ s : Assignment e, ∑ b : SpinIndex,
        C (epsilonUpper a b) * edgeWeight s *
          (normalized (p v) (a :: incidentWord D v s) (F v) *
            normalized (p j) (b :: incidentWord D j s) (F j) * pairRemainingProduct D v j p F s) :=
      Finset.sum_comm
    _ = ∑ a : SpinIndex, ∑ b : SpinIndex, ∑ s : Assignment e,
        C (epsilonUpper a b) * edgeWeight s *
          (normalized (p v) (a :: incidentWord D v s) (F v) *
            normalized (p j) (b :: incidentWord D j s) (F j) * pairRemainingProduct D v j p F s) := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      apply Finset.sum_congr rfl
      intro s _
      ring

theorem fixed_left_expanded {n e f : ℕ} (D : Diagram n e) (E : Diagram n f)
    (p q : Fin n → ℕ) {κ : Fin n → Type*} [∀ i, Fintype (κ i)]
    (A B : ∀ i, κ i → Poly) (v j : Fin n) (hjn : j ≠ v) (hv : 0 < p v) :
    jointValue (addDiagram D v j) E p q (fun i => ∑ k, separate (A i k) (B i k)) =
      ∑ a : SpinIndex, ∑ b : SpinIndex, epsilonUpper a b •
        jointSelected D E p q (fun i => ∑ k, separate (A i k) (B i k))
          (pairHeads v j a b) (fun _ => []) := by
  have hEach (r : ∀ i, κ i) :
      separate (value (addDiagram D v j) p (fun i => A i (r i)))
        (value E q (fun i => B i (r i))) =
      ∑ a : SpinIndex, ∑ b : SpinIndex, epsilonUpper a b •
        separate (oneValue D p (fun i => A i (r i)) (pairHeads v j a b))
          (value E q (fun i => B i (r i))) := by
    rw [value_added_selected D p _ v j hjn hv, separate_sum_left]
    apply Finset.sum_congr rfl
    intro a _
    rw [separate_sum_left]
    apply Finset.sum_congr rfl
    intro b _
    exact separate_smul_first _ _ _
  rw [jointValue_expansion]
  simp_rw [hEach]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [jointSelected_expansion, Finset.smul_sum]
  simp only [oneValue_nil]

/-- Full two-spin actual-input formula: the other factor is retained
exactly, without a pure tensor hypothesis or auxiliary degree change. -/
theorem fixed_left_actual {n e f : ℕ} (D : Diagram n e) (E : Diagram n f)
    (p q : Fin n → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (v j : Fin n) (hjn : j ≠ v) (hv : 0 < p v) :
    jointValue (addDiagram D v j) E p q (fun i => jointDiagonal (p i) (q i) (U i)) =
      ∑ a : SpinIndex, ∑ b : SpinIndex, epsilonUpper a b •
        jointSelected D E p q (fun i => jointDiagonal (p i) (q i) (U i))
          (pairHeads v j a b) (fun _ => []) := by
  let A := fun (i : Fin n) (t : Fin (q i) → SpinIndex) =>
    diagonal (p i) (leftComponents (p i) (q i) (U i) t)
  let B := fun (i : Fin n) (t : Fin (q i) → SpinIndex) =>
    (monomial (slotExponent (q i) t) 1 : Poly)
  have hF : (fun i => jointDiagonal (p i) (q i) (U i)) =
      (fun i => ∑ t : Fin (q i) → SpinIndex, separate (A i t) (B i t)) := by
    funext i
    exact joint_separate_expansion (p i) (q i) (U i)
  rw [hF]
  exact fixed_left_expanded D E p q A B v j hjn hv

theorem fixed_right_actual {n e f : ℕ} (D : Diagram n e) (E : Diagram n f)
    (p q : Fin n → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (v j : Fin n) (hjn : j ≠ v) (hv : 0 < q v) :
    jointValue D (addDiagram E v j) p q (fun i => jointDiagonal (p i) (q i) (U i)) =
      ∑ a : SpinIndex, ∑ b : SpinIndex, epsilonUpper a b •
        jointSelected D E p q (fun i => jointDiagonal (p i) (q i) (U i))
          (fun _ => []) (pairHeads v j a b) := by
  have h := fixed_left_actual E D q p
    (fun i => TensorRightLowerNorm.swap (p i) (q i) (U i)) v j hjn hv
  simp only [← flip_joint] at h
  have hf := congrArg BiSpinSwap.flip h
  simpa only [flip_jointValue, flip_jointSelected, flip_involutive, map_sum, map_smul] using hf

end ProjectiveTwistorEinsteinGerms.JointFixedCrossEdge
end
