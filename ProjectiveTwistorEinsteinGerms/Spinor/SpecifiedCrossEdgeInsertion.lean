module

public import ProjectiveTwistorEinsteinGerms.Spinor.AtomicCrossEdgeMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.SpecifiedCrossEdgeInsertion

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceAtomicMass
open NormalizedContractionDiagram ActualContractionTensor BiTensorDiagonal BiTensorDifferentiation
open BiContractionSeparation JointDiagramDerivative JointFixedCrossEdge
open SelectedBlockEmbedding CrossEdgeSubstitution AtomicFreeFactorExtension
open DiagramBlockEmbedding FixedCrossEdge ContractionEdgeAddition OrderedProductSelection
open scoped BigOperators

def empty (n : ℕ) : Diagram n 0 where
  owner u := Fin.elim0 u.1
  portOrder := []
  portOrder_nodup := by simp
  portOrder_complete u := Fin.elim0 u.1

theorem incident_empty {n : ℕ} (i : Fin n) : incidentPorts (empty n) i = [] := rfl

theorem empty_valid {n : ℕ} (p : Fin n → ℕ) : Admissible (empty n) p := by
  intro i
  simp only [incident_empty, List.length_nil, Nat.zero_le]

theorem jointSelected_empty {n : ℕ} (p q : Fin n → ℕ) (F : Fin n → BiPoly)
    (w z : Fin n → List SpinIndex) :
    jointSelected (empty n) (empty n) p q F w z =
      ∏ i : Fin n, selectedLinear (p i) (q i) (w i) (z i) (F i) := by
  simp [jointSelected, empty, incidentWord, incidentPorts, alternatingWeight, Assignment, Port]

theorem selected_pair_insert_left {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (N M : ℕ) (hp : P v = N) (hq : Q v = M) (W : MixedInput ℂ N M)
    (U : ∀ k : Fin a, MixedInput ℂ (P (v.succAbove k)) (Q (v.succAbove k)))
    (i : Fin a) (x y : SpinIndex) :
    jointSelected (empty (a + 1)) (empty (a + 1)) P Q
        (fun k => jointDiagonal (P k) (Q k) (insertFamily P Q v N M hp hq W U k))
        (pairHeads (v.succAbove i) v x y) (fun _ => []) =
      externalLeft (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k))
        (fun k => jointDiagonal _ _ (U k)) i x * leftNormalized N [y] (jointDiagonal N M W) := by
  have hs : pairHeads (v.succAbove i) v x y v = [y] := by
    simp only [pairHeads, ite_eq_right (Fin.ne_succAbove v i), ite_true]
  have ho (k : Fin a) : pairHeads (v.succAbove i) v x y (v.succAbove k) = headAt i x k := by
    simp only [pairHeads, headAt, Fin.succAbove_right_inj,
      ite_eq_right (Fin.succAbove_ne v k)]
  rw [jointSelected_empty, Fin.prod_univ_succAbove _ v]
  simp only [hs, ho, insert_joint_same, insert_joint_other]
  change leftNormalized (P v) [y] (rightNormalized (Q v) [] (jointDiagonal N M W)) *
    externalLeft (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k))
      (fun k => jointDiagonal _ _ (U k)) i x = _
  rw [hp, hq, right_nil, mul_comm]

theorem selected_pair_insert_right {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (N M : ℕ) (hp : P v = N) (hq : Q v = M) (W : MixedInput ℂ N M)
    (U : ∀ k : Fin a, MixedInput ℂ (P (v.succAbove k)) (Q (v.succAbove k)))
    (i : Fin a) (x y : SpinIndex) :
    jointSelected (empty (a + 1)) (empty (a + 1)) P Q
        (fun k => jointDiagonal (P k) (Q k) (insertFamily P Q v N M hp hq W U k))
        (fun _ => []) (pairHeads (v.succAbove i) v x y) =
      externalRight (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k))
        (fun k => jointDiagonal _ _ (U k)) i x * rightNormalized M [y] (jointDiagonal N M W) := by
  have hs : pairHeads (v.succAbove i) v x y v = [y] := by
    simp only [pairHeads, ite_eq_right (Fin.ne_succAbove v i), ite_true]
  have ho (k : Fin a) : pairHeads (v.succAbove i) v x y (v.succAbove k) = headAt i x k := by
    simp only [pairHeads, headAt, Fin.succAbove_right_inj,
      ite_eq_right (Fin.succAbove_ne v k)]
  rw [jointSelected_empty, Fin.prod_univ_succAbove _ v]
  simp only [hs, ho, insert_joint_same, insert_joint_other]
  change leftNormalized (P v) [] (rightNormalized (Q v) [y] (jointDiagonal N M W)) *
    externalRight (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k))
      (fun k => jointDiagonal _ _ (U k)) i x = _
  rw [hp, hq, left_nil, mul_comm]

/-- Original outer occurrence v is replaced by W; the edge partner stays
at v.succAbove i, with exactly its original normalization and orientation. -/
theorem outer_left_kernel {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (N M : ℕ) (hp : P v = N) (hq : Q v = M) (W : MixedInput ℂ N M)
    (U : ∀ k : Fin a, MixedInput ℂ (P (v.succAbove k)) (Q (v.succAbove k)))
    (i : Fin a) (hi : 0 < P (v.succAbove i)) :
    polynomialDiagram (addDiagram (empty (a + 1)) (v.succAbove i) v) (empty (a + 1))
        P Q (insertFamily P Q v N M hp hq W U) =
      leftKernel (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k))
        (fun k => jointDiagonal _ _ (U k)) i N (jointDiagonal N M W) := by
  rw [← jointValue_actual, fixed_left_actual (empty (a + 1)) (empty (a + 1)) P Q
    (insertFamily P Q v N M hp hq W U) (v.succAbove i) v (Fin.ne_succAbove v i) hi]
  simp_rw [selected_pair_insert_left]
  exact (leftKernel_apply _ _ _ _ _ _).symm

theorem outer_right_kernel {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (N M : ℕ) (hp : P v = N) (hq : Q v = M) (W : MixedInput ℂ N M)
    (U : ∀ k : Fin a, MixedInput ℂ (P (v.succAbove k)) (Q (v.succAbove k)))
    (i : Fin a) (hi : 0 < Q (v.succAbove i)) :
    polynomialDiagram (empty (a + 1)) (addDiagram (empty (a + 1)) (v.succAbove i) v)
        P Q (insertFamily P Q v N M hp hq W U) =
      rightKernel (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k))
        (fun k => jointDiagonal _ _ (U k)) i M (jointDiagonal N M W) := by
  rw [← jointValue_actual, fixed_right_actual (empty (a + 1)) (empty (a + 1)) P Q
    (insertFamily P Q v N M hp hq W U) (v.succAbove i) v (Fin.ne_succAbove v i) hi]
  simp_rw [selected_pair_insert_right]
  exact (rightKernel_apply _ _ _ _ _ _).symm

theorem outer_left_joint {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (N M : ℕ) (hp : P v = N) (hq : Q v = M) (W : MixedInput ℂ N M)
    (U : ∀ k : Fin a, MixedInput ℂ (P (v.succAbove k)) (Q (v.succAbove k)))
    (i : Fin a) (hi : 0 < P (v.succAbove i)) (hN : 0 < N) :
    jointDiagonal _ _ (diagram (addDiagram (empty (a + 1)) (v.succAbove i) v) (empty (a + 1))
        P Q (insertFamily P Q v N M hp hq W U)) =
      leftKernel (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k))
        (fun k => jointDiagonal _ _ (U k)) i N (jointDiagonal N M W) := by
  have hv : Admissible (addDiagram (empty (a + 1)) (v.succAbove i) v) P :=
    fixed_valid _ _ _ _ (Fin.ne_succAbove v i)
      (by simpa only [incident_empty, List.length_nil] using hi)
      (by simpa only [incident_empty, List.length_nil, hp] using hN) (empty_valid P)
  rw [ActualDiagramMultilinear.joint_diagram_value _ _ _ _ hv (empty_valid Q), jointValue_actual]
  exact outer_left_kernel P Q v N M hp hq W U i hi

theorem outer_right_joint {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (N M : ℕ) (hp : P v = N) (hq : Q v = M) (W : MixedInput ℂ N M)
    (U : ∀ k : Fin a, MixedInput ℂ (P (v.succAbove k)) (Q (v.succAbove k)))
    (i : Fin a) (hi : 0 < Q (v.succAbove i)) (hM : 0 < M) :
    jointDiagonal _ _ (diagram (empty (a + 1)) (addDiagram (empty (a + 1)) (v.succAbove i) v)
        P Q (insertFamily P Q v N M hp hq W U)) =
      rightKernel (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k))
        (fun k => jointDiagonal _ _ (U k)) i M (jointDiagonal N M W) := by
  have hv : Admissible (addDiagram (empty (a + 1)) (v.succAbove i) v) Q :=
    fixed_valid _ _ _ _ (Fin.ne_succAbove v i)
      (by simpa only [incident_empty, List.length_nil] using hi)
      (by simpa only [incident_empty, List.length_nil, hq] using hM) (empty_valid Q)
  rw [ActualDiagramMultilinear.joint_diagram_value _ _ _ _ (empty_valid P) hv, jointValue_actual]
  exact outer_right_kernel P Q v N M hp hq W U i hi

/-- Actual original specified-position one-edge insertion, target
existence and SAME original atomic infimum mass, without arity loss. -/
theorem left_position_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M : ℕ) (hp : P v = N) (hq : Q v = M)
    (i : Fin a) (hi : 0 < P (v.succAbove i)) (hN : 0 < N) (B : diagramSpan p q N M) :
    ∃ T : diagramSpan (degrees (fun k => P (v.succAbove k)) p)
      (degrees (fun k => Q (v.succAbove k)) q)
      (((∑ k : Fin a, P (v.succAbove k)) + N) - 2) ((∑ k : Fin a, Q (v.succAbove k)) + M),
      (∀ U, AtomicCrossEdgeMass.observation _ _ p q _ _ U T.val =
        jointDiagonal _ _ (diagram (addDiagram (empty (a + 1)) (v.succAbove i) v) (empty (a + 1))
          P Q (insertFamily P Q v N M hp hq (B.val (innerInputs _ _ p q U))
            (externalInputs _ _ p q U)))) ∧ atomicMass T ≤ atomicMass B := by
  obtain ⟨T, hT, hb⟩ := AtomicCrossEdgeMass.left_exists
    (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k)) i hi hN B
  refine ⟨T, ?_, hb⟩
  intro U
  rw [hT U]
  exact (outer_left_joint P Q v N M hp hq (B.val (innerInputs _ _ p q U))
    (externalInputs _ _ p q U) i hi hN).symm

theorem right_position_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M : ℕ) (hp : P v = N) (hq : Q v = M)
    (i : Fin a) (hi : 0 < Q (v.succAbove i)) (hM : 0 < M) (B : diagramSpan p q N M) :
    ∃ T : diagramSpan (degrees (fun k => P (v.succAbove k)) p)
      (degrees (fun k => Q (v.succAbove k)) q)
      ((∑ k : Fin a, P (v.succAbove k)) + N) (((∑ k : Fin a, Q (v.succAbove k)) + M) - 2),
      (∀ U, AtomicCrossEdgeMass.observation _ _ p q _ _ U T.val =
        jointDiagonal _ _ (diagram (empty (a + 1)) (addDiagram (empty (a + 1)) (v.succAbove i) v)
          P Q (insertFamily P Q v N M hp hq (B.val (innerInputs _ _ p q U))
            (externalInputs _ _ p q U)))) ∧ atomicMass T ≤ atomicMass B := by
  obtain ⟨T, hT, hb⟩ := AtomicCrossEdgeMass.right_exists
    (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k)) i hi hM B
  refine ⟨T, ?_, hb⟩
  intro U
  rw [hT U]
  exact (outer_right_joint P Q v N M hp hq (B.val (innerInputs _ _ p q U))
    (externalInputs _ _ p q U) i hi hM).symm

end ProjectiveTwistorEinsteinGerms.SpecifiedCrossEdgeInsertion
end
