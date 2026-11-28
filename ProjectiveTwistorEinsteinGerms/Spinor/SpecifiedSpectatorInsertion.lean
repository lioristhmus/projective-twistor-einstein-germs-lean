module

public import ProjectiveTwistorEinsteinGerms.Spinor.AtomicSpectatorEdgeMass

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.SpecifiedSpectatorInsertion

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceAtomicMass
open NormalizedContractionDiagram ActualContractionTensor BiTensorDiagonal BiTensorDifferentiation
open BiContractionSeparation JointDiagramDerivative JointFixedCrossEdge
open SpecifiedCrossEdgeInsertion SpectatorEdgeEmbedding AtomicFreeFactorExtension
open DiagramBlockEmbedding FixedCrossEdge ContractionEdgeAddition OrderedProductSelection
open scoped BigOperators

theorem selected_pair_insert_left {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (N M : ℕ) (hp : P v = N) (hq : Q v = M) (W : MixedInput ℂ N M)
    (U : ∀ k : Fin a, MixedInput ℂ (P (v.succAbove k)) (Q (v.succAbove k)))
    (i j : Fin a) (x y : SpinIndex) :
    jointSelected (empty (a + 1)) (empty (a + 1)) P Q
        (fun k => jointDiagonal (P k) (Q k) (insertFamily P Q v N M hp hq W U k))
        (pairHeads (v.succAbove i) (v.succAbove j) x y) (fun _ => []) =
      externalPairLeft (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k))
        (fun k => jointDiagonal _ _ (U k)) i j x y * jointDiagonal N M W := by
  have hs : pairHeads (v.succAbove i) (v.succAbove j) x y v = [] := by
    simp only [pairHeads, ite_eq_right (Fin.ne_succAbove v i), ite_eq_right (Fin.ne_succAbove v j)]
  have ho (k : Fin a) :
      pairHeads (v.succAbove i) (v.succAbove j) x y (v.succAbove k) = pairHeads i j x y k := by
    simp only [pairHeads, Fin.succAbove_right_inj]
  rw [jointSelected_empty, Fin.prod_univ_succAbove _ v]
  simp only [hs, ho, insert_joint_same, insert_joint_other]
  change leftNormalized (P v) [] (rightNormalized (Q v) [] (jointDiagonal N M W)) *
    externalPairLeft (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k))
      (fun k => jointDiagonal _ _ (U k)) i j x y = _
  rw [right_nil, left_nil, mul_comm]

theorem selected_pair_insert_right {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (N M : ℕ) (hp : P v = N) (hq : Q v = M) (W : MixedInput ℂ N M)
    (U : ∀ k : Fin a, MixedInput ℂ (P (v.succAbove k)) (Q (v.succAbove k)))
    (i j : Fin a) (x y : SpinIndex) :
    jointSelected (empty (a + 1)) (empty (a + 1)) P Q
        (fun k => jointDiagonal (P k) (Q k) (insertFamily P Q v N M hp hq W U k))
        (fun _ => []) (pairHeads (v.succAbove i) (v.succAbove j) x y) =
      externalPairRight (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k))
        (fun k => jointDiagonal _ _ (U k)) i j x y * jointDiagonal N M W := by
  have hs : pairHeads (v.succAbove i) (v.succAbove j) x y v = [] := by
    simp only [pairHeads, ite_eq_right (Fin.ne_succAbove v i), ite_eq_right (Fin.ne_succAbove v j)]
  have ho (k : Fin a) :
      pairHeads (v.succAbove i) (v.succAbove j) x y (v.succAbove k) = pairHeads i j x y k := by
    simp only [pairHeads, Fin.succAbove_right_inj]
  rw [jointSelected_empty, Fin.prod_univ_succAbove _ v]
  simp only [hs, ho, insert_joint_same, insert_joint_other]
  change leftNormalized (P v) [] (rightNormalized (Q v) [] (jointDiagonal N M W)) *
    externalPairRight (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k))
      (fun k => jointDiagonal _ _ (U k)) i j x y = _
  rw [right_nil, left_nil, mul_comm]

theorem outer_left_value {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (N M : ℕ) (hp : P v = N) (hq : Q v = M) (W : MixedInput ℂ N M)
    (U : ∀ k : Fin a, MixedInput ℂ (P (v.succAbove k)) (Q (v.succAbove k)))
    (i j : Fin a) (hji : j ≠ i) (hi : 0 < P (v.succAbove i)) :
    polynomialDiagram (addDiagram (empty (a + 1)) (v.succAbove i) (v.succAbove j)) (empty (a + 1))
        P Q (insertFamily P Q v N M hp hq W U) =
      spectatorLeft (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k))
        (fun k => jointDiagonal _ _ (U k)) i j * jointDiagonal N M W := by
  rw [← jointValue_actual, fixed_left_actual (empty (a + 1)) (empty (a + 1)) P Q
    (insertFamily P Q v N M hp hq W U) (v.succAbove i) (v.succAbove j)
    (fun h => hji (Fin.succAbove_right_injective h)) hi]
  simp_rw [selected_pair_insert_left]
  simp only [spectatorLeft, Finset.sum_mul, smul_mul_assoc]

theorem outer_right_value {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (N M : ℕ) (hp : P v = N) (hq : Q v = M) (W : MixedInput ℂ N M)
    (U : ∀ k : Fin a, MixedInput ℂ (P (v.succAbove k)) (Q (v.succAbove k)))
    (i j : Fin a) (hji : j ≠ i) (hi : 0 < Q (v.succAbove i)) :
    polynomialDiagram (empty (a + 1)) (addDiagram (empty (a + 1)) (v.succAbove i) (v.succAbove j))
        P Q (insertFamily P Q v N M hp hq W U) =
      spectatorRight (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k))
        (fun k => jointDiagonal _ _ (U k)) i j * jointDiagonal N M W := by
  rw [← jointValue_actual, fixed_right_actual (empty (a + 1)) (empty (a + 1)) P Q
    (insertFamily P Q v N M hp hq W U) (v.succAbove i) (v.succAbove j)
    (fun h => hji (Fin.succAbove_right_injective h)) hi]
  simp_rw [selected_pair_insert_right]
  simp only [spectatorRight, Finset.sum_mul, smul_mul_assoc]

theorem outer_left_joint {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (N M : ℕ) (hp : P v = N) (hq : Q v = M) (W : MixedInput ℂ N M)
    (U : ∀ k : Fin a, MixedInput ℂ (P (v.succAbove k)) (Q (v.succAbove k)))
    (i j : Fin a) (hji : j ≠ i) (hi : 0 < P (v.succAbove i)) (hj : 0 < P (v.succAbove j)) :
    jointDiagonal _ _ (diagram
        (addDiagram (empty (a + 1)) (v.succAbove i) (v.succAbove j)) (empty (a + 1))
        P Q (insertFamily P Q v N M hp hq W U)) =
      spectatorLeft (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k))
        (fun k => jointDiagonal _ _ (U k)) i j * jointDiagonal N M W := by
  have hv : Admissible (addDiagram (empty (a + 1)) (v.succAbove i) (v.succAbove j)) P :=
    fixed_valid _ _ _ _ (fun h => hji (Fin.succAbove_right_injective h))
      (by simpa only [incident_empty, List.length_nil] using hi)
      (by simpa only [incident_empty, List.length_nil] using hj) (empty_valid P)
  rw [ActualDiagramMultilinear.joint_diagram_value _ _ _ _ hv (empty_valid Q), jointValue_actual]
  exact outer_left_value P Q v N M hp hq W U i j hji hi

theorem outer_right_joint {a : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (N M : ℕ) (hp : P v = N) (hq : Q v = M) (W : MixedInput ℂ N M)
    (U : ∀ k : Fin a, MixedInput ℂ (P (v.succAbove k)) (Q (v.succAbove k)))
    (i j : Fin a) (hji : j ≠ i) (hi : 0 < Q (v.succAbove i)) (hj : 0 < Q (v.succAbove j)) :
    jointDiagonal _ _ (diagram (empty (a + 1))
        (addDiagram (empty (a + 1)) (v.succAbove i) (v.succAbove j))
        P Q (insertFamily P Q v N M hp hq W U)) =
      spectatorRight (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k))
        (fun k => jointDiagonal _ _ (U k)) i j * jointDiagonal N M W := by
  have hv : Admissible (addDiagram (empty (a + 1)) (v.succAbove i) (v.succAbove j)) Q :=
    fixed_valid _ _ _ _ (fun h => hji (Fin.succAbove_right_injective h))
      (by simpa only [incident_empty, List.length_nil] using hi)
      (by simpa only [incident_empty, List.length_nil] using hj) (empty_valid Q)
  rw [ActualDiagramMultilinear.joint_diagram_value _ _ _ _ (empty_valid P) hv, jointValue_actual]
  exact outer_right_value P Q v N M hp hq W U i j hji hi

theorem left_position_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M : ℕ) (hp : P v = N) (hq : Q v = M)
    (i j : Fin a) (hji : j ≠ i) (hi : 0 < P (v.succAbove i)) (hj : 0 < P (v.succAbove j))
    (B : diagramSpan p q N M) :
    ∃ T : diagramSpan (degrees (fun k => P (v.succAbove k)) p)
      (degrees (fun k => Q (v.succAbove k)) q)
      (((∑ k : Fin a, P (v.succAbove k)) + N) - 2) ((∑ k : Fin a, Q (v.succAbove k)) + M),
      (∀ U, AtomicCrossEdgeMass.observation _ _ p q _ _ U T.val =
        jointDiagonal _ _ (diagram
          (addDiagram (empty (a + 1)) (v.succAbove i) (v.succAbove j)) (empty (a + 1))
          P Q (insertFamily P Q v N M hp hq (B.val (innerInputs _ _ p q U))
            (externalInputs _ _ p q U)))) ∧ atomicMass T ≤ atomicMass B := by
  obtain ⟨T, hT, hb⟩ := AtomicSpectatorEdgeMass.left_exists
    (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k)) i j hji hi hj B
  refine ⟨T, ?_, hb⟩
  intro U
  rw [hT U]
  exact (outer_left_joint P Q v N M hp hq (B.val (innerInputs _ _ p q U))
    (externalInputs _ _ p q U) i j hji hi hj).symm

theorem right_position_exists {a b : ℕ} (P Q : Fin (a + 1) → ℕ) (v : Fin (a + 1))
    (p q : Fin b → ℕ) (N M : ℕ) (hp : P v = N) (hq : Q v = M)
    (i j : Fin a) (hji : j ≠ i) (hi : 0 < Q (v.succAbove i)) (hj : 0 < Q (v.succAbove j))
    (B : diagramSpan p q N M) :
    ∃ T : diagramSpan (degrees (fun k => P (v.succAbove k)) p)
      (degrees (fun k => Q (v.succAbove k)) q)
      ((∑ k : Fin a, P (v.succAbove k)) + N) (((∑ k : Fin a, Q (v.succAbove k)) + M) - 2),
      (∀ U, AtomicCrossEdgeMass.observation _ _ p q _ _ U T.val =
        jointDiagonal _ _ (diagram (empty (a + 1))
          (addDiagram (empty (a + 1)) (v.succAbove i) (v.succAbove j))
          P Q (insertFamily P Q v N M hp hq (B.val (innerInputs _ _ p q U))
            (externalInputs _ _ p q U)))) ∧ atomicMass T ≤ atomicMass B := by
  obtain ⟨T, hT, hb⟩ := AtomicSpectatorEdgeMass.right_exists
    (fun k => P (v.succAbove k)) (fun k => Q (v.succAbove k)) i j hji hi hj B
  refine ⟨T, ?_, hb⟩
  intro U
  rw [hT U]
  exact (outer_right_joint P Q v N M hp hq (B.val (innerInputs _ _ p q U))
    (externalInputs _ _ p q U) i j hji hi hj).symm

end ProjectiveTwistorEinsteinGerms.SpecifiedSpectatorInsertion
end
