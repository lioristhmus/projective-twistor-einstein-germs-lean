module

public import ProjectiveTwistorEinsteinGerms.Spinor.SpecifiedCrossEdgeInsertion

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.SpectatorEdgeEmbedding

open FixedTangent Spinor MvPolynomial FixedValenceDiagram
open NormalizedContractionDiagram ActualContractionTensor BiTensorDiagonal BiTensorDifferentiation
open BiContractionSeparation JointDiagramDerivative JointFixedCrossEdge
open SelectedBlockEmbedding DiagramBlockEmbedding FixedCrossEdge ContractionEdgeAddition
open FixedValenceShiftAtoms
open scoped BigOperators

theorem pairHeads_external {a b : ℕ} (i j : Fin a) (x y : SpinIndex) :
    pairHeads (Fin.castAdd b i) (Fin.castAdd b j) x y =
      Fin.append (pairHeads i j x y) (fun _ => []) := by
  funext k
  refine Fin.addCases (fun v => ?_) (fun v => ?_) k
  · simp only [pairHeads, Fin.append_left, castAdd_eq_iff]
  · simp only [pairHeads, Fin.append_right, ite_eq_right (external_ne_inner i v),
      ite_eq_right (external_ne_inner j v)]

def externalPairLeft {a : ℕ} (s t : Fin a → ℕ) (F : Fin a → BiPoly)
    (i j : Fin a) (x y : SpinIndex) : BiPoly :=
  ∏ k : Fin a, selectedLinear (s k) (t k) (pairHeads i j x y k) [] (F k)

def externalPairRight {a : ℕ} (s t : Fin a → ℕ) (F : Fin a → BiPoly)
    (i j : Fin a) (x y : SpinIndex) : BiPoly :=
  ∏ k : Fin a, selectedLinear (s k) (t k) [] (pairHeads i j x y k) (F k)

def spectatorLeft {a : ℕ} (s t : Fin a → ℕ) (F : Fin a → BiPoly) (i j : Fin a) : BiPoly :=
  ∑ x : SpinIndex, ∑ y : SpinIndex, epsilonUpper x y • externalPairLeft s t F i j x y

def spectatorRight {a : ℕ} (s t : Fin a → ℕ) (F : Fin a → BiPoly) (i j : Fin a) : BiPoly :=
  ∑ x : SpinIndex, ∑ y : SpinIndex, epsilonUpper x y • externalPairRight s t F i j x y

theorem selected_spectator_left {a b e f : ℕ} (D : Diagram b e) (E : Diagram b f)
    (s t : Fin a → ℕ) (p q : Fin b → ℕ) (F : Fin a → BiPoly) (G : Fin b → BiPoly)
    (i j : Fin a) (x y : SpinIndex) :
    jointSelected (prepend a D) (prepend a E) (degrees s p) (degrees t q) (Fin.append F G)
        (pairHeads (Fin.castAdd b i) (Fin.castAdd b j) x y) (fun _ => []) =
      externalPairLeft s t F i j x y * jointValue D E p q G := by
  rw [pairHeads_external, nil_split a b, jointSelected_prepend, jointSelected_nil]
  rfl

theorem selected_spectator_right {a b e f : ℕ} (D : Diagram b e) (E : Diagram b f)
    (s t : Fin a → ℕ) (p q : Fin b → ℕ) (F : Fin a → BiPoly) (G : Fin b → BiPoly)
    (i j : Fin a) (x y : SpinIndex) :
    jointSelected (prepend a D) (prepend a E) (degrees s p) (degrees t q) (Fin.append F G)
        (fun _ => []) (pairHeads (Fin.castAdd b i) (Fin.castAdd b j) x y) =
      externalPairRight s t F i j x y * jointValue D E p q G := by
  rw [pairHeads_external, nil_split a b, jointSelected_prepend, jointSelected_nil]
  rfl

theorem spectator_left_value {a b e f : ℕ} (D : Diagram b e) (E : Diagram b f)
    (s t : Fin a → ℕ) (p q : Fin b → ℕ)
    (U : ∀ k, MixedInput ℂ (degrees s p k) (degrees t q k))
    (i j : Fin a) (hji : j ≠ i) (hi : 0 < s i) :
    jointValue (addDiagram (prepend a D) (Fin.castAdd b i) (Fin.castAdd b j)) (prepend a E)
        (degrees s p) (degrees t q)
        (fun k => jointDiagonal (degrees s p k) (degrees t q k) (U k)) =
      spectatorLeft s t (fun k => jointDiagonal (s k) (t k) (externalInputs s t p q U k)) i j *
        jointValue D E p q (fun k => jointDiagonal (p k) (q k) (innerInputs s t p q U k)) := by
  rw [fixed_left_actual _ _ _ _ U (Fin.castAdd b i) (Fin.castAdd b j)
    (fun h => hji ((castAdd_eq_iff j i).mp h))
    (by simpa only [degrees_external] using hi)]
  simp_rw [joint_inputs_split, selected_spectator_left]
  simp only [spectatorLeft, Finset.sum_mul, smul_mul_assoc]

theorem spectator_right_value {a b e f : ℕ} (D : Diagram b e) (E : Diagram b f)
    (s t : Fin a → ℕ) (p q : Fin b → ℕ)
    (U : ∀ k, MixedInput ℂ (degrees s p k) (degrees t q k))
    (i j : Fin a) (hji : j ≠ i) (hi : 0 < t i) :
    jointValue (prepend a D) (addDiagram (prepend a E) (Fin.castAdd b i) (Fin.castAdd b j))
        (degrees s p) (degrees t q)
        (fun k => jointDiagonal (degrees s p k) (degrees t q k) (U k)) =
      spectatorRight s t (fun k => jointDiagonal (s k) (t k) (externalInputs s t p q U k)) i j *
        jointValue D E p q (fun k => jointDiagonal (p k) (q k) (innerInputs s t p q U k)) := by
  rw [fixed_right_actual _ _ _ _ U (Fin.castAdd b i) (Fin.castAdd b j)
    (fun h => hji ((castAdd_eq_iff j i).mp h))
    (by simpa only [degrees_external] using hi)]
  simp_rw [joint_inputs_split, selected_spectator_right]
  simp only [spectatorRight, Finset.sum_mul, smul_mul_assoc]

def outerEdgeLeft {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ} (A : Atom p q N M)
    (s t : Fin a → ℕ) (i j : Fin a) (hji : j ≠ i) (hi : 0 < s i) (hj : 0 < s j) :
    Atom (degrees s p) (degrees t q) (((∑ k : Fin a, s k) + N) - 2)
      ((∑ k : Fin a, t k) + M) :=
  crossLeft (embedAtom A s t) (Fin.castAdd b i) (Fin.castAdd b j)
    (fun h => hji ((castAdd_eq_iff j i).mp h))
    (by simpa only [embedAtom, incident_external, List.length_nil, degrees_external] using hi)
    (by simpa only [embedAtom, incident_external, List.length_nil, degrees_external] using hj)

def outerEdgeRight {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ} (A : Atom p q N M)
    (s t : Fin a → ℕ) (i j : Fin a) (hji : j ≠ i) (hi : 0 < t i) (hj : 0 < t j) :
    Atom (degrees s p) (degrees t q) ((∑ k : Fin a, s k) + N)
      (((∑ k : Fin a, t k) + M) - 2) :=
  crossRight (embedAtom A s t) (Fin.castAdd b i) (Fin.castAdd b j)
    (fun h => hji ((castAdd_eq_iff j i).mp h))
    (by simpa only [embedAtom, incident_external, List.length_nil, degrees_external] using hi)
    (by simpa only [embedAtom, incident_external, List.length_nil, degrees_external] using hj)

theorem outerEdgeLeft_actual {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ} (A : Atom p q N M)
    (s t : Fin a → ℕ) (i j : Fin a) (hji : j ≠ i) (hi : 0 < s i) (hj : 0 < s j)
    (U : ∀ k, MixedInput ℂ (degrees s p k) (degrees t q k)) :
    jointDiagonal _ _ (atomMap (outerEdgeLeft A s t i j hji hi hj) U) =
      spectatorLeft s t (fun k => jointDiagonal (s k) (t k) (externalInputs s t p q U k)) i j *
        jointDiagonal N M (atomMap A (innerInputs s t p q U)) := by
  rw [joint_atomMap, ActualDiagramMultilinear.joint_diagram_value _ _ _ _
    (outerEdgeLeft A s t i j hji hi hj).left_valid (outerEdgeLeft A s t i j hji hi hj).right_valid]
  change jointValue (addDiagram (prepend a A.left) (Fin.castAdd b i) (Fin.castAdd b j))
    (prepend a A.right) _ _ _ = _
  rw [spectator_left_value _ _ _ _ _ _ U i j hji hi, joint_atomMap,
    ActualDiagramMultilinear.joint_diagram_value _ _ _ _ A.left_valid A.right_valid]

theorem outerEdgeRight_actual {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ} (A : Atom p q N M)
    (s t : Fin a → ℕ) (i j : Fin a) (hji : j ≠ i) (hi : 0 < t i) (hj : 0 < t j)
    (U : ∀ k, MixedInput ℂ (degrees s p k) (degrees t q k)) :
    jointDiagonal _ _ (atomMap (outerEdgeRight A s t i j hji hi hj) U) =
      spectatorRight s t (fun k => jointDiagonal (s k) (t k) (externalInputs s t p q U k)) i j *
        jointDiagonal N M (atomMap A (innerInputs s t p q U)) := by
  rw [joint_atomMap, ActualDiagramMultilinear.joint_diagram_value _ _ _ _
    (outerEdgeRight A s t i j hji hi hj).left_valid (outerEdgeRight A s t i j hji hi hj).right_valid]
  change jointValue (prepend a A.left)
    (addDiagram (prepend a A.right) (Fin.castAdd b i) (Fin.castAdd b j)) _ _ _ = _
  rw [spectator_right_value _ _ _ _ _ _ U i j hji hi, joint_atomMap,
    ActualDiagramMultilinear.joint_diagram_value _ _ _ _ A.left_valid A.right_valid]

end ProjectiveTwistorEinsteinGerms.SpectatorEdgeEmbedding
end
