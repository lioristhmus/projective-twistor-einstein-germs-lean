module

public import ProjectiveTwistorEinsteinGerms.Spinor.AtomicOpeningMass
public import ProjectiveTwistorEinsteinGerms.Spinor.OrderedProductSelection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.DiagramBlockEmbedding

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open NormalizedContractionDiagram ContractionOutputDegree ActualContractionTensor
open ActualFirstOpening FixedValenceDiagram FixedValenceShiftAtoms BiTensorDiagonal
open BiContractionSeparation BiTensorDifferentiation OrderedProductSelection
open scoped BigOperators

/-- External occurrences come first, inner occurrences second, each with
its original relative order and with explicit disjoint index maps. -/
def degrees {a b : ℕ} (s : Fin a → ℕ) (p : Fin b → ℕ) : Fin (a + b) → ℕ := Fin.append s p

theorem degrees_external {a b : ℕ} (s : Fin a → ℕ) (p : Fin b → ℕ) (i : Fin a) :
    degrees s p (Fin.castAdd b i) = s i := Fin.append_left _ _ _

theorem degrees_inner {a b : ℕ} (s : Fin a → ℕ) (p : Fin b → ℕ) (i : Fin b) :
    degrees s p (Fin.natAdd a i) = p i := Fin.append_right _ _ _

theorem inner_injective (a b : ℕ) : Function.Injective (Fin.natAdd a : Fin b → Fin (a + b)) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  dsimp only [Fin.val_natAdd] at hv
  omega

/-- Preserve every original edge and its ordered ports; only the input
owner label is embedded into the disjoint inner block. -/
def prepend (a : ℕ) {b e : ℕ} (D : Diagram b e) : Diagram (a + b) e where
  owner t := Fin.natAdd a (D.owner t)
  portOrder := D.portOrder
  portOrder_nodup := D.portOrder_nodup
  portOrder_complete := D.portOrder_complete

theorem incident_external {a b e : ℕ} (D : Diagram b e) (i : Fin a) :
    incidentPorts (prepend a D) (Fin.castAdd b i) = [] := by
  have hn (t : Port e) : (prepend a D).owner t ≠ Fin.castAdd b i := by
    intro h
    have hv := congrArg Fin.val h
    change a + (D.owner t).val = i.val at hv
    omega
  simp [incidentPorts, hn]

theorem incident_inner {a b e : ℕ} (D : Diagram b e) (i : Fin b) :
    incidentPorts (prepend a D) (Fin.natAdd a i) = incidentPorts D i := by
  change D.portOrder.filter (fun t => decide (Fin.natAdd a (D.owner t) = Fin.natAdd a i)) = _
  simp only [(inner_injective a b).eq_iff, incidentPorts]

theorem prepend_valid {a b e : ℕ} (D : Diagram b e) (s : Fin a → ℕ) (p : Fin b → ℕ)
    (hD : Admissible D p) : Admissible (prepend a D) (degrees s p) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [incident_external, degrees_external]
    exact Nat.zero_le _
  · rw [incident_inner, degrees_inner]
    exact hD j

theorem prepend_loopFree {a b e : ℕ} (D : Diagram b e) (hD : LoopFree D) :
    LoopFree (prepend a D) := by
  intro edge h
  exact hD edge ((inner_injective a b) h)

theorem output_prepend {a b e : ℕ} (D : Diagram b e) (s : Fin a → ℕ) (p : Fin b → ℕ) :
    outputDegree (prepend a D) (degrees s p) = (∑ i : Fin a, s i) + outputDegree D p := by
  unfold outputDegree
  rw [Fin.sum_univ_add]
  simp only [incident_external, incident_inner, degrees_external, degrees_inner,
    List.length_nil, Nat.sub_zero]

/-- Exact TWO-spin polynomial identity on arbitrary joint input values;
no restriction to products of one-spin pure tensors is imposed. -/
theorem jointValue_prepend {a b e f : ℕ} (D : Diagram b e) (E : Diagram b f)
    (s t : Fin a → ℕ) (p q : Fin b → ℕ) (F : Fin a → BiPoly) (G : Fin b → BiPoly) :
    jointValue (prepend a D) (prepend a E) (degrees s p) (degrees t q) (Fin.append F G) =
      (∏ i : Fin a, F i) * jointValue D E p q G := by
  simp only [jointValue, Fin.prod_univ_add, incidentWord, incident_external, incident_inner,
    List.map_nil, degrees_external, degrees_inner, Fin.append_left, Fin.append_right,
    right_nil, left_nil]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  exact (mul_smul_comm _ _ _).symm

def embedAtom {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ} (A : Atom p q N M)
    (s t : Fin a → ℕ) :
    Atom (degrees s p) (degrees t q) ((∑ i : Fin a, s i) + N) ((∑ i : Fin a, t i) + M) where
  leftEdges := A.leftEdges
  rightEdges := A.rightEdges
  left := prepend a A.left
  right := prepend a A.right
  left_valid := prepend_valid A.left s p A.left_valid
  right_valid := prepend_valid A.right t q A.right_valid
  left_loopFree := prepend_loopFree A.left A.left_loopFree
  right_loopFree := prepend_loopFree A.right A.right_loopFree
  left_output := by
    rw [actual_output_rank, output_prepend, ← actual_output_rank, A.left_output]
  right_output := by
    rw [actual_output_rank, output_prepend, ← actual_output_rank, A.right_output]

def externalInputs {a b : ℕ} (s t : Fin a → ℕ) (p q : Fin b → ℕ)
    (U : ∀ i, MixedInput ℂ (degrees s p i) (degrees t q i)) :
    ∀ i, MixedInput ℂ (s i) (t i) := fun i =>
  castTensor (degrees_external s p i) (degrees_external t q i) (U (Fin.castAdd b i))

def innerInputs {a b : ℕ} (s t : Fin a → ℕ) (p q : Fin b → ℕ)
    (U : ∀ i, MixedInput ℂ (degrees s p i) (degrees t q i)) :
    ∀ i, MixedInput ℂ (p i) (q i) := fun i =>
  castTensor (degrees_inner s p i) (degrees_inner t q i) (U (Fin.natAdd a i))

theorem joint_inputs_split {a b : ℕ} (s t : Fin a → ℕ) (p q : Fin b → ℕ)
    (U : ∀ i, MixedInput ℂ (degrees s p i) (degrees t q i)) :
    (fun i => jointDiagonal (degrees s p i) (degrees t q i) (U i)) =
      Fin.append (fun i => jointDiagonal (s i) (t i) (externalInputs s t p q U i))
        (fun i => jointDiagonal (p i) (q i) (innerInputs s t p q U i)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
    exact (cast_joint (degrees_external s p j) (degrees_external t q j) _).symm
  · rw [Fin.append_right]
    exact (cast_joint (degrees_inner s p j) (degrees_inner t q j) _).symm

/-- Actual atom identity with original full mixed inputs and exact output
valences; every external input occurrence is a free tensor factor. -/
theorem embedAtom_actual {a b : ℕ} {p q : Fin b → ℕ} {N M : ℕ} (A : Atom p q N M)
    (s t : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (degrees s p i) (degrees t q i)) :
    jointDiagonal ((∑ i : Fin a, s i) + N) ((∑ i : Fin a, t i) + M)
      (atomMap (embedAtom A s t) U) =
      (∏ i : Fin a, jointDiagonal (s i) (t i) (externalInputs s t p q U i)) *
        jointDiagonal N M (atomMap A (innerInputs s t p q U)) := by
  rw [joint_atomMap, ActualDiagramMultilinear.joint_diagram_value]
  · simp only [embedAtom]
    rw [joint_inputs_split, jointValue_prepend, joint_atomMap,
      ActualDiagramMultilinear.joint_diagram_value A.left A.right p q A.left_valid A.right_valid]
  · exact (embedAtom A s t).left_valid
  · exact (embedAtom A s t).right_valid

end ProjectiveTwistorEinsteinGerms.DiagramBlockEmbedding
end
