module

public import ProjectiveTwistorEinsteinGerms.Spinor.DiagramBlockEmbedding

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.DiagramInputRelabel

open FixedTangent Spinor MvPolynomial NormalizedContractionDiagram ContractionOutputDegree
open BiTensorDiagonal BiTensorDifferentiation BiContractionSeparation ActualContractionTensor
open ActualFirstOpening FixedValenceDiagram FixedValenceShiftAtoms
open scoped BigOperators

/-- Relabel ONLY input owners. Every edge, orientation and ordered port
is retained verbatim. No atom or occurrence is identified with another. -/
def relabel {a b e : ℕ} (σ : Fin a ≃ Fin b) (D : Diagram a e) : Diagram b e where
  owner t := σ (D.owner t)
  portOrder := D.portOrder
  portOrder_nodup := D.portOrder_nodup
  portOrder_complete := D.portOrder_complete

theorem incident {a b e : ℕ} (σ : Fin a ≃ Fin b) (D : Diagram a e) (j : Fin b) :
    incidentPorts (relabel σ D) j = incidentPorts D (σ.symm j) := by
  have h (t : Port e) : (σ (D.owner t) = j) ↔ D.owner t = σ.symm j := by
    constructor
    · intro he
      simpa only [Equiv.symm_apply_apply] using congrArg σ.symm he
    · intro he
      exact (congrArg σ he).trans (σ.apply_symm_apply j)
  simp only [incidentPorts, relabel, h]

theorem incident_word {a b e : ℕ} (σ : Fin a ≃ Fin b) (D : Diagram a e)
    (j : Fin b) (s : Assignment e) :
    incidentWord (relabel σ D) j s = incidentWord D (σ.symm j) s := by
  rw [incidentWord, incident, incidentWord]

theorem valid {a b e : ℕ} (σ : Fin a ≃ Fin b) (D : Diagram a e) (p : Fin a → ℕ)
    (hD : Admissible D p) : Admissible (relabel σ D) (fun j => p (σ.symm j)) := by
  intro j
  rw [incident]
  exact hD (σ.symm j)

theorem loopFree {a b e : ℕ} (σ : Fin a ≃ Fin b) (D : Diagram a e) (hD : LoopFree D) :
    LoopFree (relabel σ D) := by
  intro edge he
  exact hD edge (σ.injective he)

theorem output {a b e : ℕ} (σ : Fin a ≃ Fin b) (D : Diagram a e) (p : Fin a → ℕ) :
    outputDegree (relabel σ D) (fun j => p (σ.symm j)) = outputDegree D p := by
  unfold outputDegree
  simp only [incident]
  exact σ.symm.sum_comp (fun i => p i - (incidentPorts D i).length)

theorem inverse_output {a b e : ℕ} (σ : Fin a ≃ Fin b) (D : Diagram b e) (p : Fin a → ℕ) :
    outputDegree (relabel σ.symm D) p = outputDegree D (fun j => p (σ.symm j)) := by
  unfold outputDegree
  simp only [incident, Equiv.symm_symm]
  simpa only [Equiv.symm_apply_apply] using
    σ.sum_comp (fun j => p (σ.symm j) - (incidentPorts D j).length)

theorem relabel_inverse {a b e : ℕ} (σ : Fin a ≃ Fin b) (D : Diagram b e) :
    relabel σ (relabel σ.symm D) = D := by
  cases D
  simp only [relabel, Equiv.apply_symm_apply]

/-- Exact joint readout on arbitrary polynomials in BOTH spin factors. -/
theorem joint_value {a b e f : ℕ} (σ : Fin a ≃ Fin b) (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (F : Fin a → BiPoly) :
    jointValue (relabel σ D) (relabel σ E) (fun j => p (σ.symm j)) (fun j => q (σ.symm j))
      (fun j => F (σ.symm j)) = jointValue D E p q F := by
  unfold jointValue
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg (fun P : BiPoly => (alternatingWeight s * alternatingWeight t) • P)
  simp only [incident_word]
  exact σ.symm.prod_comp (fun i => leftNormalized (p i) (incidentWord D i s)
    (rightNormalized (q i) (incidentWord E i t) (F i)))

def relabelAtom {a b : ℕ} (σ : Fin a ≃ Fin b) {p q : Fin a → ℕ} {n m : ℕ}
    (A : Atom p q n m) : Atom (fun j => p (σ.symm j)) (fun j => q (σ.symm j)) n m where
  leftEdges := A.leftEdges
  rightEdges := A.rightEdges
  left := relabel σ A.left
  right := relabel σ A.right
  left_valid := valid σ A.left p A.left_valid
  right_valid := valid σ A.right q A.right_valid
  left_loopFree := loopFree σ A.left A.left_loopFree
  right_loopFree := loopFree σ A.right A.right_loopFree
  left_output := by rw [actual_output_rank, output, ← actual_output_rank, A.left_output]
  right_output := by rw [actual_output_rank, output, ← actual_output_rank, A.right_output]

def unrelabelAtom {a b : ℕ} (σ : Fin a ≃ Fin b) (p q : Fin a → ℕ) {n m : ℕ}
    (A : Atom (fun j => p (σ.symm j)) (fun j => q (σ.symm j)) n m) : Atom p q n m where
  leftEdges := A.leftEdges
  rightEdges := A.rightEdges
  left := relabel σ.symm A.left
  right := relabel σ.symm A.right
  left_valid := by
    intro i
    simpa only [incident, Equiv.symm_symm, Equiv.symm_apply_apply] using A.left_valid (σ i)
  right_valid := by
    intro i
    simpa only [incident, Equiv.symm_symm, Equiv.symm_apply_apply] using A.right_valid (σ i)
  left_loopFree := loopFree σ.symm A.left A.left_loopFree
  right_loopFree := loopFree σ.symm A.right A.right_loopFree
  left_output := by rw [actual_output_rank, inverse_output, ← actual_output_rank, A.left_output]
  right_output := by rw [actual_output_rank, inverse_output, ← actual_output_rank, A.right_output]

def pushInputs {a b : ℕ} (σ : Fin a ≃ Fin b) (p q : Fin a → ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    ∀ j, MixedInput ℂ (p (σ.symm j)) (q (σ.symm j)) := fun j => U (σ.symm j)

theorem joint_atom {a b : ℕ} (σ : Fin a ≃ Fin b) {p q : Fin a → ℕ} {n m : ℕ}
    (A : Atom p q n m) (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    jointDiagonal n m (atomMap (relabelAtom σ A) (pushInputs σ p q U)) =
      jointDiagonal n m (atomMap A U) := by
  rw [joint_atomMap, joint_atomMap,
    joint_diagram _ _ _ _ _ (relabelAtom σ A).left_valid (relabelAtom σ A).right_valid,
    joint_diagram _ _ _ _ _ A.left_valid A.right_valid,
    ← jointValue_actual, ← jointValue_actual]
  exact joint_value σ A.left A.right p q (fun i => jointDiagonal (p i) (q i) (U i))

theorem joint_inverse_atom {a b : ℕ} (σ : Fin a ≃ Fin b) (p q : Fin a → ℕ) {n m : ℕ}
    (A : Atom (fun j => p (σ.symm j)) (fun j => q (σ.symm j)) n m)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    jointDiagonal n m (atomMap (unrelabelAtom σ p q A) U) =
      jointDiagonal n m (atomMap A (pushInputs σ p q U)) := by
  rw [joint_atomMap, joint_atomMap,
    joint_diagram _ _ _ _ _ (unrelabelAtom σ p q A).left_valid (unrelabelAtom σ p q A).right_valid,
    joint_diagram _ _ _ _ _ A.left_valid A.right_valid,
    ← jointValue_actual, ← jointValue_actual]
  have h := joint_value σ (relabel σ.symm A.left) (relabel σ.symm A.right) p q
    (fun i => jointDiagonal (p i) (q i) (U i))
  rw [relabel_inverse, relabel_inverse] at h
  exact h.symm

end ProjectiveTwistorEinsteinGerms.DiagramInputRelabel
end
