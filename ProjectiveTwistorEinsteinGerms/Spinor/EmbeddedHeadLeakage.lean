module

public import ProjectiveTwistorEinsteinGerms.Spinor.UnhitHeadLeakage

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.EmbeddedHeadLeakage

open FixedTangent Spinor MvPolynomial FixedValenceDiagram FixedValenceShiftAtoms
open BiTensorDiagonal BiTensorDifferentiation BiContractionSeparation BiOutputTransfer
open NormalizedContractionDiagram ActualContractionTensor ActualDiagramMultilinear
open DiagramBlockEmbedding SelectedBlockEmbedding JointDiagramDerivative FixedCrossEdge
open scoped BigOperators

theorem head_external_split (a b : ℕ) (i : Fin a) (c : SpinIndex) :
    headAt (Fin.castAdd b i) c = Fin.append (headAt i c) (fun _ : Fin b => []) := by
  funext j
  refine Fin.addCases (fun x => ?_) (fun y => ?_) j
  · simp only [headAt, Fin.append_left, castAdd_eq_iff]
  · simp only [headAt, Fin.append_right]
    split_ifs with h
    · exact (FixedCrossEdge.external_ne_inner i y h).elim
    · rfl

theorem left_head_embed {a b : ℕ} {p q : Fin b → ℕ} {K M : ℕ}
    (C : Atom p q K M) (s t : Fin a → ℕ)
    (U : ∀ j, MixedInput ℂ (degrees s p j) (degrees t q j)) (i : Fin a) (c : SpinIndex) :
    jointSelected (prepend a C.left) (prepend a C.right) (degrees s p) (degrees t q)
        (fun j => jointDiagonal (degrees s p j) (degrees t q j) (U j))
        (headAt (Fin.castAdd b i) c) (fun _ => []) =
      externalLeft s t (fun j => jointDiagonal (s j) (t j) (externalInputs s t p q U j)) i c *
        jointDiagonal K M (atomMap C (innerInputs s t p q U)) := by
  rw [joint_inputs_split, head_external_split a b i c, nil_split a b,
    jointSelected_prepend, jointSelected_nil]
  rw [joint_atomMap, joint_diagram_value C.left C.right p q C.left_valid C.right_valid]
  rfl

theorem right_head_embed {a b : ℕ} {p q : Fin b → ℕ} {K M : ℕ}
    (C : Atom p q K M) (s t : Fin a → ℕ)
    (U : ∀ j, MixedInput ℂ (degrees s p j) (degrees t q j)) (i : Fin a) (c : SpinIndex) :
    jointSelected (prepend a C.left) (prepend a C.right) (degrees s p) (degrees t q)
        (fun j => jointDiagonal (degrees s p j) (degrees t q j) (U j))
        (fun _ => []) (headAt (Fin.castAdd b i) c) =
      externalRight s t (fun j => jointDiagonal (s j) (t j) (externalInputs s t p q U j)) i c *
        jointDiagonal K M (atomMap C (innerInputs s t p q U)) := by
  rw [joint_inputs_split, head_external_split a b i c, nil_split a b,
    jointSelected_prepend, jointSelected_nil]
  rw [joint_atomMap, joint_diagram_value C.left C.right p q C.left_valid C.right_valid]
  rfl

/-- Genuine target atoms: prepend the untouched external inputs to the
same inner atom, then add one epsilon edge from the actual partner head.
The cost is the original inverse-strip cost, without any arity factor. -/
theorem left_exists {a b : ℕ} {p q : Fin b → ℕ} {K M n m : ℕ}
    (C : Atom p q K M) (s t : Fin a → ℕ) (i : Fin a) (d : ℕ) (hi : s i = d + 1)
    (hL : (∑ j, s j) + K = n + 2) (hR : (∑ j, t j) + M = m) :
    ∃ R : Atom (degrees s p) (degrees t q) n m →₀ ℂ,
      FiniteAtomicMass.coefficientMass R ≤ 1 / ((n + 2 : ℕ) : ℝ) ∧
        ∀ U : ∀ j, MixedInput ℂ (degrees s p j) (degrees t q j),
          AtomicCrossEdgeMass.observation s t p q n m U (FiniteAtomicMass.synthesis atomMap R) =
            -((n + 1 : ℕ) : ℂ)⁻¹ • stripLeft (n + 1)
              (fun c => externalLeft s t
                (fun j => jointDiagonal (s j) (t j) (externalInputs s t p q U j)) i c *
                jointDiagonal K M (atomMap C (innerInputs s t p q U))) := by
  let A : Atom (degrees s p) (degrees t q) (n + 2) m :=
    AtomicOutputTransport.castAtom hL hR (embedAtom C s t)
  have hv : incidentPorts A.left (Fin.castAdd b i) = [] := by
    change incidentPorts (prepend a C.left) (Fin.castAdd b i) = []
    exact incident_external C.left i
  have hp : degrees s p (Fin.castAdd b i) = d + 1 := (degrees_external s p i).trans hi
  let R := UnhitHeadLeakage.leftRepresentation A (Fin.castAdd b i) hv (by omega)
  refine ⟨R, UnhitHeadLeakage.leftRepresentation_mass_le A (Fin.castAdd b i) d hp hv, ?_⟩
  intro U
  change jointDiagonal n m (FixedValenceDiagram.synthesis _ _ n m R U) = _
  have h := UnhitHeadLeakage.leftRepresentation_eval A (Fin.castAdd b i) d hp hv U
  have hf : (fun c => jointSelected A.left A.right (degrees s p) (degrees t q)
      (fun j => jointDiagonal (degrees s p j) (degrees t q j) (U j))
        (headAt (Fin.castAdd b i) c) (fun _ => [])) =
      fun c => externalLeft s t
        (fun j => jointDiagonal (s j) (t j) (externalInputs s t p q U j)) i c *
          jointDiagonal K M (atomMap C (innerInputs s t p q U)) := by
    funext c
    exact left_head_embed C s t U i c
  rw [hf] at h
  exact h

theorem right_exists {a b : ℕ} {p q : Fin b → ℕ} {K M n m : ℕ}
    (C : Atom p q K M) (s t : Fin a → ℕ) (i : Fin a) (d : ℕ) (hi : t i = d + 1)
    (hL : (∑ j, s j) + K = n) (hR : (∑ j, t j) + M = m + 2) :
    ∃ R : Atom (degrees s p) (degrees t q) n m →₀ ℂ,
      FiniteAtomicMass.coefficientMass R ≤ 1 / ((m + 2 : ℕ) : ℝ) ∧
        ∀ U : ∀ j, MixedInput ℂ (degrees s p j) (degrees t q j),
          AtomicCrossEdgeMass.observation s t p q n m U (FiniteAtomicMass.synthesis atomMap R) =
            -((m + 1 : ℕ) : ℂ)⁻¹ • stripRight (m + 1)
              (fun c => externalRight s t
                (fun j => jointDiagonal (s j) (t j) (externalInputs s t p q U j)) i c *
                jointDiagonal K M (atomMap C (innerInputs s t p q U))) := by
  let A : Atom (degrees s p) (degrees t q) n (m + 2) :=
    AtomicOutputTransport.castAtom hL hR (embedAtom C s t)
  have hv : incidentPorts A.right (Fin.castAdd b i) = [] := by
    change incidentPorts (prepend a C.right) (Fin.castAdd b i) = []
    exact incident_external C.right i
  have hp : degrees t q (Fin.castAdd b i) = d + 1 := (degrees_external t q i).trans hi
  let R := UnhitHeadLeakage.rightRepresentation A (Fin.castAdd b i) hv (by omega)
  refine ⟨R, UnhitHeadLeakage.rightRepresentation_mass_le A (Fin.castAdd b i) d hp hv, ?_⟩
  intro U
  change jointDiagonal n m (FixedValenceDiagram.synthesis _ _ n m R U) = _
  have h := UnhitHeadLeakage.rightRepresentation_eval A (Fin.castAdd b i) d hp hv U
  have hf : (fun c => jointSelected A.left A.right (degrees s p) (degrees t q)
      (fun j => jointDiagonal (degrees s p j) (degrees t q j) (U j))
        (fun _ => []) (headAt (Fin.castAdd b i) c)) =
      fun c => externalRight s t
        (fun j => jointDiagonal (s j) (t j) (externalInputs s t p q U j)) i c *
          jointDiagonal K M (atomMap C (innerInputs s t p q U)) := by
    funext c
    exact right_head_embed C s t U i c
  rw [hf] at h
  exact h

end ProjectiveTwistorEinsteinGerms.EmbeddedHeadLeakage
end
