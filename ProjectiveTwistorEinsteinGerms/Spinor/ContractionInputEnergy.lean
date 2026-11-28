module

public import ProjectiveTwistorEinsteinGerms.Spinor.TensorSelectionEnergy
public import Mathlib.Data.List.OfFn
public import Mathlib.Data.List.Nodup

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ContractionInputEnergy

open FixedTangent Spinor NormalizedContractionDiagram ActualContractionTensor
open TensorSlotDiagonal ActualTensorSlotDiagonal FullTensorHermitianNorm
open ContractionKernelNorm TensorSelectionEnergy
open scoped BigOperators

abbrev LocalLabels {a e : ℕ} (D : Diagram a e) (v : Fin a) :=
  Fin (incidentPorts D v).length → SpinIndex

def portIndex {a e : ℕ} (D : Diagram a e) : (Σ v : Fin a, Fin (incidentPorts D v).length) → Port e :=
  fun x => (incidentPorts D x.1).get x.2

theorem owner_portIndex {a e : ℕ} (D : Diagram a e) (v : Fin a)
    (i : Fin (incidentPorts D v).length) : D.owner (portIndex D ⟨v, i⟩) = v :=
  (incidentPorts_mem D v _).mp (List.get_mem (incidentPorts D v) i)

/-- Every specified port occurs exactly once, at its original owner and
its original place in the incident word. No loop-free assumption is used. -/
theorem portIndex_bijective {a e : ℕ} (D : Diagram a e) : Function.Bijective (portIndex D) := by
  constructor
  · rintro ⟨v, i⟩ ⟨w, j⟩ h
    have hv := owner_portIndex D v i
    have hw := owner_portIndex D w j
    have hvw : v = w := hv.symm.trans ((congrArg D.owner h).trans hw)
    subst w
    have hij : i = j := (incidentPorts_nodup D v).get_inj_iff.mp h
    subst j
    rfl
  · intro t
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp ((incidentPorts_mem D (D.owner t) t).mpr rfl)
    exact ⟨⟨D.owner t, i⟩, hi⟩

def portEquiv {a e : ℕ} (D : Diagram a e) : (Σ v : Fin a, Fin (incidentPorts D v).length) ≃ Port e :=
  Equiv.ofBijective (portIndex D) (portIndex_bijective D)

def assignmentParts {a e : ℕ} (D : Diagram a e) : Assignment e ≃ (∀ v : Fin a, LocalLabels D v) where
  toFun s v i := s (portEquiv D ⟨v, i⟩)
  invFun r t := (fun z : Σ v : Fin a, Fin (incidentPorts D v).length => r z.1 z.2)
    ((portEquiv D).symm t)
  left_inv s := by
    funext t
    change s (portEquiv D ((portEquiv D).symm t)) = s t
    rw [(portEquiv D).apply_symm_apply]
  right_inv r := by
    funext v i
    change (fun z : Σ v : Fin a, Fin (incidentPorts D v).length => r z.1 z.2)
      ((portEquiv D).symm (portEquiv D ⟨v, i⟩)) = r v i
    rw [(portEquiv D).symm_apply_apply]

theorem assignmentParts_apply {a e : ℕ} (D : Diagram a e) (s : Assignment e) (v : Fin a)
    (i : Fin (incidentPorts D v).length) :
    assignmentParts D s v i = s ((incidentPorts D v).get i) := rfl

theorem incidentWord_parts {a e : ℕ} (D : Diagram a e) (s : Assignment e) (v : Fin a) :
    incidentWord D v s = List.ofFn (assignmentParts D s v) := by
  change (incidentPorts D v).map s = List.ofFn (fun i => s ((incidentPorts D v).get i))
  exact (List.ofFn_getElem_eq_map (incidentPorts D v) s).symm

theorem sum_assignment_product {a e : ℕ} (D : Diagram a e) (F : ∀ v : Fin a, LocalLabels D v → ℝ) :
    (∑ s : Assignment e, ∏ v : Fin a, F v (assignmentParts D s v)) =
      ∏ v : Fin a, ∑ r : LocalLabels D v, F v r := by
  calc
    _ = ∑ r : ∀ v : Fin a, LocalLabels D v, ∏ v : Fin a, F v (r v) :=
      Fintype.sum_bijective (assignmentParts D) (assignmentParts D).bijective _ _ (fun _ => rfl)
    _ = _ := sum_pi_product F

theorem sum_two_assignment_product {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (F : ∀ v : Fin a, LocalLabels D v → LocalLabels E v → ℝ) :
    (∑ s : Assignment e, ∑ t : Assignment f,
      ∏ v : Fin a, F v (assignmentParts D s v) (assignmentParts E t v)) =
      ∏ v : Fin a, ∑ r : LocalLabels D v, ∑ z : LocalLabels E v, F v r z := by
  calc
    _ = ∑ s : Assignment e, ∏ v : Fin a,
        ∑ z : LocalLabels E v, F v (assignmentParts D s v) z := by
      apply Finset.sum_congr rfl
      intro s _
      exact sum_assignment_product E (fun v z => F v (assignmentParts D s v) z)
    _ = _ := sum_assignment_product D (fun v r => ∑ z : LocalLabels E v, F v r z)

theorem fullNorm_castTensor {n m n' m' : ℕ} (hn : n = n') (hm : m = m')
    (U : MixedInput ℂ n m) : fullNorm n' m' (castTensor hn hm U) = fullNorm n m U := by
  cases hn
  cases hm
  rfl

def selectedEnergy {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ v, MixedInput ℂ (p v) (q v)) (v : Fin a)
    (r : LocalLabels D v) (z : LocalLabels E v) : ℝ :=
  fullNorm (remainingSlots (p v) (List.ofFn r)) (remainingSlots (q v) (List.ofFn z))
    (selectedLeft (p v) (remainingSlots (q v) (List.ofFn z)) (List.ofFn r)
      (selectedRight (p v) (q v) (List.ofFn z) (U v))) ^ 2

theorem selectedInput_norm_sq {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ v, MixedInput ℂ (p v) (q v))
    (s : Assignment e) (t : Assignment f) (v : Fin a) :
    fullNorm (residual D p v) (residual E q v) (selectedInput D E p q U s t v) ^ 2 =
      selectedEnergy D E p q U v (assignmentParts D s v) (assignmentParts E t v) := by
  unfold selectedInput
  rw [fullNorm_castTensor, incidentWord_parts, incidentWord_parts]
  rfl

/-- The exact energy identity for the ORIGINAL diagram inputs: every
contracted label occurs once, and every ordered free input component is
retained. This is valid for all admissible diagrams including self-loops. -/
theorem source_input_energy {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ v, MixedInput ℂ (p v) (q v))
    (hD : Admissible D p) (hE : Admissible E q) :
    (∑ s : Assignment e, ∑ t : Assignment f,
      ∏ v : Fin a, fullNorm (residual D p v) (residual E q v) (selectedInput D E p q U s t v) ^ 2) =
      ∏ v : Fin a, fullNorm (p v) (q v) (U v) ^ 2 := by
  calc
    _ = ∏ v : Fin a, ∑ r : LocalLabels D v, ∑ z : LocalLabels E v, selectedEnergy D E p q U v r z := by
      simp_rw [selectedInput_norm_sq]
      exact sum_two_assignment_product D E (selectedEnergy D E p q U)
    _ = _ := by
      apply Finset.prod_congr rfl
      intro v _
      exact both_words_energy (incidentPorts D v).length (incidentPorts E v).length
        (p v) (q v) (U v) (hD v) (hE v)

end ProjectiveTwistorEinsteinGerms.ContractionInputEnergy
end
