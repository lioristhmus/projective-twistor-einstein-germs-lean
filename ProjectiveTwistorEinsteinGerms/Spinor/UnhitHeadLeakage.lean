module

public import ProjectiveTwistorEinsteinGerms.Spinor.IncidentLowerKernel

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.UnhitHeadLeakage

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct TensorAverageAdjoint
open FixedValenceDiagram FixedValenceAtomicMass FixedValenceShiftAtoms
open NormalizedContractionDiagram ContractionOutputDegree ContractionUpperLeakage ContractionEdgeAddition
open ActualContractionTensor ActualFirstOpening ActualPrimedReplacement BiTensorDiagonal
open BiTensorDifferentiation BiContractionSeparation BiOpeningAlgebra BiSpinSwap BiOutputTransfer
open BiTensorHomogeneous JointDiagramDerivative JointFixedCrossEdge UnhitLowerDiagram
open DiagramBlockEmbedding SelectedBlockEmbedding FixedCrossEdge AtomicMassTransfer
open scoped BigOperators

theorem eligible_update {d e : ℕ} (D : Diagram d e) (p : Fin d → ℕ) (v : Fin d) (k : ℕ) :
    eligibleInputs D (Function.update p v k) v = eligibleInputs D p v := by
  ext j
  by_cases hj : j = v
  · subst j
    simp [eligibleInputs]
  · simp only [eligibleInputs, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.update_of_ne hj]

private theorem left_nil (n : ℕ) (P : BiPoly) : leftNormalized n [] P = P := by
  apply MvPolynomial.ext
  intro d
  simp [leftNormalized_coeff, normalized, wordDerivative]

/-- The actual one-slot head on an unhit input, retaining every old
ordered contraction word and the independent other spin. -/
theorem upper_is_head {d e f : ℕ} (D : Diagram d e) (E : Diagram d f)
    (p q : Fin d → ℕ) (F : Fin d → BiPoly) (v : Fin d) (k : ℕ)
    (hv : incidentPorts D v = []) (c : SpinIndex) :
    jointValue D E (Function.update p v k) q
        (Function.update F v (leftNormalized (p v) [c] (F v))) =
      jointSelected D E p q F (headAt v c) (fun _ => []) := by
  unfold jointValue jointSelected
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg (fun H : BiPoly => (alternatingWeight s * alternatingWeight t) • H)
  apply Finset.prod_congr rfl
  intro i _
  by_cases hi : i = v
  · subst i
    have hw : incidentWord D v s = [] := by simp [incidentWord, hv]
    simp only [Function.update_self, hw, left_nil, headAt, ite_true,
      List.append_nil, List.nil_append, selectedLinear_apply]
    exact (normalized_commute (p v) (q v) [c] (incidentWord E v t) (F v)).symm
  · simp only [Function.update_of_ne hi, headAt, ite_eq_right hi,
      List.nil_append, selectedLinear_apply]

/-- Exact inverse-strip of the literal actual normalized input head.
The only contractions left are the ORIGINAL valid added-edge diagrams. -/
theorem inverse_strip_left {d e f : ℕ} (D : Diagram d e) (E : Diagram d f)
    (p q : Fin d → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin d)
    (k N : ℕ) (hp : p v = k + 1) (hv : incidentPorts D v = []) (hD : Admissible D p) :
    -((N : ℂ))⁻¹ • stripLeft N
        (fun c => jointSelected D E p q (fun i => jointDiagonal (p i) (q i) (U i))
          (headAt v c) (fun _ => [])) =
      ∑ j ∈ eligibleInputs D p v,
        (-(((p j - (incidentPorts D j).length : ℕ) : ℂ)) /
          ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) •
          jointValue (addDiagram D v j) E p q (fun i => jointDiagonal (p i) (q i) (U i)) := by
  let V := replaceInputFamily p q U v k 0
  let W : MixedInput ℂ (Function.update p v k v + 1) (q v) :=
    castTensor (by rw [Function.update_self]; exact hp) rfl (U v)
  have hw : jointDiagonal (Function.update p v k v + 1) (q v) W =
      jointDiagonal (p v) (q v) (U v) := cast_joint _ rfl _
  have hr : Function.update (Function.update p v k) v (Function.update p v k v + 1) = p := by
    funext i
    by_cases hi : i = v
    · subst i
      simp only [Function.update_self, hp]
    · simp only [Function.update_of_ne hi]
  have hf : Function.update
      (fun i => jointDiagonal (Function.update p v k i) (q i) (V i)) v
        (jointDiagonal (p v) (q v) (U v)) =
      (fun i => jointDiagonal (p i) (q i) (U i)) := by
    have hz : jointDiagonal k (q v) (0 : MixedInput ℂ k (q v)) = 0 := by
      simpa only [TensorAverageAdjoint.jointLinear_apply] using
        (TensorAverageAdjoint.jointLinear k (q v)).map_zero
    rw [show (fun i => jointDiagonal (Function.update p v k i) (q i) (V i)) =
      Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v 0 by
        simpa only [V, hz] using
          joint_replaceInputFamily p q U v k (0 : MixedInput ℂ k (q v))]
    funext i
    by_cases hi : i = v
    · subst i
      simp only [Function.update_self]
    · simp only [Function.update_of_ne hi]
  have h := BiUpperLeakage.inverse_strip_joint_inputs N D E v (Function.update p v k) q V W
    (lower_valid D p v k hD hv)
  rw [hw, hr, hf, eligible_update] at h
  have hs : (fun c => jointValue D E (Function.update p v k) q
      (Function.update (fun i => jointDiagonal (Function.update p v k i) (q i) (V i)) v
        (leftNormalized (Function.update p v k v + 1) [c] (jointDiagonal (p v) (q v) (U v))))) =
      fun c => jointSelected D E p q (fun i => jointDiagonal (p i) (q i) (U i))
        (headAt v c) (fun _ => []) := by
    funext c
    have hdeg : Function.update p v k v + 1 = p v := by rw [Function.update_self, hp]
    rw [hdeg]
    have hu : Function.update
        (fun i => jointDiagonal (Function.update p v k i) (q i) (V i)) v
          (leftNormalized (p v) [c] (jointDiagonal (p v) (q v) (U v))) =
        Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
          (leftNormalized (p v) [c] (jointDiagonal (p v) (q v) (U v))) := by
      funext i
      by_cases hi : i = v
      · subst i
        simp only [Function.update_self]
      · have ht := congrFun hf i
        simpa only [Function.update_of_ne hi] using ht
    rw [hu]
    exact upper_is_head D E p q _ v k hv c
  rw [hs] at h
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_filter.mp hj).2.1]

theorem inverse_strip_right {d e f : ℕ} (D : Diagram d e) (E : Diagram d f)
    (p q : Fin d → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin d)
    (k N : ℕ) (hq : q v = k + 1) (hv : incidentPorts E v = []) (hE : Admissible E q) :
    -((N : ℂ))⁻¹ • stripRight N
        (fun c => jointSelected D E p q (fun i => jointDiagonal (p i) (q i) (U i))
          (fun _ => []) (headAt v c)) =
      ∑ j ∈ eligibleInputs E q v,
        (-(((q j - (incidentPorts E j).length : ℕ) : ℂ)) /
          ((N : ℂ) * ((N + 1 : ℕ) : ℂ))) •
          jointValue D (addDiagram E v j) p q (fun i => jointDiagonal (p i) (q i) (U i)) := by
  have h := inverse_strip_left E D q p (fun i => TensorRightLowerNorm.swap (p i) (q i) (U i))
    v k N hq hv hE
  simp only [← flip_joint] at h
  have hf := congrArg BiSpinSwap.flip h
  simpa only [map_smul, map_sum, flip_stripLeft, flip_jointSelected, flip_jointValue,
    flip_involutive] using hf

def leftCoefficient {d : ℕ} {p q : Fin d → ℕ} {n m : ℕ}
    (A : Atom p q (n + 2) m) (j : Fin d) : ℂ :=
  -(((p j - (incidentPorts A.left j).length : ℕ) : ℂ)) /
    (((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ))

def rightCoefficient {d : ℕ} {p q : Fin d → ℕ} {n m : ℕ}
    (A : Atom p q n (m + 2)) (j : Fin d) : ℂ :=
  -(((q j - (incidentPorts A.right j).length : ℕ) : ℂ)) /
    (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ))

def leftRepresentation {d : ℕ} {p q : Fin d → ℕ} {n m : ℕ}
    (A : Atom p q (n + 2) m) (v : Fin d) (hv : incidentPorts A.left v = [])
    (hp : 0 < p v) : Atom p q n m →₀ ℂ :=
  ∑ j ∈ (eligibleInputs A.left p v).attach, Finsupp.single
    (crossLeft A v j.val (Finset.mem_filter.mp j.property).2.1
      (by simpa only [hv, List.length_nil] using hp) (Finset.mem_filter.mp j.property).2.2)
    (leftCoefficient A j.val)

def rightRepresentation {d : ℕ} {p q : Fin d → ℕ} {n m : ℕ}
    (A : Atom p q n (m + 2)) (v : Fin d) (hv : incidentPorts A.right v = [])
    (hq : 0 < q v) : Atom p q n m →₀ ℂ :=
  ∑ j ∈ (eligibleInputs A.right q v).attach, Finsupp.single
    (crossRight A v j.val (Finset.mem_filter.mp j.property).2.1
      (by simpa only [hv, List.length_nil] using hq) (Finset.mem_filter.mp j.property).2.2)
    (rightCoefficient A j.val)

theorem left_coefficient_mass {d : ℕ} {p q : Fin d → ℕ} {n m : ℕ}
    (A : Atom p q (n + 2) m) (v : Fin d) (k : ℕ) (hp : p v = k + 1)
    (hv : incidentPorts A.left v = []) :
    (∑ j ∈ eligibleInputs A.left p v, ‖leftCoefficient A j‖) ≤ 1 / ((n + 2 : ℕ) : ℝ) := by
  have hN : outputDegree A.left (Function.update p v k) = n + 1 := by
    rw [← actual_output_rank]
    exact (lowerLeftAtom A v k hp hv).left_output
  have h := ContractionUpperLeakage.coefficient_mass A.left (Function.update p v k) v (by rw [hN]; omega)
  rw [hN, eligible_update] at h
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro j hj
  simp only [leftCoefficient, Function.update_of_ne (Finset.mem_filter.mp hj).2.1]

theorem right_coefficient_mass {d : ℕ} {p q : Fin d → ℕ} {n m : ℕ}
    (A : Atom p q n (m + 2)) (v : Fin d) (k : ℕ) (hq : q v = k + 1)
    (hv : incidentPorts A.right v = []) :
    (∑ j ∈ eligibleInputs A.right q v, ‖rightCoefficient A j‖) ≤ 1 / ((m + 2 : ℕ) : ℝ) := by
  have hN : outputDegree A.right (Function.update q v k) = m + 1 := by
    rw [← actual_output_rank]
    exact (lowerRightAtom A v k hq hv).right_output
  have h := ContractionUpperLeakage.coefficient_mass A.right (Function.update q v k) v (by rw [hN]; omega)
  rw [hN, eligible_update] at h
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr rfl
  intro j hj
  simp only [rightCoefficient, Function.update_of_ne (Finset.mem_filter.mp hj).2.1]

theorem leftRepresentation_mass_le {d : ℕ} {p q : Fin d → ℕ} {n m : ℕ}
    (A : Atom p q (n + 2) m) (v : Fin d) (k : ℕ) (hp : p v = k + 1)
    (hv : incidentPorts A.left v = []) :
    FiniteAtomicMass.coefficientMass (leftRepresentation A v hv (by omega)) ≤ 1 / ((n + 2 : ℕ) : ℝ) := by
  classical
  calc
    _ ≤ ∑ j ∈ (eligibleInputs A.left p v).attach, ‖leftCoefficient A j.val‖ :=
      (coefficientMass_sum_le _ _).trans_eq (by simp only [coefficientMass_single])
    _ = _ := Finset.sum_attach (eligibleInputs A.left p v) (fun j => ‖leftCoefficient A j‖)
    _ ≤ _ := left_coefficient_mass A v k hp hv

theorem rightRepresentation_mass_le {d : ℕ} {p q : Fin d → ℕ} {n m : ℕ}
    (A : Atom p q n (m + 2)) (v : Fin d) (k : ℕ) (hq : q v = k + 1)
    (hv : incidentPorts A.right v = []) :
    FiniteAtomicMass.coefficientMass (rightRepresentation A v hv (by omega)) ≤ 1 / ((m + 2 : ℕ) : ℝ) := by
  classical
  calc
    _ ≤ ∑ j ∈ (eligibleInputs A.right q v).attach, ‖rightCoefficient A j.val‖ :=
      (coefficientMass_sum_le _ _).trans_eq (by simp only [coefficientMass_single])
    _ = _ := Finset.sum_attach (eligibleInputs A.right q v) (fun j => ‖rightCoefficient A j‖)
    _ ≤ _ := right_coefficient_mass A v k hq hv

theorem leftRepresentation_eval {d : ℕ} {p q : Fin d → ℕ} {n m : ℕ}
    (A : Atom p q (n + 2) m) (v : Fin d) (k : ℕ) (hp : p v = k + 1)
    (hv : incidentPorts A.left v = []) (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    jointDiagonal n m (FixedValenceDiagram.synthesis p q n m
      (leftRepresentation A v hv (by omega)) U) =
      -(((n + 1 : ℕ) : ℂ))⁻¹ • stripLeft (n + 1)
        (fun c => jointSelected A.left A.right p q
          (fun i => jointDiagonal (p i) (q i) (U i)) (headAt v c) (fun _ => [])) := by
  unfold leftRepresentation
  simp only [map_sum, synthesis_single, sum_apply, smul_apply]
  rw [joint_finset_sum, inverse_strip_left A.left A.right p q U v k (n + 1) hp hv A.left_valid]
  conv_rhs => rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro j _
  rw [joint_smul]
  apply congrArg (fun H : BiPoly => leftCoefficient A j.val • H)
  rw [joint_atomMap]
  rw [ActualDiagramMultilinear.joint_diagram_value]
  · rfl
  · exact (crossLeft A v j.val (Finset.mem_filter.mp j.property).2.1
      (by simpa only [hv, List.length_nil] using (show 0 < p v by omega))
      (Finset.mem_filter.mp j.property).2.2).left_valid
  · exact A.right_valid

theorem rightRepresentation_eval {d : ℕ} {p q : Fin d → ℕ} {n m : ℕ}
    (A : Atom p q n (m + 2)) (v : Fin d) (k : ℕ) (hq : q v = k + 1)
    (hv : incidentPorts A.right v = []) (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    jointDiagonal n m (FixedValenceDiagram.synthesis p q n m
      (rightRepresentation A v hv (by omega)) U) =
      -(((m + 1 : ℕ) : ℂ))⁻¹ • stripRight (m + 1)
        (fun c => jointSelected A.left A.right p q
          (fun i => jointDiagonal (p i) (q i) (U i)) (fun _ => []) (headAt v c)) := by
  unfold rightRepresentation
  simp only [map_sum, synthesis_single, sum_apply, smul_apply]
  rw [joint_finset_sum, inverse_strip_right A.left A.right p q U v k (m + 1) hq hv A.right_valid]
  conv_rhs => rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro j _
  rw [joint_smul]
  apply congrArg (fun H : BiPoly => rightCoefficient A j.val • H)
  rw [joint_atomMap]
  rw [ActualDiagramMultilinear.joint_diagram_value]
  · rfl
  · exact A.left_valid
  · exact (crossRight A v j.val (Finset.mem_filter.mp j.property).2.1
      (by simpa only [hv, List.length_nil] using (show 0 < q v by omega))
      (Finset.mem_filter.mp j.property).2.2).right_valid

end ProjectiveTwistorEinsteinGerms.UnhitHeadLeakage
end
