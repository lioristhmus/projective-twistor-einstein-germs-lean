module

public import ProjectiveTwistorEinsteinGerms.Spinor.AtomicMassTransfer
public import ProjectiveTwistorEinsteinGerms.Spinor.ActualUpperLeakage

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FixedValenceShiftAtoms

open FixedTangent Spinor FiniteTensorProduct FixedValenceDiagram FixedValenceAtomicMass
open NormalizedContractionDiagram ActualContractionTensor ActualUpperShift ActualUpperLeakage
open ActualFirstOpening ContractionEdgeAddition ContractionUpperLeakage BiTensorDiagonal
open BiOpeningAlgebra BiOutputTransfer BiSpinSwap TensorAverageAdjoint AtomicMassTransfer
open scoped BigOperators

theorem cast_joint {n m k l : ℕ} (hn : n = k) (hm : m = l) (U : MixedInput ℂ n m) :
    jointDiagonal k l (castTensor hn hm U) = jointDiagonal n m U := by
  cases hn
  cases hm
  rfl

theorem joint_atomMap {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n m)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    jointDiagonal n m (atomMap A U) =
      jointDiagonal (rankSum (residual A.left p) (List.finRange a))
        (rankSum (residual A.right q) (List.finRange a)) (diagram A.left A.right p q U) := by
  rw [atomMap_apply]
  exact cast_joint A.left_output A.right_output _

/-- Same original graphs, port ordering and normalized coefficients. -/
def raiseLeft {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n m) (v : Fin a) :
    Atom (Function.update p v (p v + 1)) q (n + 1) m where
  leftEdges := A.leftEdges
  rightEdges := A.rightEdges
  left := A.left
  right := A.right
  left_valid := NormalizedUpperShift.admissible_raise A.left p v A.left_valid
  right_valid := A.right_valid
  left_loopFree := A.left_loopFree
  right_loopFree := A.right_loopFree
  left_output := by rw [raised_actual_output_rank A.left p v A.left_valid, A.left_output]
  right_output := A.right_output

def raiseRight {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n m) (v : Fin a) :
    Atom p (Function.update q v (q v + 1)) n (m + 1) where
  leftEdges := A.leftEdges
  rightEdges := A.rightEdges
  left := A.left
  right := A.right
  left_valid := A.left_valid
  right_valid := NormalizedUpperShift.admissible_raise A.right q v A.right_valid
  left_loopFree := A.left_loopFree
  right_loopFree := A.right_loopFree
  left_output := A.left_output
  right_output := by rw [raised_actual_output_rank A.right q v A.right_valid, A.right_output]

theorem raiseLeft_actual {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n m)
    (v : Fin a) (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ (p v + 1) (q v)) :
    jointDiagonal (n + 1) m
      (atomMap (raiseLeft A v) (replaceInputFamily p q U v (p v + 1) W)) =
      contractLeft (fun c => jointDiagonal n m (atomMap A (upperReplacementLeft p q U v W c))) := by
  simp only [joint_atomMap]
  exact (actual_linear_shift_left A.left A.right p q U v W A.left_valid A.right_valid).symm

theorem raiseRight_actual {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n m)
    (v : Fin a) (U : ∀ i, MixedInput ℂ (p i) (q i)) (W : MixedInput ℂ (p v) (q v + 1)) :
    jointDiagonal n (m + 1)
      (atomMap (raiseRight A v) (ActualPrimedReplacement.replaceInputFamilyRight p q U v (q v + 1) W)) =
      contractRight (fun c => jointDiagonal n m (atomMap A (upperReplacementRight p q U v W c))) := by
  simp only [joint_atomMap]
  exact (actual_linear_shift_right A.left A.right p q U v W A.left_valid A.right_valid).symm

theorem loopFree_add {a e : ℕ} (D : Diagram a e) (v j : Fin a)
    (hD : LoopFree D) (hj : j ≠ v) : LoopFree (addDiagram D v j) := by
  intro k
  refine Fin.cases ?_ (fun k => ?_) k
  · simpa [addDiagram, addedOwner] using hj.symm
  · simpa [addDiagram, addedOwner] using hD k

/-- Added edge retains all old ports, joins different inputs, and has
exactly the original new output valence. No auxiliary edge cap is imposed. -/
def addedLeft {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n m) (v : Fin a)
    (j : {j // j ∈ eligibleInputs A.left p v}) :
    Atom (Function.update p v (p v + 1)) q (n - 1) m where
  leftEdges := A.leftEdges + 1
  rightEdges := A.rightEdges
  left := addDiagram A.left v j.val
  right := A.right
  left_valid := eligible_admissible A.left p v j.val A.left_valid j.property
  right_valid := A.right_valid
  left_loopFree := loopFree_add A.left v j.val A.left_loopFree (Finset.mem_filter.mp j.property).2.1
  right_loopFree := A.right_loopFree
  left_output := by
    have h := actual_added_output_rank A.left p v j.val A.left_valid j.property
    rw [A.left_output] at h
    omega
  right_output := A.right_output

def addedRight {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n m) (v : Fin a)
    (j : {j // j ∈ eligibleInputs A.right q v}) :
    Atom p (Function.update q v (q v + 1)) n (m - 1) where
  leftEdges := A.leftEdges
  rightEdges := A.rightEdges + 1
  left := A.left
  right := addDiagram A.right v j.val
  left_valid := A.left_valid
  right_valid := eligible_admissible A.right q v j.val A.right_valid j.property
  left_loopFree := A.left_loopFree
  right_loopFree := loopFree_add A.right v j.val A.right_loopFree (Finset.mem_filter.mp j.property).2.1
  left_output := A.left_output
  right_output := by
    have h := actual_added_output_rank A.right q v j.val A.right_valid j.property
    rw [A.right_output] at h
    omega

def leftCoefficient {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n m) (j : Fin a) : ℂ :=
  -(((p j - (incidentPorts A.left j).length : ℕ) : ℂ)) / ((n : ℂ) * ((n + 1 : ℕ) : ℂ))

def rightCoefficient {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n m) (j : Fin a) : ℂ :=
  -(((q j - (incidentPorts A.right j).length : ℕ) : ℂ)) / ((m : ℂ) * ((m + 1 : ℕ) : ℂ))

def leftRepresentation {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n m) (v : Fin a) :
    Atom (Function.update p v (p v + 1)) q (n - 1) m →₀ ℂ :=
  ∑ j ∈ (eligibleInputs A.left p v).attach, Finsupp.single (addedLeft A v j) (leftCoefficient A j.val)

def rightRepresentation {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n m) (v : Fin a) :
    Atom p (Function.update q v (q v + 1)) n (m - 1) →₀ ℂ :=
  ∑ j ∈ (eligibleInputs A.right q v).attach, Finsupp.single (addedRight A v j) (rightCoefficient A j.val)

def leftLeakage {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n m) (v : Fin a) :
    diagramSpan (Function.update p v (p v + 1)) q (n - 1) m :=
  spanSynthesis atomMap (leftRepresentation A v)

def rightLeakage {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ} (A : Atom p q n m) (v : Fin a) :
    diagramSpan p (Function.update q v (q v + 1)) n (m - 1) :=
  spanSynthesis atomMap (rightRepresentation A v)

theorem leftRepresentation_mass_le {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (A : Atom p q n m) (v : Fin a) (hn : 0 < n) :
    FiniteAtomicMass.coefficientMass (leftRepresentation A v) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
  classical
  calc
    _ ≤ ∑ j ∈ (eligibleInputs A.left p v).attach, ‖leftCoefficient A j.val‖ := by
      exact (coefficientMass_sum_le _ _).trans_eq (by simp only [coefficientMass_single])
    _ = ∑ j ∈ eligibleInputs A.left p v, ‖leftCoefficient A j‖ := Finset.sum_attach (eligibleInputs A.left p v) (fun j => ‖leftCoefficient A j‖)
    _ ≤ _ := by
      have h := actual_coefficient_mass A.left p v (by rw [A.left_output]; exact hn)
      simpa only [A.left_output, leftCoefficient] using h

theorem rightRepresentation_mass_le {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (A : Atom p q n m) (v : Fin a) (hm : 0 < m) :
    FiniteAtomicMass.coefficientMass (rightRepresentation A v) ≤ 1 / ((m + 1 : ℕ) : ℝ) := by
  classical
  calc
    _ ≤ ∑ j ∈ (eligibleInputs A.right q v).attach, ‖rightCoefficient A j.val‖ := by
      exact (coefficientMass_sum_le _ _).trans_eq (by simp only [coefficientMass_single])
    _ = ∑ j ∈ eligibleInputs A.right q v, ‖rightCoefficient A j‖ := Finset.sum_attach (eligibleInputs A.right q v) (fun j => ‖rightCoefficient A j‖)
    _ ≤ _ := by
      have h := actual_coefficient_mass A.right q v (by rw [A.right_output]; exact hm)
      simpa only [A.right_output, rightCoefficient] using h

theorem leftLeakage_mass_le {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (A : Atom p q n m) (v : Fin a) (hn : 0 < n) :
    atomicMass (leftLeakage A v) ≤ 1 / ((n + 1 : ℕ) : ℝ) :=
  (atomicMass_le_representation (leftLeakage A v) (leftRepresentation A v) rfl).trans
    (leftRepresentation_mass_le A v hn)

theorem rightLeakage_mass_le {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (A : Atom p q n m) (v : Fin a) (hm : 0 < m) :
    atomicMass (rightLeakage A v) ≤ 1 / ((m + 1 : ℕ) : ℝ) :=
  (atomicMass_le_representation (rightLeakage A v) (rightRepresentation A v) rfl).trans
    (rightRepresentation_mass_le A v hm)

theorem joint_finset_sum {α : Type*} (n m : ℕ) (s : Finset α) (F : α → MixedInput ℂ n m) :
    jointDiagonal n m (∑ i ∈ s, F i) = ∑ i ∈ s, jointDiagonal n m (F i) := by
  simpa only [jointLinear_apply] using map_sum (jointLinear n m) F s

theorem leftLeakage_joint_expansion {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (A : Atom p q n m) (v : Fin a)
    (V : ∀ i, MixedInput ℂ (Function.update p v (p v + 1) i) (q i)) :
    jointDiagonal (n - 1) m ((leftLeakage A v).val V) =
      ∑ j ∈ (eligibleInputs A.left p v).attach, leftCoefficient A j.val •
        jointDiagonal
          (rankSum (residual (addDiagram A.left v j.val) (Function.update p v (p v + 1))) (List.finRange a))
          (rankSum (residual A.right q) (List.finRange a))
          (diagram (addDiagram A.left v j.val) A.right (Function.update p v (p v + 1)) q V) := by
  change jointDiagonal (n - 1) m
    (FixedValenceDiagram.synthesis _ _ _ _ (leftRepresentation A v) V) = _
  unfold leftRepresentation
  simp only [map_sum, synthesis_single, sum_apply, smul_apply]
  rw [joint_finset_sum]
  simp only [joint_smul, joint_atomMap, addedLeft]

theorem rightLeakage_joint_expansion {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (A : Atom p q n m) (v : Fin a)
    (V : ∀ i, MixedInput ℂ (p i) (Function.update q v (q v + 1) i)) :
    jointDiagonal n (m - 1) ((rightLeakage A v).val V) =
      ∑ j ∈ (eligibleInputs A.right q v).attach, rightCoefficient A j.val •
        jointDiagonal (rankSum (residual A.left p) (List.finRange a))
          (rankSum (residual (addDiagram A.right v j.val) (Function.update q v (q v + 1))) (List.finRange a))
          (diagram A.left (addDiagram A.right v j.val) p (Function.update q v (q v + 1)) V) := by
  change jointDiagonal n (m - 1)
    (FixedValenceDiagram.synthesis _ _ _ _ (rightRepresentation A v) V) = _
  unfold rightRepresentation
  simp only [map_sum, synthesis_single, sum_apply, smul_apply]
  rw [joint_finset_sum]
  simp only [joint_smul, joint_atomMap, addedRight]

/-- The bounded atom representation IS the original unprimed upper
leakage, including its orientation sign and exact old output rank. -/
theorem leftLeakage_actual {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (A : Atom p q n m) (v : Fin a) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (W : MixedInput ℂ (p v + 1) (q v)) (hn : 0 < n) :
    jointDiagonal (n - 1) m
      ((leftLeakage A v).val (replaceInputFamily p q U v (p v + 1) W)) =
      stripLeft n (transferLeft n
        (fun c => jointDiagonal n m (atomMap A (upperReplacementLeft p q U v W c)))) := by
  rw [leftLeakage_joint_expansion]
  simp only [joint_atomMap]
  rcases A with ⟨e, f, D, E, hD, hE, lD, lE, hN, hM⟩
  cases hN
  cases hM
  have h := (actual_upper_leakage_left D E p q U v W hD hE hn).symm
  rw [← Finset.sum_attach] at h
  simpa only [leftCoefficient] using h

theorem rightLeakage_actual {a : ℕ} {p q : Fin a → ℕ} {n m : ℕ}
    (A : Atom p q n m) (v : Fin a) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (W : MixedInput ℂ (p v) (q v + 1)) (hm : 0 < m) :
    jointDiagonal n (m - 1)
      ((rightLeakage A v).val
        (ActualPrimedReplacement.replaceInputFamilyRight p q U v (q v + 1) W)) =
      stripRight m (transferRight m
        (fun c => jointDiagonal n m (atomMap A (upperReplacementRight p q U v W c)))) := by
  rw [rightLeakage_joint_expansion]
  simp only [joint_atomMap]
  rcases A with ⟨e, f, D, E, hD, hE, lD, lE, hN, hM⟩
  cases hN
  cases hM
  have h := (actual_upper_leakage_right D E p q U v W hD hE hm).symm
  rw [← Finset.sum_attach] at h
  simpa only [rightCoefficient] using h

end ProjectiveTwistorEinsteinGerms.FixedValenceShiftAtoms
end
