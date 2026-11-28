module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiUpperLeakage
public import ProjectiveTwistorEinsteinGerms.Spinor.ActualUpperShift

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualUpperLeakage

open FixedTangent Spinor MvPolynomial BiTensorDiagonal BiTensorDifferentiation FiniteTensorProduct
open NormalizedContractionDiagram ActualContractionTensor BiContractionSeparation
open ActualFirstOpening ActualPrimedReplacement ActualUpperShift BiOutputTransfer
open ContractionEdgeAddition ContractionUpperLeakage BiUpperLeakage
open scoped BigOperators

theorem added_value_actual_left {n e f : ℕ} (D : Diagram n e) (E : Diagram n f)
    (p q : Fin n → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) (v j : Fin n)
    (W : MixedInput ℂ (p v + 1) (q v)) (hD : Admissible D p) (hE : Admissible E q)
    (hj : j ∈ eligibleInputs D p v) :
    jointValue (addDiagram D v j) E (Function.update p v (p v + 1)) q
      (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v (jointDiagonal (p v + 1) (q v) W)) =
      jointDiagonal (rankSum (residual (addDiagram D v j) (Function.update p v (p v + 1))) (List.finRange n))
        (rankSum (residual E q) (List.finRange n))
        (diagram (addDiagram D v j) E (Function.update p v (p v + 1)) q
          (replaceInputFamily p q U v (p v + 1) W)) := by
  rw [joint_diagram (addDiagram D v j) E (Function.update p v (p v + 1)) q
    (replaceInputFamily p q U v (p v + 1) W) (eligible_admissible D p v j hD hj) hE,
    ← jointValue_actual, joint_replaceInputFamily]

theorem added_value_actual_right {n e f : ℕ} (D : Diagram n e) (E : Diagram n f)
    (p q : Fin n → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) (v j : Fin n)
    (W : MixedInput ℂ (p v) (q v + 1)) (hD : Admissible D p) (hE : Admissible E q)
    (hj : j ∈ eligibleInputs E q v) :
    jointValue D (addDiagram E v j) p (Function.update q v (q v + 1))
      (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v (jointDiagonal (p v) (q v + 1) W)) =
      jointDiagonal (rankSum (residual D p) (List.finRange n))
        (rankSum (residual (addDiagram E v j) (Function.update q v (q v + 1))) (List.finRange n))
        (diagram D (addDiagram E v j) p (Function.update q v (q v + 1))
          (replaceInputFamilyRight p q U v (q v + 1) W)) := by
  rw [joint_diagram D (addDiagram E v j) p (Function.update q v (q v + 1))
    (replaceInputFamilyRight p q U v (q v + 1) W) hD (eligible_admissible E q v j hE hj),
    ← jointValue_actual, joint_replaceInputFamilyRight]

/-- Original old-upper leakage, on ORIGINAL actual mixed outputs in the
UNPRIMED factor. N is the SAME actual free-output rank and N>0 is retained. -/
theorem actual_upper_leakage_left {n e f : ℕ} (D : Diagram n e) (E : Diagram n f)
    (p q : Fin n → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin n)
    (W : MixedInput ℂ (p v + 1) (q v)) (hD : Admissible D p) (hE : Admissible E q)
    (hN : 0 < rankSum (residual D p) (List.finRange n)) :
    let N := rankSum (residual D p) (List.finRange n)
    let M := rankSum (residual E q) (List.finRange n)
    stripLeft N (transferLeft N (fun c => jointDiagonal N M
      (diagram D E p q (upperReplacementLeft p q U v W c)))) =
      ∑ j ∈ eligibleInputs D p v,
        (-(((p j - (incidentPorts D j).length : ℕ) : ℂ)) /
          ((N : ℂ) * (((N + 1 : ℕ) : ℂ)))) •
          jointDiagonal (rankSum (residual (addDiagram D v j) (Function.update p v (p v + 1))) (List.finRange n)) M
            (diagram (addDiagram D v j) E (Function.update p v (p v + 1)) q
              (replaceInputFamily p q U v (p v + 1) W)) := by
  dsimp only
  have h := inverse_strip_joint_inputs (rankSum (residual D p) (List.finRange n)) D E v p q U W hD
  have hx : (fun c => jointValue D E p q
      (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
        (leftNormalized (p v + 1) [c] (jointDiagonal (p v + 1) (q v) W)))) =
      (fun c => jointDiagonal (rankSum (residual D p) (List.finRange n))
        (rankSum (residual E q) (List.finRange n)) (diagram D E p q (upperReplacementLeft p q U v W c))) := by
    funext c
    rw [joint_diagram D E p q (upperReplacementLeft p q U v W c) hD hE,
      ← jointValue_actual, joint_upperReplacementLeft]
  rw [hx] at h
  rw [stripLeft_transfer _ _ hN]
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro j hj
  apply congrArg (fun P : BiPoly =>
    (-(((p j - (incidentPorts D j).length : ℕ) : ℂ)) /
      (((rankSum (residual D p) (List.finRange n) : ℕ) : ℂ) *
        (((rankSum (residual D p) (List.finRange n) + 1 : ℕ) : ℂ)))) • P)
  exact added_value_actual_left D E p q U v j W hD hE hj

/-- The same exact original leakage in the independent PRIMED factor. -/
theorem actual_upper_leakage_right {n e f : ℕ} (D : Diagram n e) (E : Diagram n f)
    (p q : Fin n → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin n)
    (W : MixedInput ℂ (p v) (q v + 1)) (hD : Admissible D p) (hE : Admissible E q)
    (hM : 0 < rankSum (residual E q) (List.finRange n)) :
    let N := rankSum (residual D p) (List.finRange n)
    let M := rankSum (residual E q) (List.finRange n)
    stripRight M (transferRight M (fun c => jointDiagonal N M
      (diagram D E p q (upperReplacementRight p q U v W c)))) =
      ∑ j ∈ eligibleInputs E q v,
        (-(((q j - (incidentPorts E j).length : ℕ) : ℂ)) /
          ((M : ℂ) * (((M + 1 : ℕ) : ℂ)))) •
          jointDiagonal N (rankSum (residual (addDiagram E v j) (Function.update q v (q v + 1))) (List.finRange n))
            (diagram D (addDiagram E v j) p (Function.update q v (q v + 1))
              (replaceInputFamilyRight p q U v (q v + 1) W)) := by
  dsimp only
  have h := inverse_strip_primed_joint_inputs (rankSum (residual E q) (List.finRange n)) D E v p q U W hE
  have hx : (fun c => jointValue D E p q
      (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
        (rightNormalized (q v + 1) [c] (jointDiagonal (p v) (q v + 1) W)))) =
      (fun c => jointDiagonal (rankSum (residual D p) (List.finRange n))
        (rankSum (residual E q) (List.finRange n)) (diagram D E p q (upperReplacementRight p q U v W c))) := by
    funext c
    rw [joint_diagram D E p q (upperReplacementRight p q U v W c) hD hE,
      ← jointValue_actual, joint_upperReplacementRight]
  rw [hx] at h
  rw [stripRight_transfer _ _ hM]
  refine h.trans ?_
  apply Finset.sum_congr rfl
  intro j hj
  apply congrArg (fun P : BiPoly =>
    (-(((q j - (incidentPorts E j).length : ℕ) : ℂ)) /
      (((rankSum (residual E q) (List.finRange n) : ℕ) : ℂ) *
        (((rankSum (residual E q) (List.finRange n) + 1 : ℕ) : ℂ)))) • P)
  exact added_value_actual_right D E p q U v j W hD hE hj

theorem actual_added_output_rank {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ) (v j : Fin n)
    (hD : Admissible D p) (hj : j ∈ eligibleInputs D p v) :
    rankSum (residual (addDiagram D v j) (Function.update p v (p v + 1))) (List.finRange n) + 1 =
      rankSum (residual D p) (List.finRange n) := by
  have hh := (Finset.mem_filter.mp hj).2
  rw [actual_output_rank, actual_output_rank]
  exact added_output_degree D p v j hh.1 hh.2 hD

/-- Total absolute coefficient mass, with the ORIGINAL actual output rank.
The same theorem applies to the primed graph E and q without a second loss. -/
theorem actual_coefficient_mass {n e : ℕ} (D : Diagram n e) (p : Fin n → ℕ) (v : Fin n)
    (hN : 0 < rankSum (residual D p) (List.finRange n)) :
    let N := rankSum (residual D p) (List.finRange n)
    (∑ j ∈ eligibleInputs D p v,
      ‖(-(((p j - (incidentPorts D j).length : ℕ) : ℂ)) /
        ((N : ℂ) * (((N + 1 : ℕ) : ℂ))))‖) ≤ 1 / (((N + 1 : ℕ) : ℝ)) := by
  have hn : 0 < ContractionOutputDegree.outputDegree D p := by
    simpa only [actual_output_rank] using hN
  simpa only [actual_output_rank] using coefficient_mass D p v hn

end ProjectiveTwistorEinsteinGerms.ActualUpperLeakage
end
