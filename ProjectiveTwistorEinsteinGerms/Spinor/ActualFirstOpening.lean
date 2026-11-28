module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiFirstOpening
public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionGeneralValidity
public import ProjectiveTwistorEinsteinGerms.Spinor.TensorLowerNorm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualFirstOpening

open FixedTangent Spinor MvPolynomial TensorSlotDiagonal ActualTensorSlotDiagonal
open BiTensorDiagonal FiniteTensorProduct NormalizedContractionDiagram ActualContractionTensor
open BiOpeningAlgebra BiOpenedDiagram BiFirstOpening BiContractionSeparation
open ContractionEdgeDeletion ContractionOpeningFormula ContractionOutputDegree
open scoped BigOperators

theorem rankSum_list {ι : Type*} (p : ι → ℕ) (L : List ι) : rankSum p L = (L.map p).sum := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change p i + rankSum p L = p i + (L.map p).sum
    rw [ih]

theorem actual_output_rank {a e : ℕ} (D : Diagram a e) (p : Fin a → ℕ) :
    rankSum (residual D p) (List.finRange a) = outputDegree D p := by
  rw [rankSum_list, ← Fin.sum_univ_def]
  rfl

theorem deleted_actual_output_rank {a k : ℕ} (D : Diagram a (k + 1)) (t : Port (k + 1))
    (p : Fin a → ℕ) (n : ℕ) (hp : p (D.owner t) = n + 1) (hD : Admissible D p) :
    rankSum (residual (deleteDiagram D t.1) (Function.update p (D.owner t) n)) (List.finRange a) =
      rankSum (residual D p) (List.finRange a) + 1 := by
  rw [actual_output_rank, actual_output_rank]
  exact ContractionGeneralValidity.deleted_output_degree D t.1 t.2 p n hp hD

/-- Replace exactly one ORIGINAL mixed input, including its rank. All
other inputs are transported by proved equalities and remain the same. -/
def replaceInputFamily {a : ℕ} (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (v : Fin a) (n : ℕ) (W : MixedInput ℂ n (q v)) :
    ∀ i, MixedInput ℂ (Function.update p v n i) (q i) := fun i =>
  if hi : i = v then castTensor (by simp [hi]) (by simp [hi]) W
  else castTensor (by simp [Function.update, hi]) rfl (U i)

theorem joint_replaceInputFamily {a : ℕ} (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (v : Fin a) (n : ℕ) (W : MixedInput ℂ n (q v)) :
    (fun i => jointDiagonal (Function.update p v n i) (q i) (replaceInputFamily p q U v n W i)) =
      Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v (jointDiagonal n (q v) W) := by
  funext i
  by_cases hi : i = v
  · subst i
    have hn : n = Function.update p v n v := (Function.update_self v n p).symm
    calc
      _ = jointDiagonal (Function.update p v n v) (q v) (castTensor hn rfl W) := by
        apply congrArg (jointDiagonal (Function.update p v n v) (q v))
        simp [replaceInputFamily]
      _ = jointDiagonal n (q v) W := joint_castTensor hn rfl W
      _ = _ := (Function.update_self v (jointDiagonal n (q v) W)
        (fun i => jointDiagonal (p i) (q i) (U i))).symm
  · have hn : p i = Function.update p v n i := (Function.update_of_ne hi n p).symm
    calc
      _ = jointDiagonal (Function.update p v n i) (q i) (castTensor hn rfl (U i)) := by
        apply congrArg (jointDiagonal (Function.update p v n i) (q i))
        simp only [replaceInputFamily, dite_eq_right hi]
      _ = jointDiagonal (p i) (q i) (U i) := joint_castTensor hn rfl (U i)
      _ = _ := (Function.update_of_ne hi (jointDiagonal n (q v) W)
        (fun i => jointDiagonal (p i) (q i) (U i))).symm

def lowerReplacement {a : ℕ} (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (v : Fin a) (n : ℕ) (hp : p v = n + 1) (W : MixedInput ℂ n (q v)) (c : SpinIndex) :
    ∀ i, MixedInput ℂ (p i) (q i) :=
  Function.update U v (castTensor hp.symm rfl (TensorLowerNorm.lower n (q v) W c))

theorem joint_lowerReplacement {a : ℕ} (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (v : Fin a) (n : ℕ) (hp : p v = n + 1) (W : MixedInput ℂ n (q v)) (c : SpinIndex) :
    (fun i => jointDiagonal (p i) (q i) (lowerReplacement p q U v n hp W c i)) =
      Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v (lowerLeft (jointDiagonal n (q v) W) c) := by
  funext i
  by_cases hi : i = v
  · subst i
    calc
      _ = jointDiagonal (p v) (q v) (castTensor hp.symm rfl (TensorLowerNorm.lower n (q v) W c)) :=
        congrArg (jointDiagonal (p v) (q v)) (Function.update_self v _ U)
      _ = jointDiagonal (n + 1) (q v) (TensorLowerNorm.lower n (q v) W c) := joint_castTensor hp.symm rfl _
      _ = lowerLeft (jointDiagonal n (q v) W) c := TensorLowerNorm.joint_lower n (q v) W c
      _ = _ := (Function.update_self v (lowerLeft (jointDiagonal n (q v) W) c)
        (fun i => jointDiagonal (p i) (q i) (U i))).symm
  · calc
      _ = jointDiagonal (p i) (q i) (U i) := congrArg (jointDiagonal (p i) (q i))
        (Function.update_of_ne hi (castTensor hp.symm rfl (TensorLowerNorm.lower n (q v) W c)) U)
      _ = _ := (Function.update_of_ne hi (lowerLeft (jointDiagonal n (q v) W) c)
        (fun i => jointDiagonal (p i) (q i) (U i))).symm

theorem lower_jointValue_actual {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i))
    (v : Fin a) (n : ℕ) (hp : p v = n + 1) (W : MixedInput ℂ n (q v)) (c : SpinIndex)
    (hD : Admissible D p) (hE : Admissible E q) :
    jointValue D E p q (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
      (lowerLeft (jointDiagonal n (q v) W) c)) =
      jointDiagonal (rankSum (residual D p) (List.finRange a))
        (rankSum (residual E q) (List.finRange a)) (diagram D E p q (lowerReplacement p q U v n hp W c)) := by
  rw [joint_diagram D E p q (lowerReplacement p q U v n hp W c) hD hE,
    ← jointValue_actual, joint_lowerReplacement]

def openedActualJoint {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) (n : ℕ) (t : Port e)
    (W : MixedInput ℂ n (q (D.owner t))) : BiPoly := by
  cases e with
  | zero => exact Fin.elim0 t.1
  | succ k =>
    exact jointDiagonal
      (rankSum (residual (deleteDiagram D t.1) (Function.update p (D.owner t) n)) (List.finRange a))
      (rankSum (residual E q) (List.finRange a))
      (diagram (deleteDiagram D t.1) E (Function.update p (D.owner t) n) q
        (replaceInputFamily p q U (D.owner t) n W))

theorem openedJoint_actual {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) (n : ℕ) (t : Port e)
    (W : MixedInput ℂ n (q (D.owner t))) (hp : p (D.owner t) = n + 1)
    (hD : Admissible D p) (hE : Admissible E q) :
    openedJointValue D E p q (fun i => jointDiagonal (p i) (q i) (U i)) n
      (jointDiagonal n (q (D.owner t)) W) t = openedActualJoint D E p q U n t W := by
  cases e with
  | zero => exact Fin.elim0 t.1
  | succ k =>
    rcases t with ⟨edge, side⟩
    change jointValue (deleteDiagram D edge) E (Function.update p (D.owner (edge, side)) n) q
      (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) (D.owner (edge, side))
        (jointDiagonal n (q (D.owner (edge, side))) W)) =
      jointDiagonal
        (rankSum (residual (deleteDiagram D edge) (Function.update p (D.owner (edge, side)) n)) (List.finRange a))
        (rankSum (residual E q) (List.finRange a))
        (diagram (deleteDiagram D edge) E (Function.update p (D.owner (edge, side)) n) q
          (replaceInputFamily p q U (D.owner (edge, side)) n W))
    rw [joint_diagram (deleteDiagram D edge) E _ q _
      (ContractionGeneralValidity.deleted_admissible D edge side p n hp hD) hE,
      ← jointValue_actual, joint_replaceInputFamily]

/-- Totalize the marked-vertex readout outside its incident ports. Only
incident ports occur in the source opening sum. -/
def openedAtVertex {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a) (n : ℕ)
    (W : MixedInput ℂ n (q v)) (t : Port e) : BiPoly :=
  if ht : D.owner t = v then openedActualJoint D E p q U n t (castTensor rfl (congrArg q ht.symm) W) else 0

theorem opened_at_vertex_actual {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a) (n : ℕ)
    (W : MixedInput ℂ n (q v)) (hp : p v = n + 1) (hD : Admissible D p) (hE : Admissible E q)
    (t : Port e) (ht : D.owner t = v) :
    openedJointValue D E p q (fun i => jointDiagonal (p i) (q i) (U i)) n
      (jointDiagonal n (q v) W) t = openedAtVertex D E p q U v n W t := by
  have hp' : p (D.owner t) = n + 1 := by rw [ht]; exact hp
  have h := openedJoint_actual D E p q U n t (castTensor rfl (congrArg q ht.symm) W) hp' hD hE
  rw [joint_castTensor] at h
  simpa [openedAtVertex, ht] using h

/-- FIRST opening on the full joint readouts of the ORIGINAL actual lower
replacement and ORIGINAL actual deleted diagrams, with the original 1/p
and orientation signs, valid also when either diagram has self-loops. -/
theorem actual_first_opening {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a) (n : ℕ)
    (W : MixedInput ℂ n (q v)) (hp : p v = n + 1) (hD : Admissible D p) (hE : Admissible E q) :
    contractLeft (fun c => jointDiagonal (rankSum (residual D p) (List.finRange a))
      (rankSum (residual E q) (List.finRange a)) (diagram D E p q (lowerReplacement p q U v n hp W c))) =
      (((n + 1 : ℕ) : ℂ))⁻¹ • ((incidentPorts D v).map
        (fun t => portSign t • openedAtVertex D E p q U v n W t)).sum := by
  have h := first_opening_joint_inputs D E v p q U n hp W hD
  have hx : (fun c => jointValue D E p q
      (Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
        (lowerLeft (jointDiagonal n (q v) W) c))) =
      (fun c => jointDiagonal (rankSum (residual D p) (List.finRange a))
        (rankSum (residual E q) (List.finRange a)) (diagram D E p q (lowerReplacement p q U v n hp W c))) := by
    funext c
    exact lower_jointValue_actual D E p q U v n hp W c hD hE
  rw [hx] at h
  refine h.trans ?_
  apply congrArg (fun P : BiPoly => (((n + 1 : ℕ) : ℂ))⁻¹ • P)
  apply congrArg List.sum
  apply List.map_congr_left
  intro t ht
  exact congrArg (fun P : BiPoly => portSign t • P)
    (opened_at_vertex_actual D E p q U v n W hp hD hE t ((incidentPorts_mem D v t).mp ht))

end ProjectiveTwistorEinsteinGerms.ActualFirstOpening
end
