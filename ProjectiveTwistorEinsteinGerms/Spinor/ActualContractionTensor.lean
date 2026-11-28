module

public import ProjectiveTwistorEinsteinGerms.Spinor.FiniteTensorProduct
public import ProjectiveTwistorEinsteinGerms.Spinor.ActualBiTensorSelection
public import ProjectiveTwistorEinsteinGerms.Spinor.NormalizedContractionDiagram

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualContractionTensor

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open TensorSlotDiagonal ActualTensorSlotDiagonal BiTensorDiagonal BiTensorDifferentiation
open AveragedTensorDiagonal FiniteTensorProduct ActualBiTensorSelection
open NormalizedContractionDiagram
open scoped BigOperators

def castTensor {n m n' m' : ℕ} (hn : n = n') (hm : m = m')
    (U : MixedInput ℂ n m) : MixedInput ℂ n' m' := by
  cases hn
  cases hm
  exact U

theorem joint_castTensor {n m n' m' : ℕ} (hn : n = n') (hm : m = m')
    (U : MixedInput ℂ n m) :
    jointDiagonal n' m' (castTensor hn hm U) = jointDiagonal n m U := by
  cases hn
  cases hm
  rfl

theorem components_castTensor {n m n' m' : ℕ} (hn : n = n') (hm : m = m')
    (U : MixedInput ℂ n m) (s : Fin n' → SpinIndex) (t : Fin m' → SpinIndex) :
    tensorArray n' m' (castTensor hn hm U) s t =
      tensorArray n m U (s ∘ Fin.cast hn) (t ∘ Fin.cast hm) := by
  cases hn
  cases hm
  rfl

/-- All original ordered components, after selecting the contracted slots
in both spin factors. No restriction to pure tensors is used. -/
theorem selected_components (n m : ℕ) (w z : List SpinIndex) (U : MixedInput ℂ n m)
    (s : Fin (remainingSlots n w) → SpinIndex) (t : Fin (remainingSlots m z) → SpinIndex) :
    tensorArray _ _ (selectedLeft n (remainingSlots m z) w (selectedRight n m z U)) s t =
      selectComponents n w
        (fun r => selectComponents m z (fun q => tensorArray n m U r q) t) s := by
  change leftComponents _ _ (selectedLeft n (remainingSlots m z) w (selectedRight n m z U)) t s = _
  rw [selectedLeft_components]
  apply congrArg (fun T => selectComponents n w T s)
  funext r
  exact selectedRight_components n m z U r t

def residual {a e : ℕ} (D : Diagram a e) (p : Fin a → ℕ) (v : Fin a) : ℕ :=
  p v - (incidentPorts D v).length

/-- The actual lower-rank input at a pair of edge assignments. Rank
transport uses only the proved incident-word lengths. -/
def selectedInput {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ v, MixedInput ℂ (p v) (q v))
    (s : Assignment e) (t : Assignment f) (v : Fin a) :
    MixedInput ℂ (residual D p v) (residual E q v) :=
  castTensor
    (by rw [remainingSlots_eq_sub, incidentWord_length]; rfl)
    (by rw [remainingSlots_eq_sub, incidentWord_length]; rfl)
    (selectedLeft (p v) (remainingSlots (q v) (incidentWord E v t)) (incidentWord D v s)
      (selectedRight (p v) (q v) (incidentWord E v t) (U v)))

theorem joint_selectedInput {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ v, MixedInput ℂ (p v) (q v))
    (hD : Admissible D p) (hE : Admissible E q)
    (s : Assignment e) (t : Assignment f) (v : Fin a) :
    jointDiagonal _ _ (selectedInput D E p q U s t v) =
      leftNormalized (p v) (incidentWord D v s)
        (rightNormalized (q v) (incidentWord E v t) (jointDiagonal (p v) (q v) (U v))) := by
  unfold selectedInput
  rw [joint_castTensor]
  exact (joint_selected_both (p v) (q v) (incidentWord D v s) (incidentWord E v t) (U v)
    (by rw [incidentWord_length]; exact hD v)
    (by rw [incidentWord_length]; exact hE v)).symm

def alternatingWeight {e : ℕ} (s : Assignment e) : ℂ :=
  ∏ edge : Fin e, epsilonUpper (s (edge, 0)) (s (edge, 1))

theorem alternatingWeight_original {e : ℕ} (s : Assignment e) :
    C (alternatingWeight s) = edgeWeight s := rfl

/-- Literal contraction of the specified input slots, followed by ordered
concatenation of every remaining free slot. Averaging occurs only afterwards. -/
def rawDiagram {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ v, MixedInput ℂ (p v) (q v)) :
    TensorArray (rankSum (residual D p) (List.finRange a))
      (rankSum (residual E q) (List.finRange a)) :=
  ∑ s : Assignment e, ∑ t : Assignment f, (alternatingWeight s * alternatingWeight t) •
    rawProduct (residual D p) (residual E q) (selectedInput D E p q U s t) (List.finRange a)

def diagram {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ v, MixedInput ℂ (p v) (q v)) :
    MixedInput ℂ (rankSum (residual D p) (List.finRange a))
      (rankSum (residual E q) (List.finRange a)) :=
  averagedTensor _ _ (rawDiagram D E p q U)

theorem diagram_components {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ v, MixedInput ℂ (p v) (q v))
    (s : Fin (rankSum (residual D p) (List.finRange a)) → SpinIndex)
    (t : Fin (rankSum (residual E q) (List.finRange a)) → SpinIndex) :
    tensorArray _ _ (diagram D E p q U) s t = NestedFreeProjection.average (rawDiagram D E p q U) s t :=
  averagedTensor_components _ _ _ s t

def polynomialDiagram {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ v, MixedInput ℂ (p v) (q v)) : BiPoly :=
  ∑ s : Assignment e, ∑ t : Assignment f, (alternatingWeight s * alternatingWeight t) •
    ((List.finRange a).map (fun v =>
      leftNormalized (p v) (incidentWord D v s)
        (rightNormalized (q v) (incidentWord E v t) (jointDiagonal (p v) (q v) (U v))))).prod

/-- A full two-spin alternating-contraction diagram is the joint polynomial
of the actual original mixed output with all ordered components and the
source factorial average. Empty inputs, zero ranks and self-loops are allowed. -/
theorem joint_diagram {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (U : ∀ v, MixedInput ℂ (p v) (q v))
    (hD : Admissible D p) (hE : Admissible E q) :
    jointDiagonal _ _ (diagram D E p q U) = polynomialDiagram D E p q U := by
  rw [diagram, joint_averagedTensor]
  rw [← arrayDiagonalLinear_apply]
  unfold rawDiagram polynomialDiagram
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  rw [map_smul, arrayDiagonalLinear_apply, arrayDiagonal_rawProduct]
  apply congrArg (fun F : Fin a → BiPoly =>
    (alternatingWeight s * alternatingWeight t) • ((List.finRange a).map F).prod)
  funext v
  exact joint_selectedInput D E p q U hD hE s t v

end ProjectiveTwistorEinsteinGerms.ActualContractionTensor
end
