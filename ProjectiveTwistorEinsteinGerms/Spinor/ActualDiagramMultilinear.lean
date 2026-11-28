module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiDiagramMultilinear
public import ProjectiveTwistorEinsteinGerms.Spinor.TensorAverageAdjoint
public import ProjectiveTwistorEinsteinGerms.Spinor.DiagramContractionNorm
public import Mathlib.LinearAlgebra.Multilinear.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualDiagramMultilinear

open FixedTangent Spinor BiTensorDiagonal FiniteTensorProduct
open NormalizedContractionDiagram ActualContractionTensor BiContractionSeparation
open BiDiagramMultilinear TensorAverageAdjoint FullTensorHermitianNorm
open scoped BigOperators

theorem joint_inputs_update {a : ℕ} (p q : Fin a → ℕ)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a) (W : MixedInput ℂ (p v) (q v)) :
    (fun i => jointDiagonal (p i) (q i) (Function.update U v W i)) =
      Function.update (fun i => jointDiagonal (p i) (q i) (U i)) v
        (jointDiagonal (p v) (q v) W) := by
  funext i
  by_cases hi : i = v
  · subst i
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hi]

theorem joint_diagram_value {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (hD : Admissible D p) (hE : Admissible E q)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    jointDiagonal _ _ (diagram D E p q U) =
      jointValue D E p q (fun i => jointDiagonal (p i) (q i) (U i)) := by
  rw [joint_diagram D E p q U hD hE, jointValue_actual]

/-- The original mixed-tensor output is additive in each ordered input;
no restriction to pure tensors or loop-free graphs is imposed. -/
theorem diagram_update_add {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (hD : Admissible D p) (hE : Admissible E q)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a)
    (V W : MixedInput ℂ (p v) (q v)) :
    diagram D E p q (Function.update U v (V + W)) =
      diagram D E p q (Function.update U v V) +
        diagram D E p q (Function.update U v W) := by
  apply joint_diagonal_injective _ _
  rw [joint_add]
  simp only [joint_diagram_value D E p q hD hE, joint_inputs_update, joint_add]
  exact jointValue_update_add D E p q _ v _ _

theorem diagram_update_smul {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (hD : Admissible D p) (hE : Admissible E q)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) (v : Fin a) (c : ℂ)
    (V : MixedInput ℂ (p v) (q v)) :
    diagram D E p q (Function.update U v (c • V)) =
      c • diagram D E p q (Function.update U v V) := by
  apply joint_diagonal_injective _ _
  rw [joint_smul]
  simp only [joint_diagram_value D E p q hD hE, joint_inputs_update, joint_smul]
  exact jointValue_update_smul D E p q _ v c _

/-- The bare normalized atom is the ACTUAL original factorial-averaged
diagram, with the fixed ordered input and output valences. -/
def diagramMap {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (hD : Admissible D p) (hE : Admissible E q) :
    MultilinearMap ℂ (fun i : Fin a => MixedInput ℂ (p i) (q i))
      (MixedInput ℂ (rankSum (residual D p) (List.finRange a))
        (rankSum (residual E q) (List.finRange a))) :=
  MultilinearMap.mk' (diagram D E p q)
    (diagram_update_add D E p q hD hE)
    (diagram_update_smul D E p q hD hE)

theorem diagramMap_apply {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (hD : Admissible D p) (hE : Admissible E q)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    diagramMap D E p q hD hE U = diagram D E p q U := rfl

/-- Inherits the original full ordered-component Hermitian bound.
The global norm instance on MixedInput is unchanged. -/
theorem diagramMap_norm_le {a e f : ℕ} (D : Diagram a e) (E : Diagram a f)
    (p q : Fin a → ℕ) (hD : Admissible D p) (hE : Admissible E q)
    (U : ∀ i, MixedInput ℂ (p i) (q i)) :
    fullNorm (rankSum (residual D p) (List.finRange a))
      (rankSum (residual E q) (List.finRange a)) (diagramMap D E p q hD hE U) ≤
        (2 : ℝ) ^ (((e + f : ℕ) : ℝ) / 2) * ∏ i : Fin a, fullNorm (p i) (q i) (U i) :=
  DiagramContractionNorm.diagram_norm_le D E p q U hD hE

end ProjectiveTwistorEinsteinGerms.ActualDiagramMultilinear
end
