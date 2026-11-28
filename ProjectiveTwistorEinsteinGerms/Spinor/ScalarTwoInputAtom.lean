module

public import ProjectiveTwistorEinsteinGerms.Spinor.AtomicMassTransfer
public import ProjectiveTwistorEinsteinGerms.Spinor.QuadraticAlternatingAction

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ScalarTwoInputAtom

open FixedTangent Spinor MvPolynomial
open FixedValenceDiagram FixedValenceAtomicMass NormalizedContractionDiagram
open ActualContractionTensor ActualDiagramMultilinear FiniteTensorProduct
open BiTensorDiagonal BiTensorDifferentiation BiContractionSeparation
open TensorAverageAdjoint AveragedTensorDiagonal QuadraticAlternatingAction FullTensorHermitianNorm
open scoped BigOperators

/-- Distinct ordered positions: scalar first, original full target second. -/
def degrees (N : ℕ) : Fin 2 → ℕ := ![0, N]

def emptyDiagram (a : ℕ) : Diagram a 0 where
  owner t := Fin.elim0 t.1
  portOrder := []
  portOrder_nodup := List.nodup_nil
  portOrder_complete t := Fin.elim0 t.1

def emptyAtom (n m : ℕ) : Atom (degrees n) (degrees m) n m where
  leftEdges := 0
  rightEdges := 0
  left := emptyDiagram 2
  right := emptyDiagram 2
  left_valid := by intro i; simp [incidentPorts, emptyDiagram]
  right_valid := by intro i; simp [incidentPorts, emptyDiagram]
  left_loopFree := by intro e; exact Fin.elim0 e
  right_loopFree := by intro e; exact Fin.elim0 e
  left_output := by
    simp [rankSum, ActualContractionTensor.residual, incidentPorts, emptyDiagram, degrees, List.finRange_succ]
  right_output := by
    simp [rankSum, ActualContractionTensor.residual, incidentPorts, emptyDiagram, degrees, List.finRange_succ]

/-- The original rank-zero factorial average, with the literal scalar
component Lambda, independent of the target tensor. -/
def scalarInput (Λ : ℂ) : MixedInput ℂ 0 0 := averagedTensor 0 0 (fun _ _ => Λ)

theorem joint_scalarInput (Λ : ℂ) :
    jointDiagonal 0 0 (scalarInput Λ) = C (C Λ) := by
  rw [scalarInput, joint_averagedTensor, arrayDiagonal_scalar]

private theorem scalarInput_components (Λ : ℂ)
    (s t : Fin 0 → SpinIndex) : tensorArray 0 0 (scalarInput Λ) s t = Λ := by
  rw [scalarInput, averagedTensor_components]
  simp [NestedFreeProjection.average]

/-- The scalar embedding is isometric for the SAME original full-tensor
Hermitian norm; no new instance or normalization is introduced. -/
theorem scalarInput_fullNorm (Λ : ℂ) : fullNorm 0 0 (scalarInput Λ) = ‖Λ‖ := by
  apply (sq_eq_sq₀ (fullNorm_nonneg 0 0 (scalarInput Λ)) (norm_nonneg Λ)).mp
  rw [fullNorm_sq_eq]
  change (∑ s : FullIndex 0 0, ‖tensorArray 0 0 (scalarInput Λ) s.1 s.2‖ ^ 2) = ‖Λ‖ ^ 2
  simp [scalarInput_components, FullIndex]

def inputs (n m : ℕ) (Λ : ℂ) (T : MixedInput ℂ n m) :
    ∀ i : Fin 2, MixedInput ℂ (degrees n i) (degrees m i) := by
  intro i
  refine Fin.cases ?_ ?_ i
  · exact scalarInput Λ
  · intro j
    exact Fin.cases T (fun k : Fin 0 => Fin.elim0 k) j

private theorem inputs_zero (n m : ℕ) (Λ : ℂ) (T : MixedInput ℂ n m) :
    inputs n m Λ T 0 = scalarInput Λ := rfl

private theorem inputs_one (n m : ℕ) (Λ : ℂ) (T : MixedInput ℂ n m) :
    inputs n m Λ T 1 = T := rfl

def coefficient (n m : ℕ) : diagramSpan (degrees n) (degrees m) n m :=
  AtomicMassTransfer.atomElement atomMap (emptyAtom n m)

private theorem left_empty (N : ℕ) (P : BiPoly) : leftNormalized N [] P = P := by
  apply MvPolynomial.ext
  intro e
  simp [leftNormalized_coeff, NormalizedLowerProduct.normalized,
    NormalizedLowerProduct.wordDerivative]

private theorem right_empty (N : ℕ) (P : BiPoly) : rightNormalized N [] P = P := by
  simp [rightNormalized, rightWordDerivative]

private theorem joint_coefficient (n m : ℕ)
    (U : ∀ i : Fin 2, MixedInput ℂ (degrees n i) (degrees m i)) :
    jointDiagonal n m ((coefficient n m).val U) =
      jointDiagonal 0 0 (U 0) * jointDiagonal n m (U 1) := by
  let _ : Unique (Assignment 0) :=
    { default := fun p => Fin.elim0 p.1
      uniq := by intro f; funext p; exact Fin.elim0 p.1 }
  change jointDiagonal n m (atomMap (emptyAtom n m) U) = _
  rw [atomMap_apply, joint_castTensor,
    joint_diagram_value (emptyAtom n m).left (emptyAtom n m).right
      (degrees n) (degrees m) (emptyAtom n m).left_valid (emptyAtom n m).right_valid U]
  change jointValue (emptyDiagram 2) (emptyDiagram 2) (degrees n) (degrees m)
    (fun i => jointDiagonal (degrees n i) (degrees m i) (U i)) = _
  simp [jointValue, emptyDiagram, alternatingWeight, incidentWord, incidentPorts,
    left_empty, right_empty, Fin.prod_univ_two, degrees]

/-- Actual target existence and value are derived by the original atom,
not supplied. Lambda remains an independently chosen first input. -/
theorem coefficient_apply (n m : ℕ) (Λ : ℂ) (T : MixedInput ℂ n m) :
    (coefficient n m).val (inputs n m Λ T) = Λ • T := by
  apply joint_diagonal_injective n m
  rw [joint_coefficient]
  simp only [inputs_zero, inputs_one, joint_scalarInput, joint_smul]
  exact (complex_smul Λ (jointDiagonal n m T)).symm

/-- The original defining infimum is bounded by the one-atom cost ONE. -/
theorem coefficient_mass_le_one (n m : ℕ) : atomicMass (coefficient n m) ≤ 1 := by
  have h := atomicMass_le_representation (coefficient n m)
    (Finsupp.single (emptyAtom n m) 1) (by
      change synthesis (degrees n) (degrees m) n m (Finsupp.single (emptyAtom n m) 1) =
        atomMap (emptyAtom n m)
      rw [synthesis_single, one_smul])
  simpa only [AtomicMassTransfer.coefficientMass_single, norm_one] using h

end ProjectiveTwistorEinsteinGerms.ScalarTwoInputAtom
end
