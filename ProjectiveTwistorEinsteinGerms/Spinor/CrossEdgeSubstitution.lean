module

public import ProjectiveTwistorEinsteinGerms.Spinor.SelectedBlockEmbedding
public import ProjectiveTwistorEinsteinGerms.Spinor.AtomicFreeFactorExtension

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.CrossEdgeSubstitution

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial
open NormalizedContractionDiagram ContractionOutputDegree ActualContractionTensor
open BiTensorDiagonal BiTensorDifferentiation BiTensorSeparation BiContractionSeparation
open DiagramBlockEmbedding DiagramDerivativeWeights JointDiagramDerivative JointFixedCrossEdge
open SelectedBlockEmbedding FixedCrossEdge AtomicFreeFactorExtension ContractionEdgeAddition
open scoped BigOperators

/-- The actual one-edge outer slot operation: the chosen external slot
and one normalized inner output slot are contracted by the original epsilon. -/
def leftKernel {a : ℕ} (s t : Fin a → ℕ) (F : Fin a → BiPoly)
    (i : Fin a) (N : ℕ) : BiPoly →ₗ[ℂ] BiPoly :=
  ∑ x : SpinIndex, ∑ y : SpinIndex, epsilonUpper x y •
    (multiplyLinear (externalLeft s t F i x)).comp (leftNormalized N [y])

def rightKernel {a : ℕ} (s t : Fin a → ℕ) (F : Fin a → BiPoly)
    (i : Fin a) (M : ℕ) : BiPoly →ₗ[ℂ] BiPoly :=
  ∑ x : SpinIndex, ∑ y : SpinIndex, epsilonUpper x y •
    (multiplyLinear (externalRight s t F i x)).comp (rightNormalizedLinear M [y])

theorem leftKernel_apply {a : ℕ} (s t : Fin a → ℕ) (F : Fin a → BiPoly)
    (i : Fin a) (N : ℕ) (P : BiPoly) :
    leftKernel s t F i N P = ∑ x : SpinIndex, ∑ y : SpinIndex,
      epsilonUpper x y • (externalLeft s t F i x * leftNormalized N [y] P) := by
  simp only [leftKernel, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply]
  rfl

theorem rightKernel_apply {a : ℕ} (s t : Fin a → ℕ) (F : Fin a → BiPoly)
    (i : Fin a) (M : ℕ) (P : BiPoly) :
    rightKernel s t F i M P = ∑ x : SpinIndex, ∑ y : SpinIndex,
      epsilonUpper x y • (externalRight s t F i x * rightNormalized M [y] P) := by
  simp only [rightKernel, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, rightNormalizedLinear_apply]
  rfl

theorem epsilon_sum_swap {b : ℕ} (S : Finset (Fin b)) (c : Fin b → ℂ)
    (F : SpinIndex → BiPoly) (H : Fin b → SpinIndex → BiPoly) :
    (∑ x : SpinIndex, ∑ y : SpinIndex,
      epsilonUpper x y • (F x * ∑ j ∈ S, c j • H j y)) =
      ∑ j ∈ S, c j • (∑ x : SpinIndex, ∑ y : SpinIndex,
        epsilonUpper x y • (F x * H j y)) := by
  simp only [Finset.mul_sum, mul_smul_comm, Finset.smul_sum]
  have hh (x y : SpinIndex) (j : Fin b) :
      epsilonUpper x y • (c j • (F x * H j y)) =
      c j • (epsilonUpper x y • (F x * H j y)) := smul_comm _ _ _
  simp_rw [hh]
  calc
    _ = ∑ x : SpinIndex, ∑ j ∈ S, ∑ y : SpinIndex,
        c j • (epsilonUpper x y • (F x * H j y)) := by
      apply Finset.sum_congr rfl
      intro x _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- All original mixed inputs and the full other spin factor. The
coefficient is the inner residual/N, independent of external arity. -/
theorem left_substitution {a b e f : ℕ} (D : Diagram b e) (E : Diagram b f)
    (s t : Fin a → ℕ) (p q : Fin b → ℕ)
    (U : ∀ k, MixedInput ℂ (degrees s p k) (degrees t q k))
    (i : Fin a) (hi : 0 < s i) (hD : Admissible D p) :
    leftKernel s t (fun k => jointDiagonal (s k) (t k) (externalInputs s t p q U k))
        i (outputDegree D p)
        (jointValue D E p q (fun k => jointDiagonal (p k) (q k) (innerInputs s t p q U k))) =
      ∑ j ∈ available D p, (weight D p j : ℂ) •
        jointValue (addDiagram (prepend a D) (Fin.castAdd b i) (Fin.natAdd a j))
          (prepend a E) (degrees s p) (degrees t q)
          (fun k => jointDiagonal (degrees s p k) (degrees t q k) (U k)) := by
  rw [leftKernel_apply]
  simp_rw [normalized_left_available_actual D E p q (innerInputs s t p q U) hD]
  rw [epsilon_sum_swap]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun P : BiPoly => (weight D p j : ℂ) • P)
  rw [fixed_left_actual (prepend a D) (prepend a E) (degrees s p) (degrees t q) U
    (Fin.castAdd b i) (Fin.natAdd a j) (external_ne_inner i j)
    (by simpa only [degrees_external] using hi)]
  simp only [joint_inputs_split, selected_cross_left]

theorem right_substitution {a b e f : ℕ} (D : Diagram b e) (E : Diagram b f)
    (s t : Fin a → ℕ) (p q : Fin b → ℕ)
    (U : ∀ k, MixedInput ℂ (degrees s p k) (degrees t q k))
    (i : Fin a) (hi : 0 < t i) (hE : Admissible E q) :
    rightKernel s t (fun k => jointDiagonal (s k) (t k) (externalInputs s t p q U k))
        i (outputDegree E q)
        (jointValue D E p q (fun k => jointDiagonal (p k) (q k) (innerInputs s t p q U k))) =
      ∑ j ∈ available E q, (weight E q j : ℂ) •
        jointValue (prepend a D)
          (addDiagram (prepend a E) (Fin.castAdd b i) (Fin.natAdd a j))
          (degrees s p) (degrees t q)
          (fun k => jointDiagonal (degrees s p k) (degrees t q k) (U k)) := by
  rw [rightKernel_apply]
  simp_rw [normalized_right_available_actual D E p q (innerInputs s t p q U) hE]
  rw [epsilon_sum_swap]
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun P : BiPoly => (weight E q j : ℂ) • P)
  rw [fixed_right_actual (prepend a D) (prepend a E) (degrees s p) (degrees t q) U
    (Fin.castAdd b i) (Fin.natAdd a j) (external_ne_inner i j)
    (by simpa only [degrees_external] using hi)]
  simp only [joint_inputs_split, selected_cross_right]

end ProjectiveTwistorEinsteinGerms.CrossEdgeSubstitution
end
