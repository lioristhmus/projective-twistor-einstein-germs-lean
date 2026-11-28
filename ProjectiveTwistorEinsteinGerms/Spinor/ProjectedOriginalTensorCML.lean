module

public import ProjectiveTwistorEinsteinGerms.Spinor.HilbertTensorSlotMultilinear
public import ProjectiveTwistorEinsteinGerms.Spinor.FiniteSpinOriginalHilbert
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ProjectedOriginalTensorCML

open FixedTangent Spinor SpinConnectionAlgebra FullTensorHermitianNorm
open FiniteHilbertTensorPower FiniteSpinOriginalHilbert HilbertTensorSlotMultilinear
open FiniteSpinCovariantAction
open FullTensorSlotHilbertBound
open scoped BigOperators

/-- The ORIGINAL symmetric mixed-tensor image with its inherited full Hilbert norm. -/
abbrev TensorFiber (n m : ℕ) := (fullTensor n m).range

instance tensorFiberComplete (n m : ℕ) : CompleteSpace (TensorFiber n m) := inferInstance

def tensorInput (n m : ℕ) (U : MixedInput ℂ n m) : TensorFiber n m :=
  ⟨fullTensor n m U, U, rfl⟩

theorem tensorInput_norm (n m : ℕ) (U : MixedInput ℂ n m) :
    ‖tensorInput n m U‖ = fullNorm n m U := rfl

def unpack (n m : ℕ) : Array (n+m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (FullIndex n m) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (splitIndex n m)

theorem unpack_flatTensor (n m : ℕ) (U : MixedInput ℂ n m) :
    unpack n m (flatTensor n m U) = fullTensor n m U := by
  ext p
  change fullTensor n m U ((splitIndex n m) ((splitIndex n m).symm p)) = _
  rw [Equiv.apply_symm_apply]

theorem flatten_tensorInput (n m : ℕ) (U : MixedInput ℂ n m) :
    (unpack n m).symm (tensorInput n m U : EuclideanSpace ℂ (FullIndex n m)) =
      flatTensor n m U := by
  apply (unpack n m).injective
  rw [LinearIsometryEquiv.apply_symm_apply, unpack_flatTensor]
  rfl

abbrev InputSlot (n m : ℕ) : Fin (n+m) ⊕ Unit → Type
  | .inl _ => Operator
  | .inr _ => TensorFiber n m

instance inputSlotNormedAddCommGroup (n m : ℕ) (s : Fin (n+m) ⊕ Unit) :
    NormedAddCommGroup (InputSlot n m s) := by
  cases s <;> dsimp only [InputSlot] <;> infer_instance

instance inputSlotNormedSpace (n m : ℕ) (s : Fin (n+m) ⊕ Unit) :
    NormedSpace ℂ (InputSlot n m s) := by
  cases s <;> dsimp only [InputSlot] <;> infer_instance

def inputLinear (n m : ℕ) (s : Fin (n+m) ⊕ Unit) :
    InputSlot n m s →ₗ[ℂ] HilbertTensorSlotMultilinear.Slot (n+m) s := by
  cases s with
  | inl _ => exact LinearMap.id
  | inr _ => exact (unpack n m).symm.toLinearEquiv.toLinearMap.comp (fullTensor n m).range.subtype

theorem inputLinear_norm (n m : ℕ) (s : Fin (n+m) ⊕ Unit) (x : InputSlot n m s) :
    ‖inputLinear n m s x‖ = ‖x‖ := by
  cases s with
  | inl _ => rfl
  | inr _ => exact (unpack n m).symm.norm_map x.val

/-- Ambient independent-slot action; no false claim that independent slots preserve symmetry. -/
def ambientRaw (n m : ℕ) :
    MultilinearMap ℂ (InputSlot n m) (EuclideanSpace ℂ (FullIndex n m)) :=
  (unpack n m).toLinearEquiv.toLinearMap.compMultilinearMap
    ((HilbertTensorSlotMultilinear.raw (n+m)).compLinearMap (inputLinear n m))

theorem ambientRaw_bound (n m : ℕ) (z : ∀ s, InputSlot n m s) :
    ‖ambientRaw n m z‖ ≤ 1 * ∏ s, ‖z s‖ := by
  change ‖unpack n m (HilbertTensorSlotMultilinear.raw (n+m)
    (fun s => inputLinear n m s (z s)))‖ ≤ _
  rw [(unpack n m).norm_map]
  have h := raw_bound (n+m) (fun s => inputLinear n m s (z s))
  simpa only [inputLinear_norm] using h

def ambientCML (n m : ℕ) :
    ContinuousMultilinearMap ℂ (InputSlot n m) (EuclideanSpace ℂ (FullIndex n m)) :=
  (ambientRaw n m).mkContinuous 1 (ambientRaw_bound n m)

theorem ambientCML_norm_le (n m : ℕ) : ‖ambientCML n m‖ ≤ 1 :=
  (ambientRaw n m).mkContinuous_norm_le zero_le_one (ambientRaw_bound n m)

/-- Construct the ORIGINAL image-valued CML by its actual orthogonal projection. -/
def projectedCML (n m : ℕ) : ContinuousMultilinearMap ℂ (InputSlot n m) (TensorFiber n m) :=
  (fullTensor n m).range.orthogonalProjectionOnto.compContinuousMultilinearMap (ambientCML n m)

theorem projectedCML_norm_le (n m : ℕ) : ‖projectedCML n m‖ ≤ 1 := by
  calc
    _ ≤ ‖(fullTensor n m).range.orthogonalProjectionOnto‖ * ‖ambientCML n m‖ :=
      ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ 1 * 1 := mul_le_mul ((fullTensor n m).range.orthogonalProjectionOnto_norm_le)
      (ambientCML_norm_le n m) (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

def operatorInputs (n m : ℕ) (L : Fin (n+m) → Operator) (X : TensorFiber n m) :
    ∀ s, InputSlot n m s
  | .inl i => L i
  | .inr _ => X

theorem projectedCML_product_bound (n m : ℕ) (L : Fin (n+m) → Operator) (X : TensorFiber n m) :
    ‖projectedCML n m (operatorInputs n m L X)‖ ≤ (∏ i, ‖L i‖) * ‖X‖ := by
  have h := (projectedCML n m).le_opNorm (operatorInputs n m L X)
  have hp : 0 ≤ ∏ s, ‖operatorInputs n m L X s‖ := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have h' := h.trans (mul_le_mul_of_nonneg_right (projectedCML_norm_le n m) hp)
  simpa only [one_mul, Fintype.prod_sum_type, Fintype.prod_unique, operatorInputs] using h'

def matrixInputs (A B : SpinMatrix) (n m : ℕ) (U : MixedInput ℂ n m) :
    ∀ s, InputSlot n m s :=
  operatorInputs n m (fun i => positiveOperator (matrices A B n m i)) (tensorInput n m U)

/-- On the repeated-matrix diagonal the ambient action is the SAME original pullback. -/
theorem ambientCML_matrixInputs (A B : SpinMatrix) (n m : ℕ) (U : MixedInput ℂ n m) :
    ambientCML n m (matrixInputs A B n m U) =
      fullTensor n m (mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) n m U) := by
  change unpack n m (HilbertTensorSlotMultilinear.raw (n+m)
    (fun s => inputLinear n m s (matrixInputs A B n m U s))) = _
  have hi : (fun s => inputLinear n m s (matrixInputs A B n m U s)) =
      HilbertTensorSlotMultilinear.inputs (n+m) (matrices A B n m) (flatTensor n m U) := by
    funext s
    cases s with
    | inl _ => rfl
    | inr _ => exact flatten_tensorInput n m U
  rw [hi]
  change unpack n m (tensorCML (n+m)
    (HilbertTensorSlotMultilinear.inputs (n+m) (matrices A B n m) (flatTensor n m U))) = _
  rw [tensorCML_inputs, ← flatTensor_pullback]
  exact unpack_flatTensor n m _

/-- Projection disappears on the actual diagonal because the real pullback is in the image. -/
theorem projectedCML_matrixInputs (A B : SpinMatrix) (n m : ℕ) (U : MixedInput ℂ n m) :
    projectedCML n m (matrixInputs A B n m U) =
      tensorInput n m (mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) n m U) := by
  change (fullTensor n m).range.orthogonalProjectionOnto
    (ambientCML n m (matrixInputs A B n m U)) = _
  rw [ambientCML_matrixInputs]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
    (tensorInput n m (mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) n m U))

end ProjectiveTwistorEinsteinGerms.ProjectedOriginalTensorCML
