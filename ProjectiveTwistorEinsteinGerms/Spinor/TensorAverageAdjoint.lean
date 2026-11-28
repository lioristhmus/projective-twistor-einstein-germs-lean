module

public import ProjectiveTwistorEinsteinGerms.Spinor.TensorProductNorm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.TensorAverageAdjoint

open FixedTangent Spinor Equiv FullTensorHermitianNorm
open BiTensorDiagonal AveragedTensorDiagonal TensorProductNorm
open scoped BigOperators

def tensorArrayLinear (n m : ℕ) : MixedInput ℂ n m →ₗ[ℂ] TensorArray n m where
  toFun := tensorArray n m
  map_add' U V := by
    funext s t
    exact (mixedComponent ℂ n m (onesCount s) (onesCount t)).map_add U V
  map_smul' c U := by
    funext s t
    exact (mixedComponent ℂ n m (onesCount s) (onesCount t)).map_smul c U

def jointLinear (n m : ℕ) : MixedInput ℂ n m →ₗ[ℂ] BiPoly :=
  (arrayDiagonalLinear n m).comp (tensorArrayLinear n m)

theorem jointLinear_apply (n m : ℕ) (U : MixedInput ℂ n m) :
    jointLinear n m U = jointDiagonal n m U := by
  change arrayDiagonalLinear n m (tensorArray n m U) = _
  rw [arrayDiagonalLinear_apply, arrayDiagonal_actual]

theorem joint_add (n m : ℕ) (U V : MixedInput ℂ n m) :
    jointDiagonal n m (U + V) = jointDiagonal n m U + jointDiagonal n m V := by
  simpa only [jointLinear_apply] using (jointLinear n m).map_add U V

theorem joint_smul (n m : ℕ) (c : ℂ) (U : MixedInput ℂ n m) :
    jointDiagonal n m (c • U) = c • jointDiagonal n m U := by
  simpa only [jointLinear_apply] using (jointLinear n m).map_smul c U

theorem joint_sum {ι : Type*} [Fintype ι] (n m : ℕ) (U : ι → MixedInput ℂ n m) :
    jointDiagonal n m (∑ i, U i) = ∑ i, jointDiagonal n m (U i) := by
  simpa only [jointLinear_apply] using map_sum (jointLinear n m) U Finset.univ

theorem reindexIsometry_symm (n m : ℕ) (π : Perm (Fin n)) (τ : Perm (Fin m)) :
    (reindexIsometry n m π τ).symm = reindexIsometry n m π.symm τ.symm := by
  unfold reindexIsometry
  rw [LinearIsometryEquiv.piLpCongrLeft_symm]
  rfl

/-- Self-adjointness in the same full ordered-component inner product,
for the original double factorial average. -/
theorem average_selfadjoint (n m : ℕ) (A B : TensorArray n m) :
    inner ℂ (arrayReadout n m (NestedFreeProjection.average A)) (arrayReadout n m B) =
      inner ℂ (arrayReadout n m A) (arrayReadout n m (NestedFreeProjection.average B)) := by
  classical
  rw [arrayReadout_average, arrayReadout_average]
  simp only [inner_smul_left, inner_smul_right, sum_inner, inner_sum,
    map_inv₀, map_mul, map_natCast]
  congr 1
  have h (π : Perm (Fin n)) (τ : Perm (Fin m)) :
      inner ℂ (arrayReadout n m (NestedFreeProjection.reindex π τ A)) (arrayReadout n m B) =
        inner ℂ (arrayReadout n m A)
          (arrayReadout n m (NestedFreeProjection.reindex π.symm τ.symm B)) := by
    change inner ℂ (reindexIsometry n m π τ (arrayReadout n m A)) (arrayReadout n m B) =
      inner ℂ (arrayReadout n m A) (reindexIsometry n m π.symm τ.symm (arrayReadout n m B))
    rw [(reindexIsometry n m π τ).inner_map_eq_flip, reindexIsometry_symm]
  simp only [h]
  exact Fintype.sum_bijective (fun π : Perm (Fin n) => π⁻¹) inv_involutive.bijective _ _
    (fun _ => Fintype.sum_bijective (fun τ : Perm (Fin m) => τ⁻¹)
      inv_involutive.bijective _ _ (fun _ => rfl))

theorem averagedTensor_actual (n m : ℕ) (U : MixedInput ℂ n m) :
    averagedTensor n m (tensorArray n m U) = U := by
  apply joint_diagonal_injective n m
  rw [joint_averagedTensor, arrayDiagonal_actual]

theorem average_actual (n m : ℕ) (U : MixedInput ℂ n m) :
    NestedFreeProjection.average (tensorArray n m U) = tensorArray n m U := by
  funext s t
  calc
    _ = tensorArray n m (averagedTensor n m (tensorArray n m U)) s t :=
      (averagedTensor_components n m (tensorArray n m U) s t).symm
    _ = _ := congrArg (fun V => tensorArray n m V s t) (averagedTensor_actual n m U)

theorem averagedTensor_inner (n m : ℕ) (A : TensorArray n m) (U : MixedInput ℂ n m) :
    inner ℂ (fullTensor n m (averagedTensor n m A)) (fullTensor n m U) =
      inner ℂ (arrayReadout n m A) (fullTensor n m U) := by
  rw [fullTensor_averagedTensor, ← arrayReadout_actual n m U,
    average_selfadjoint, average_actual]

end ProjectiveTwistorEinsteinGerms.TensorAverageAdjoint
end
