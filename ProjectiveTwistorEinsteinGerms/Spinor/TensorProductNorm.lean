module

public import ProjectiveTwistorEinsteinGerms.Spinor.FiniteTensorProduct
public import ProjectiveTwistorEinsteinGerms.Spinor.FullTensorHermitianNorm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.TensorProductNorm

open FixedTangent Spinor Equiv FullTensorHermitianNorm
open BiTensorDiagonal AveragedTensorDiagonal SymmetricTensorProduct FiniteTensorProduct
open scoped BigOperators

def componentLinear (n m : ℕ) : TensorArray n m →ₗ[ℂ] (FullIndex n m → ℂ) where
  toFun A x := A x.1 x.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def arrayReadout (n m : ℕ) : TensorArray n m →ₗ[ℂ] EuclideanSpace ℂ (FullIndex n m) :=
  (WithLp.linearEquiv 2 ℂ (FullIndex n m → ℂ)).symm.toLinearMap.comp (componentLinear n m)

theorem arrayReadout_apply (n m : ℕ) (A : TensorArray n m) (x : FullIndex n m) :
    arrayReadout n m A x = A x.1 x.2 := rfl

theorem arrayReadout_actual (n m : ℕ) (U : MixedInput ℂ n m) :
    arrayReadout n m (tensorArray n m U) = fullTensor n m U := rfl

def assignmentReindex {n : ℕ} (π : Perm (Fin n)) : (Fin n → SpinIndex) ≃ (Fin n → SpinIndex) where
  toFun s := s ∘ π
  invFun s := s ∘ π.symm
  left_inv s := by funext i; simp
  right_inv s := by funext i; simp

def reindexIsometry (n m : ℕ) (π : Perm (Fin n)) (τ : Perm (Fin m)) :
    EuclideanSpace ℂ (FullIndex n m) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (FullIndex n m) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.prodCongr (assignmentReindex π) (assignmentReindex τ)).symm

theorem reindex_norm (n m : ℕ) (π : Perm (Fin n)) (τ : Perm (Fin m)) (A : TensorArray n m) :
    ‖arrayReadout n m (NestedFreeProjection.reindex π τ A)‖ = ‖arrayReadout n m A‖ :=
  (reindexIsometry n m π τ).norm_map (arrayReadout n m A)

theorem arrayReadout_average (n m : ℕ) (A : TensorArray n m) :
    arrayReadout n m (NestedFreeProjection.average A) =
      ((Fintype.card (Perm (Fin n)) : ℂ) * (Fintype.card (Perm (Fin m)) : ℂ))⁻¹ •
        ∑ π : Perm (Fin n), ∑ τ : Perm (Fin m),
          arrayReadout n m (NestedFreeProjection.reindex π τ A) := by
  have h := congrArg (arrayReadout n m) (average_as_sum n m A)
  simpa only [map_smul, map_sum] using h

/-- The existing factorial-normalized source average is contractive in
the full ordered-component Hermitian norm, including both zero ranks. -/
theorem average_norm_le (n m : ℕ) (A : TensorArray n m) :
    ‖arrayReadout n m (NestedFreeProjection.average A)‖ ≤ ‖arrayReadout n m A‖ := by
  let c : ℝ := (Fintype.card (Perm (Fin n)) : ℝ) * (Fintype.card (Perm (Fin m)) : ℝ)
  have hc : 0 < c := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_pos.mpr Fintype.card_pos)
  have hs : ‖∑ π : Perm (Fin n), ∑ τ : Perm (Fin m),
      arrayReadout n m (NestedFreeProjection.reindex π τ A)‖ ≤ c * ‖arrayReadout n m A‖ := by
    calc
      _ ≤ ∑ π : Perm (Fin n), ‖∑ τ : Perm (Fin m),
          arrayReadout n m (NestedFreeProjection.reindex π τ A)‖ := norm_sum_le _ _
      _ ≤ ∑ π : Perm (Fin n), ∑ τ : Perm (Fin m),
          ‖arrayReadout n m (NestedFreeProjection.reindex π τ A)‖ :=
        Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
      _ = c * ‖arrayReadout n m A‖ := by
        simp only [reindex_norm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact (mul_assoc _ _ _).symm
  rw [arrayReadout_average, norm_smul]
  have hk : ‖((Fintype.card (Perm (Fin n)) : ℂ) *
      (Fintype.card (Perm (Fin m)) : ℂ))⁻¹‖ = c⁻¹ := by simp [c]
  rw [hk]
  calc
    _ ≤ c⁻¹ * (c * ‖arrayReadout n m A‖) :=
      mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr (le_of_lt hc))
    _ = _ := inv_mul_cancel_left₀ (ne_of_gt hc) _

def energy (n m : ℕ) (A : TensorArray n m) : ℝ :=
  ∑ s : Fin n → SpinIndex, ∑ t : Fin m → SpinIndex, ‖A s t‖ ^ 2

theorem arrayReadout_norm_sq (n m : ℕ) (A : TensorArray n m) :
    ‖arrayReadout n m A‖ ^ 2 = energy n m A := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

theorem energy_rawConcat (n m k l : ℕ) (A : TensorArray n m) (B : TensorArray k l) :
    energy (n + k) (m + l) (rawConcat n m k l A B) = energy n m A * energy k l B := by
  unfold energy
  calc
    _ = ∑ s : Fin n → SpinIndex, ∑ r : Fin k → SpinIndex,
        ∑ t : Fin m → SpinIndex, ∑ q : Fin l → SpinIndex, ‖A s t * B r q‖ ^ 2 := by
      rw [sum_assignments_append n k]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro r _
      rw [sum_assignments_append m l]
      simp only [rawConcat_apply]
    _ = ∑ s : Fin n → SpinIndex, ∑ t : Fin m → SpinIndex,
        ∑ r : Fin k → SpinIndex, ∑ q : Fin l → SpinIndex, ‖A s t‖ ^ 2 * ‖B r q‖ ^ 2 := by
      simp only [norm_mul, mul_pow]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.mul_sum]

theorem rawConcat_norm (n m k l : ℕ) (A : TensorArray n m) (B : TensorArray k l) :
    ‖arrayReadout (n + k) (m + l) (rawConcat n m k l A B)‖ =
      ‖arrayReadout n m A‖ * ‖arrayReadout k l B‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, arrayReadout_norm_sq, arrayReadout_norm_sq, arrayReadout_norm_sq, energy_rawConcat]

theorem fullTensor_averagedTensor (n m : ℕ) (A : TensorArray n m) :
    fullTensor n m (averagedTensor n m A) = arrayReadout n m (NestedFreeProjection.average A) := by
  ext x
  exact averagedTensor_components n m A x.1 x.2

theorem fullNorm_averagedTensor_le (n m : ℕ) (A : TensorArray n m) :
    fullNorm n m (averagedTensor n m A) ≤ ‖arrayReadout n m A‖ := by
  rw [fullNorm, fullTensor_averagedTensor]
  exact average_norm_le n m A

/-- The actual symmetric tensor product from the source, with the same
full Hermitian norms and no change of global norm instances. -/
theorem fullNorm_symmetricProduct_le (n m k l : ℕ)
    (U : MixedInput ℂ n m) (V : MixedInput ℂ k l) :
    fullNorm (n + k) (m + l) (symmetricProduct n m k l U V) ≤
      fullNorm n m U * fullNorm k l V := by
  calc
    _ ≤ ‖arrayReadout (n + k) (m + l)
        (rawConcat n m k l (tensorArray n m U) (tensorArray k l V))‖ :=
      fullNorm_averagedTensor_le _ _ _
    _ = ‖arrayReadout n m (tensorArray n m U)‖ * ‖arrayReadout k l (tensorArray k l V)‖ :=
      rawConcat_norm _ _ _ _ _ _
    _ = _ := rfl

theorem rawProduct_norm {ι : Type*} (n m : ι → ℕ)
    (U : ∀ i, MixedInput ℂ (n i) (m i)) (is : List ι) :
    ‖arrayReadout (rankSum n is) (rankSum m is) (rawProduct n m U is)‖ =
      (is.map (fun i => fullNorm (n i) (m i) (U i))).prod := by
  induction is with
  | nil =>
    change ‖arrayReadout 0 0 (fun _ _ => 1)‖ = 1
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    simp [arrayReadout_norm_sq, energy]
  | cons i is ih =>
    change ‖arrayReadout (n i + rankSum n is) (m i + rankSum m is)
      (rawConcat _ _ _ _ (tensorArray (n i) (m i) (U i)) (rawProduct n m U is))‖ = _
    rw [rawConcat_norm, ih, arrayReadout_actual]
    rfl

theorem fullNorm_product_le {ι : Type*} (n m : ι → ℕ)
    (U : ∀ i, MixedInput ℂ (n i) (m i)) (is : List ι) :
    fullNorm _ _ (product n m U is) ≤ (is.map (fun i => fullNorm (n i) (m i) (U i))).prod := by
  exact (fullNorm_averagedTensor_le _ _ _).trans_eq (rawProduct_norm n m U is)

end ProjectiveTwistorEinsteinGerms.TensorProductNorm
end
