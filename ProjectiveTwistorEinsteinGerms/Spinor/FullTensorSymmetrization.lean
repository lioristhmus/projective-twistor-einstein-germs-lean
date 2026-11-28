module

public import ProjectiveTwistorEinsteinGerms.Spinor.OuterSpinSymmetrization
public import Mathlib.Analysis.InnerProductSpace.LinearMap

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FullTensorSymmetrization

open FixedTangent Spinor Equiv OuterSpinSymmetrization FullTensorHermitianNorm
open scoped BigOperators

def slotTensor {ι : Type*} [Fintype ι] [DecidableEq ι] (T : SlotArray ι) :
    EuclideanSpace ℂ (ι → SpinIndex) := WithLp.toLp 2 T

def precompose {ι : Type*} (π : Perm ι) : (ι → SpinIndex) ≃ (ι → SpinIndex) where
  toFun u := u ∘ π
  invFun u := u ∘ π.symm
  left_inv u := by funext i; simp
  right_inv u := by funext i; simp

def reindexIsometry {ι : Type*} [Fintype ι] [DecidableEq ι] (π : Perm ι) :
    EuclideanSpace ℂ (ι → SpinIndex) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ι → SpinIndex) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (precompose π).symm

theorem reindexIsometry_slotTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (π : Perm ι) (T : SlotArray ι) :
    reindexIsometry π (slotTensor T) = slotTensor (fun u => T (u ∘ π)) := rfl

theorem reindexIsometry_symm {ι : Type*} [Fintype ι] [DecidableEq ι] (π : Perm ι) :
    (reindexIsometry π).symm = reindexIsometry π.symm := by
  unfold reindexIsometry
  rw [LinearIsometryEquiv.piLpCongrLeft_symm]
  congr 1

theorem reindex_norm {ι : Type*} [Fintype ι] [DecidableEq ι] (π : Perm ι) (T : SlotArray ι) :
    ‖slotTensor (fun u => T (u ∘ π))‖ = ‖slotTensor T‖ :=
  (reindexIsometry π).norm_map (slotTensor T)

private theorem average_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (T : SlotArray ι)
    (u : ι → SpinIndex) :
    average T u = (Fintype.card (Perm ι) : ℂ)⁻¹ * ∑ π : Perm ι, T (u ∘ π) := by
  classical
  unfold average
  congr 1
  · simp only [Fintype.card_perm]
  · apply Finset.sum_congr (by ext; simp)
    intro π _
    rfl

/-- The original averaging matrix is the finite mean of genuine full-tensor
permutation isometries; its coefficient is real and positive. -/
theorem slotTensor_average {ι : Type*} [Fintype ι] [DecidableEq ι] (T : SlotArray ι) :
    slotTensor (average T) = (Fintype.card (Perm ι) : ℂ)⁻¹ •
      ∑ π : Perm ι, reindexIsometry π (slotTensor T) := by
  classical
  apply (WithLp.linearEquiv 2 ℂ ((ι → SpinIndex) → ℂ)).injective
  rw [map_smul, map_sum]
  change average T = (Fintype.card (Perm ι) : ℂ)⁻¹ •
    ∑ π : Perm ι, (fun u => T (u ∘ π))
  funext u
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
  exact average_apply T u

theorem average_selfadjoint {ι : Type*} [Fintype ι] [DecidableEq ι] (T S : SlotArray ι) :
    inner ℂ (slotTensor (average T)) (slotTensor S) =
      inner ℂ (slotTensor T) (slotTensor (average S)) := by
  classical
  rw [slotTensor_average, slotTensor_average]
  simp only [inner_smul_left, inner_smul_right, sum_inner, inner_sum,
    map_inv₀, map_natCast]
  congr 1
  have h (π : Perm ι) :
      inner ℂ (reindexIsometry π (slotTensor T)) (slotTensor S) =
        inner ℂ (slotTensor T) (reindexIsometry π.symm (slotTensor S)) := by
    rw [(reindexIsometry π).inner_map_eq_flip, reindexIsometry_symm]
  simp only [h]
  exact Fintype.sum_bijective (fun π : Perm ι => π⁻¹) inv_involutive.bijective _ _
    (fun _ => rfl)

theorem average_orthogonal_complement {ι : Type*} [Fintype ι] [DecidableEq ι] (T : SlotArray ι) :
    inner ℂ (slotTensor (average T)) (slotTensor T - slotTensor (average T)) = 0 := by
  have h := average_selfadjoint (average T) T
  rw [average_idempotent] at h
  rw [inner_sub_right, h, sub_self]

theorem norm_decomposition {ι : Type*} [Fintype ι] [DecidableEq ι] (T : SlotArray ι) :
    ‖slotTensor T‖ ^ 2 = ‖slotTensor (average T)‖ ^ 2 +
      ‖slotTensor T - slotTensor (average T)‖ ^ 2 := by
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (slotTensor (average T)) (slotTensor T - slotTensor (average T))
    (average_orthogonal_complement T)
  rw [add_comm (slotTensor (average T)) (slotTensor T - slotTensor (average T)),
    sub_add_cancel] at h
  simpa only [pow_two] using h

theorem average_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι] (T : SlotArray ι) :
    ‖slotTensor (average T)‖ ≤ ‖slotTensor T‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_decomposition T]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- All ordered outer/inner spin slots are retained bijectively. In
particular this is not a count-coordinate sup norm. -/
def splitSlots (n : ℕ) : (Option (Fin n) → SpinIndex) ≃ FullIndex 1 n where
  toFun u := ((fun _ : Fin 1 => u none), u ∘ some)
  invFun s z := z.elim (s.1 0) s.2
  left_inv u := by
    funext z
    cases z <;> rfl
  right_inv s := by
    apply Prod.ext
    · funext i
      exact congrArg s.1 (Subsingleton.elim (0 : Fin 1) i)
    · rfl

theorem outerArray_norm (n : ℕ) (D : MixedInput ℂ 1 n) :
    ‖slotTensor (outerArray n D)‖ = fullNorm 1 n D := by
  apply (sq_eq_sq₀ (norm_nonneg _) (fullNorm_nonneg 1 n D)).mp
  rw [EuclideanSpace.norm_sq_eq, fullNorm_sq_eq]
  change (∑ u : Option (Fin n) → SpinIndex, ‖outerArray n D u‖ ^ 2) =
    ∑ s : FullIndex 1 n, ‖mixedComponent ℂ 1 n (onesCount s.1) (onesCount s.2) D‖ ^ 2
  exact Fintype.sum_bijective (splitSlots n) (splitSlots n).bijective _ _ (fun _ => rfl)

theorem actual_outer_projection_norm_le (n : ℕ) (D : MixedInput ℂ 1 n) :
    ‖slotTensor (average (outerArray n D))‖ ≤ fullNorm 1 n D := by
  rw [← outerArray_norm n D]
  exact average_norm_le _

end ProjectiveTwistorEinsteinGerms.FullTensorSymmetrization
end
