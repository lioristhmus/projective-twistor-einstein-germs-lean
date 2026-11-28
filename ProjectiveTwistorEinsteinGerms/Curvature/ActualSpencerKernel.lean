module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualSpencerSpectralComponents
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualSpencerKernel

open FixedTangent Spinor FullTensorHermitianNorm TwoSpinExchangeCompression
open TwoSpinProjectionAlgebra ActualSpencerFullTensor ActualSpencerLaplacian
open ActualSpencerSpectralComponents

/-- The P++ in the kernel theorem is exactly the previously accepted
normalized two-spin average, with its original factorial normalization. -/
theorem fully_upper_average (n m : ℕ) (D : Index → MixedInput ℂ n m) :
    originalArray n m (projectComponent n m true true D) =
      NestedFreeProjection.average (originalArray n m D) := by
  rw [originalArray_projectComponent]
  funext u p
  exact (OuterSpinSymmetrization.nested_average_eq (originalArray n m D) u p).symm

theorem matrix_component (n m : ℕ) (hn : 0 < n) (hm : 0 < m)
    (l r : Bool) (T : SpinArray n m) :
    component l r (laplacianMatrix n m T) =
      (2 * (1 - exchangeScalar n l * exchangeScalar m r)) • component l r T := by
  have hs := congrArg (laplacianMatrix n m) (component_sum T)
  simp only [map_add, laplacian_component n m hn hm] at hs
  rw [← hs]
  simp only [map_add, map_smul, component_action]
  cases l <;> cases r <;> simp [exchangeScalar]

theorem projectComponent_laplacian (n m : ℕ) (l r : Bool)
    (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    projectComponent (n + 1) (m + 1) l r (spencerLaplacian n m D) =
      (2 * (1 - exchangeScalar (n + 1) l * exchangeScalar (m + 1) r)) •
        projectComponent (n + 1) (m + 1) l r D := by
  apply originalArray_injective (n + 1) (m + 1)
  simp only [originalArray_projectComponent, original_laplacian_matrix, originalArray_smul]
  exact matrix_component _ _ (Nat.succ_pos n) (Nat.succ_pos m) l r _

theorem projectComponent_zero (n m : ℕ) (l r : Bool) :
    projectComponent n m l r (0 : Index → MixedInput ℂ n m) = 0 := by
  apply originalArray_injective n m
  simp only [originalArray_projectComponent, originalArray_zero, map_zero]

theorem outerReadout_zero (n m : ℕ) :
    outerReadout n m (0 : Index → MixedInput ℂ n m) = 0 := by
  ext x
  exact congrArg (fun T : EuclideanSpace ℂ (FullIndex n m) => T x.2) (fullTensor n m).map_zero

theorem delta_zero_iff_laplacian_zero (n m : ℕ)
    (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    deltaReadout n m D = 0 ↔ spencerLaplacian n m D = 0 := by
  constructor
  · intro hd
    have h := spencerLaplacian_unique n m D 0 (fun E => by
      rw [hd, inner_zero_right, outerReadout_zero, inner_zero_right])
    exact h.symm
  · intro hl
    have h := delta_adjoint_original n m D D
    rw [hl, outerReadout_zero, inner_zero_right] at h
    exact inner_self_eq_zero.mp h

theorem eigen_upper_lower_ne_zero (N : ℕ) (hN : 0 < N) :
    (2 : ℂ) * (1 + (N : ℂ)⁻¹) ≠ 0 := by
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hs : (N : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero N
  have he : (2 : ℂ) * (1 + (N : ℂ)⁻¹) = 2 * (((N : ℂ) + 1) / (N : ℂ)) := by
    field_simp [hn]
  rw [he]
  exact mul_ne_zero (by norm_num) (div_ne_zero hs hn)

theorem eigen_lower_lower_ne_zero (N M : ℕ) (hN : 0 < N) (hM : 0 < M) (hNM : 1 < N * M) :
    (2 : ℂ) * (1 - (N : ℂ)⁻¹ * (M : ℂ)⁻¹) ≠ 0 := by
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  have hm : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hM)
  have hp : (N : ℂ) * (M : ℂ) ≠ 0 := mul_ne_zero hn hm
  have hp1 : (N : ℂ) * (M : ℂ) ≠ 1 := by exact_mod_cast Nat.ne_of_gt hNM
  have he : (2 : ℂ) * (1 - (N : ℂ)⁻¹ * (M : ℂ)⁻¹) =
      2 * (((N : ℂ) * (M : ℂ) - 1) / ((N : ℂ) * (M : ℂ))) := by
    field_simp [hn, hm]
  rw [he]
  exact mul_ne_zero (by norm_num) (div_ne_zero (sub_ne_zero.mpr hp1) hp)

/-- The actual Laplacian kernel is exactly its fully upper component. The
product condition excludes the case of one inner slot in each spin factor. -/
theorem laplacian_kernel_fixed (n m : ℕ) (hNM : 1 < (n + 1) * (m + 1))
    (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    spencerLaplacian n m D = 0 ↔ D = projectComponent (n + 1) (m + 1) true true D := by
  constructor
  · intro hl
    have hmp : projectComponent (n + 1) (m + 1) false true D = 0 := by
      have h := projectComponent_laplacian n m false true D
      rw [hl, projectComponent_zero] at h
      have he : (2 * (1 + ((n + 1 : ℕ) : ℂ)⁻¹)) •
          projectComponent (n + 1) (m + 1) false true D = 0 := by
        simpa [exchangeScalar] using h.symm
      exact (smul_eq_zero.mp he).resolve_left (eigen_upper_lower_ne_zero _ (Nat.succ_pos n))
    have hpm : projectComponent (n + 1) (m + 1) true false D = 0 := by
      have h := projectComponent_laplacian n m true false D
      rw [hl, projectComponent_zero] at h
      have he : (2 * (1 + ((m + 1 : ℕ) : ℂ)⁻¹)) •
          projectComponent (n + 1) (m + 1) true false D = 0 := by
        simpa [exchangeScalar] using h.symm
      exact (smul_eq_zero.mp he).resolve_left (eigen_upper_lower_ne_zero _ (Nat.succ_pos m))
    have hmm : projectComponent (n + 1) (m + 1) false false D = 0 := by
      have h := projectComponent_laplacian n m false false D
      rw [hl, projectComponent_zero] at h
      have he : (2 * (1 - ((n + 1 : ℕ) : ℂ)⁻¹ * ((m + 1 : ℕ) : ℂ)⁻¹)) •
          projectComponent (n + 1) (m + 1) false false D = 0 := by
        simpa [exchangeScalar] using h.symm
      exact (smul_eq_zero.mp he).resolve_left
        (eigen_lower_lower_ne_zero _ _ (Nat.succ_pos n) (Nat.succ_pos m) hNM)
    have hs := projectComponent_sum (n + 1) (m + 1) D
    rw [hmp, hpm, hmm, add_zero, add_zero, add_zero] at hs
    exact hs.symm
  · intro h
    rw [h, eigen_pp]

theorem delta_kernel_fixed (n m : ℕ) (hNM : 1 < (n + 1) * (m + 1))
    (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    deltaReadout n m D = 0 ↔ D = projectComponent (n + 1) (m + 1) true true D := by
  rw [delta_zero_iff_laplacian_zero, laplacian_kernel_fixed n m hNM]

theorem delta_kernel_image (n m : ℕ) (hNM : 1 < (n + 1) * (m + 1))
    (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    deltaReadout n m D = 0 ↔ ∃ E : Index → MixedInput ℂ (n + 1) (m + 1),
      projectComponent (n + 1) (m + 1) true true E = D := by
  rw [delta_kernel_fixed n m hNM]
  constructor
  · intro h
    exact ⟨D, h.symm⟩
  · rintro ⟨E, rfl⟩
    simpa using (projectComponent_action (n + 1) (m + 1) true true true true E).symm

theorem rank_product_gt_one (r : ℕ) : 1 < (r + 4 + 1) * (r + 1) := by
  have h := Nat.mul_le_mul (show 5 ≤ r + 4 + 1 by omega) (show 1 ≤ r + 1 by omega)
  omega

theorem delta_positive_kernel (r : ℕ) (D : Index → FreePlus ℂ (r + 1)) :
    deltaReadout (r + 4) r D = 0 ↔ ∃ E : Index → FreePlus ℂ (r + 1),
      projectComponent (r + 4 + 1) (r + 1) true true E = D :=
  delta_kernel_image (r + 4) r (rank_product_gt_one r) D

theorem delta_negative_kernel (r : ℕ) (D : Index → FreeMinus ℂ (r + 1)) :
    deltaReadout r (r + 4) D = 0 ↔ ∃ E : Index → FreeMinus ℂ (r + 1),
      projectComponent (r + 1) (r + 4 + 1) true true E = D := by
  apply delta_kernel_image
  simpa only [Nat.mul_comm] using rank_product_gt_one r

end ProjectiveTwistorEinsteinGerms.ActualSpencerKernel
end
