module

public import ProjectiveTwistorEinsteinGerms.Curvature.ActualSpencerAdjoint
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualSpencerKernel
public import Mathlib.Algebra.Module.Torsion.Free

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualSpencerComplementaryInverse

open FixedTangent Spinor FullTensorHermitianNorm TwoSpinProjectionAlgebra
open TwoSpinExchangeCompression
open ActualSpencerFullTensor ActualSpencerLaplacian ActualSpencerSpectralComponents
open ActualSpencerKernel ActualSpencerAdjoint

theorem projectComponent_smul (n m : ℕ) (l r : Bool) (c : ℂ) (D : Index → MixedInput ℂ n m) :
    projectComponent n m l r (c • D) = c • projectComponent n m l r D := by
  apply originalArray_injective n m
  simp only [originalArray_projectComponent, originalArray_smul, map_smul]

theorem projectComponent_add (n m : ℕ) (l r : Bool) (D E : Index → MixedInput ℂ n m) :
    projectComponent n m l r (D + E) = projectComponent n m l r D + projectComponent n m l r E := by
  apply originalArray_injective n m
  simp only [originalArray_projectComponent, originalArray_add, map_add]

theorem complement_components (n m : ℕ) (D : Index → MixedInput ℂ n m) :
    D - projectComponent n m true true D = projectComponent n m false true D +
      projectComponent n m true false D + projectComponent n m false false D := by
  apply originalArray_injective n m
  simp only [originalArray_sub, originalArray_add, originalArray_projectComponent]
  have hs := component_sum (originalArray n m D)
  funext u p
  have he := congrFun (congrFun hs u) p
  simp only [Pi.add_apply] at he
  change originalArray n m D u p - component true true (originalArray n m D) u p =
    component false true (originalArray n m D) u p + component true false (originalArray n m D) u p +
      component false false (originalArray n m D) u p
  rw [← he]
  ring

theorem MInput_smul (n m : ℕ) (c : ℂ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    MInput n m (c • D) = c • MInput n m D := by
  unfold MInput
  simp only [projectComponent_smul]
  module

theorem MInput_add (n m : ℕ) (D E : Index → MixedInput ℂ (n + 1) (m + 1)) :
    MInput n m (D + E) = MInput n m D + MInput n m E := by
  unfold MInput
  simp only [projectComponent_add]
  module

theorem scalar_mp_cancel (x : ℂ) (hx : x ≠ 0) (hs : x + 1 ≠ 0) :
    (x / (x + 1)) * (2 * (1 + x⁻¹)) = 2 := by
  have he : 1 + x⁻¹ = (x + 1) * x⁻¹ := by
    rw [add_mul, mul_inv_cancel₀ hx, one_mul]
  rw [he, div_eq_mul_inv]
  calc
    _ = (x * x⁻¹) * ((x + 1)⁻¹ * (x + 1)) * 2 := by ring
    _ = _ := by simp only [mul_inv_cancel₀ hx, inv_mul_cancel₀ hs, one_mul]

theorem scalar_mm_cancel (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (hp : x * y - 1 ≠ 0) :
    ((x * y) / (x * y - 1)) * (2 * (1 - x⁻¹ * y⁻¹)) = 2 := by
  have he : 1 - x⁻¹ * y⁻¹ = (x * y - 1) * (x * y)⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ (mul_ne_zero hx hy), one_mul, mul_inv_rev]
    ring
  rw [he, div_eq_mul_inv]
  calc
    _ = ((x * y) * (x * y)⁻¹) * ((x * y - 1)⁻¹ * (x * y - 1)) * 2 := by ring
    _ = _ := by simp only [mul_inv_cancel₀ (mul_ne_zero hx hy), inv_mul_cancel₀ hp, one_mul]

theorem MInput_laplacian (n m : ℕ) (hNM : 1 < (n + 1) * (m + 1))
    (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    MInput n m (spencerLaplacian n m D) =
      (2 : ℂ) • (D - projectComponent (n + 1) (m + 1) true true D) := by
  have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  have hn1 : ((n + 1 : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n + 1)
  have hm1 : ((m + 1 : ℕ) : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
  have hp1 : ((n + 1 : ℕ) : ℂ) * ((m + 1 : ℕ) : ℂ) ≠ 1 := by exact_mod_cast Nat.ne_of_gt hNM
  unfold MInput
  rw [projectComponent_laplacian n m false true D, projectComponent_laplacian n m true false D,
    projectComponent_laplacian n m false false D]
  simp only [exchangeScalar, Bool.false_eq_true, ite_false, ite_true, one_mul, mul_one,
    sub_neg_eq_add, neg_mul_neg, smul_smul]
  rw [scalar_mp_cancel _ hn hn1, scalar_mp_cancel _ hm hm1,
    scalar_mm_cancel _ _ hn hm (sub_ne_zero.mpr hp1), complement_components]
  module

theorem MInput_upper_zero (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    projectComponent (n + 1) (m + 1) true true (MInput n m D) = 0 := by
  unfold MInput
  simp [projectComponent_add, projectComponent_smul, projectComponent_action]

def recover (n m : ℕ) (A : EuclideanSpace ℂ (DoubleIndex n m)) :
    Index → MixedInput ℂ (n + 1) (m + 1) := MInput n m (JAdjointInput n m A)

/-- Exact complementary inverse on every original input. -/
theorem recover_delta (n m : ℕ) (hNM : 1 < (n + 1) * (m + 1))
    (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    recover n m (deltaReadout n m D) = D - projectComponent (n + 1) (m + 1) true true D := by
  have h : (2 : ℂ) • recover n m (deltaReadout n m D) =
      (2 : ℂ) • (D - projectComponent (n + 1) (m + 1) true true D) := by
    unfold recover
    rw [← MInput_smul, JAdjoint_delta, MInput_laplacian n m hNM]
  exact (smul_right_inj (show (2 : ℂ) ≠ 0 by norm_num)).mp h

theorem recover_upper_zero (n m : ℕ) (A : EuclideanSpace ℂ (DoubleIndex n m)) :
    projectComponent (n + 1) (m + 1) true true (recover n m A) = 0 :=
  MInput_upper_zero n m _

theorem JReadout_sub (n m : ℕ) (D E : Index → MixedInput ℂ (n + 1) (m + 1)) :
    JReadout n m (D - E) = JReadout n m D - JReadout n m E := by
  rw [← regroup_outerReadout n m (D - E), outerReadout_sub, map_sub,
    regroup_outerReadout, regroup_outerReadout]

theorem deltaReadout_sub (n m : ℕ) (D E : Index → MixedInput ℂ (n + 1) (m + 1)) :
    deltaReadout n m (D - E) = deltaReadout n m D - deltaReadout n m E := by
  unfold deltaReadout
  rw [JReadout_sub, map_sub]
  module

theorem delta_upper_zero (n m : ℕ) (hNM : 1 < (n + 1) * (m + 1))
    (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    deltaReadout n m (projectComponent (n + 1) (m + 1) true true D) = 0 :=
  (delta_kernel_image n m hNM _).mpr ⟨D, rfl⟩

/-- Right inverse only on the actual compatible image. No surjectivity onto
arbitrary antisymmetric sources is asserted or assumed. -/
theorem recover_right_inverse (n m : ℕ) (hNM : 1 < (n + 1) * (m + 1))
    (A : EuclideanSpace ℂ (DoubleIndex n m))
    (hA : ∃ D : Index → MixedInput ℂ (n + 1) (m + 1), deltaReadout n m D = A) :
    deltaReadout n m (recover n m A) = A := by
  rcases hA with ⟨D, rfl⟩
  rw [recover_delta n m hNM, deltaReadout_sub, delta_upper_zero n m hNM, sub_zero]

theorem recover_of_equations (n m : ℕ) (hNM : 1 < (n + 1) * (m + 1))
    (A : EuclideanSpace ℂ (DoubleIndex n m)) (D : Index → MixedInput ℂ (n + 1) (m + 1))
    (hd : deltaReadout n m D = A) (hp : projectComponent (n + 1) (m + 1) true true D = 0) :
    recover n m A = D := by
  rw [← hd, recover_delta n m hNM, hp]
  apply outerReadout_injective (n + 1) (m + 1)
  rw [outerReadout_sub, outerReadout_zero, sub_zero]

theorem positive_recover_delta (r : ℕ) (D : Index → FreePlus ℂ (r + 1)) :
    recover (r + 4) r (deltaReadout (r + 4) r D) =
      D - projectComponent (r + 4 + 1) (r + 1) true true D :=
  recover_delta (r + 4) r (rank_product_gt_one r) D

theorem negative_recover_delta (r : ℕ) (D : Index → FreeMinus ℂ (r + 1)) :
    recover r (r + 4) (deltaReadout r (r + 4) D) =
      D - projectComponent (r + 1) (r + 4 + 1) true true D := by
  apply recover_delta
  simpa only [Nat.mul_comm] using rank_product_gt_one r

end ProjectiveTwistorEinsteinGerms.ActualSpencerComplementaryInverse
end
