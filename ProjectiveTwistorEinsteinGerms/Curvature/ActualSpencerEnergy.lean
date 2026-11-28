module

public import ProjectiveTwistorEinsteinGerms.Spinor.TwoSpinHermitianDecomposition
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualSpencerEnergy

open FixedTangent Spinor NestedFreeProjection TwoSpinProjectionAlgebra
open ActualSpencerSpectralComponents ActualSpencerFullTensor ActualSpencerCompression ActualSpencerLaplacian
open TwoSpinExchangeCompression TwoSpinHermitianDecomposition

def realScalar (n : ℕ) (up : Bool) : ℝ := if up then 1 else -(n : ℝ)⁻¹
def realEigen (n m : ℕ) (l r : Bool) : ℝ := 2 * (1 - realScalar n l * realScalar m r)

theorem coe_realEigen (n m : ℕ) (l r : Bool) :
    (realEigen n m l r : ℂ) = 2 * (1 - exchangeScalar n l * exchangeScalar m r) := by
  cases l <;> cases r <;> simp [realEigen, realScalar, exchangeScalar]

theorem realEigen_pp (n m : ℕ) : realEigen n m true true = 0 := by
  simp [realEigen, realScalar]

theorem component_inner_self {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (l r : Bool) (T : BiArray ι κ) :
    inner ℂ (biTensor T) (biTensor (component l r T)) =
      inner ℂ (biTensor (component l r T)) (biTensor (component l r T)) := by
  have h := component_selfadjoint l r T (component l r T)
  have hid : component l r (component l r T) = component l r T := by
    simpa using component_action l r l r T
  rw [hid] at h
  exact h.symm

theorem matrix_energy (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (T : SpinArray n m) :
    (inner ℂ (biTensor T) (biTensor (laplacianMatrix n m T))).re =
      realEigen n m true true * ‖biTensor (component true true T)‖ ^ 2 +
      realEigen n m false true * ‖biTensor (component false true T)‖ ^ 2 +
      realEigen n m true false * ‖biTensor (component true false T)‖ ^ 2 +
      realEigen n m false false * ‖biTensor (component false false T)‖ ^ 2 := by
  have hs := congrArg (laplacianMatrix n m) (component_sum T)
  simp only [map_add, laplacian_component n m hn hm] at hs
  rw [← hs]
  simp only [biTensor_add, biTensor_smul, inner_add_right, inner_smul_right,
    component_inner_self, ← coe_realEigen, Complex.add_re, Complex.re_ofReal_mul]
  have hnorm (A : SpinArray n m) : (inner ℂ (biTensor A) (biTensor A)).re = ‖biTensor A‖ ^ 2 := by
    change RCLike.re (inner ℂ (biTensor A) (biTensor A)) = _
    exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  simp only [hnorm]

/-- Exact weighted energy of the ORIGINAL unhalved Spencer operator. -/
theorem delta_energy (n m : ℕ) (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    ‖deltaReadout n m D‖ ^ 2 =
      realEigen (n + 1) (m + 1) false true *
        ‖outerReadout (n + 1) (m + 1) (projectComponent (n + 1) (m + 1) false true D)‖ ^ 2 +
      realEigen (n + 1) (m + 1) true false *
        ‖outerReadout (n + 1) (m + 1) (projectComponent (n + 1) (m + 1) true false D)‖ ^ 2 +
      realEigen (n + 1) (m + 1) false false *
        ‖outerReadout (n + 1) (m + 1) (projectComponent (n + 1) (m + 1) false false D)‖ ^ 2 := by
  calc
    _ = (inner ℂ (deltaReadout n m D) (deltaReadout n m D)).re := by
      change _ = RCLike.re (inner ℂ (deltaReadout n m D) (deltaReadout n m D))
      exact norm_sq_eq_re_inner (𝕜 := ℂ) _
    _ = (inner ℂ (outerReadout (n + 1) (m + 1) D)
        (outerReadout (n + 1) (m + 1) (spencerLaplacian n m D))).re := by
      rw [delta_adjoint_original]
    _ = (inner ℂ (biTensor (originalArray (n + 1) (m + 1) D))
        (biTensor (laplacianMatrix (n + 1) (m + 1) (originalArray (n + 1) (m + 1) D)))).re := by
      simp only [biTensor_arrayReadout_inner, ← original_laplacian_matrix, arrayReadout_original]
    _ = _ := by
      rw [matrix_energy _ _ (Nat.succ_pos n) (Nat.succ_pos m), realEigen_pp, zero_mul, zero_add]
      simp only [← original_component_norm]

theorem projectComponent_sub (n m : ℕ) (l r : Bool) (D E : Index → MixedInput ℂ n m) :
    projectComponent n m l r (D - E) = projectComponent n m l r D - projectComponent n m l r E := by
  apply originalArray_injective n m
  simp only [originalArray_projectComponent, originalArray_sub, map_sub]

theorem outerReadout_zero (n m : ℕ) :
    outerReadout n m (0 : Index → MixedInput ℂ n m) = 0 := by
  ext x
  exact congrArg (fun T : EuclideanSpace ℂ (FullTensorHermitianNorm.FullIndex n m) => T x.2)
    (FullTensorHermitianNorm.fullTensor n m).map_zero

theorem complement_norm (n m : ℕ) (D : Index → MixedInput ℂ n m) :
    ‖outerReadout n m (D - projectComponent n m true true D)‖ ^ 2 =
      ‖outerReadout n m (projectComponent n m false true D)‖ ^ 2 +
      ‖outerReadout n m (projectComponent n m true false D)‖ ^ 2 +
      ‖outerReadout n m (projectComponent n m false false D)‖ ^ 2 := by
  have hid : projectComponent n m true true (projectComponent n m true true D) =
      projectComponent n m true true D := by
    simpa using projectComponent_action n m true true true true D
  have h := original_component_selfadjoint n m true true D (projectComponent n m true true D)
  rw [hid] at h
  rw [outerReadout_sub, norm_sub_sq (𝕜 := ℂ), ← h, ← norm_sq_eq_re_inner (𝕜 := ℂ)]
  linarith [original_norm_decomposition n m D]

theorem realEigen_mp_lower (n m : ℕ) : (8 / 5 : ℝ) ≤ realEigen n m false true := by
  have hi : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
  simp only [realEigen, realScalar, Bool.false_eq_true, ite_false, ite_true, mul_one, sub_neg_eq_add]
  linarith

theorem realEigen_pm_lower (n m : ℕ) : (8 / 5 : ℝ) ≤ realEigen n m true false := by
  have hi : 0 ≤ (m : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg m)
  simp only [realEigen, realScalar, Bool.false_eq_true, ite_false, ite_true, one_mul, sub_neg_eq_add]
  linarith

theorem realEigen_mm_lower (n m : ℕ) (hNM : 5 ≤ n * m) :
    (8 / 5 : ℝ) ≤ realEigen n m false false := by
  have hp : (5 : ℝ) ≤ (n : ℝ) * (m : ℝ) := by exact_mod_cast hNM
  have hi : 1 / ((n : ℝ) * (m : ℝ)) ≤ 1 / (5 : ℝ) :=
    one_div_le_one_div_of_le (by norm_num) hp
  have hinv : (n : ℝ)⁻¹ * (m : ℝ)⁻¹ ≤ 1 / (5 : ℝ) := by
    simpa only [one_div, mul_inv_rev, mul_comm] using hi
  simp only [realEigen, realScalar, Bool.false_eq_true, ite_false, neg_mul_neg]
  linarith

/-- Uniform full-tensor lower bound on the exact original orthogonal
complement of P++, valid at every source rank and both chiralities. -/
theorem coercive_lower_bound (n m : ℕ) (hNM : 5 ≤ (n + 1) * (m + 1))
    (D : Index → MixedInput ℂ (n + 1) (m + 1)) :
    (8 / 5 : ℝ) * ‖outerReadout (n + 1) (m + 1)
        (D - projectComponent (n + 1) (m + 1) true true D)‖ ^ 2 ≤ ‖deltaReadout n m D‖ ^ 2 := by
  rw [complement_norm, delta_energy]
  calc
    _ = (8 / 5 : ℝ) * ‖outerReadout (n + 1) (m + 1) (projectComponent (n + 1) (m + 1) false true D)‖ ^ 2 +
        (8 / 5 : ℝ) * ‖outerReadout (n + 1) (m + 1) (projectComponent (n + 1) (m + 1) true false D)‖ ^ 2 +
        (8 / 5 : ℝ) * ‖outerReadout (n + 1) (m + 1) (projectComponent (n + 1) (m + 1) false false D)‖ ^ 2 := by ring
    _ ≤ _ := add_le_add
      (add_le_add
        (mul_le_mul_of_nonneg_right (realEigen_mp_lower _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (realEigen_pm_lower _ _) (sq_nonneg _)))
      (mul_le_mul_of_nonneg_right (realEigen_mm_lower _ _ hNM) (sq_nonneg _))

theorem rank_product_ge_five (r : ℕ) : 5 ≤ (r + 4 + 1) * (r + 1) :=
  Nat.mul_le_mul (show 5 ≤ r + 4 + 1 by omega) (show 1 ≤ r + 1 by omega)

theorem positive_coercive_lower_bound (r : ℕ) (D : Index → FreePlus ℂ (r + 1)) :
    (8 / 5 : ℝ) * ‖outerReadout (r + 4 + 1) (r + 1)
      (D - projectComponent (r + 4 + 1) (r + 1) true true D)‖ ^ 2 ≤ ‖deltaReadout (r + 4) r D‖ ^ 2 :=
  coercive_lower_bound (r + 4) r (rank_product_ge_five r) D

theorem negative_coercive_lower_bound (r : ℕ) (D : Index → FreeMinus ℂ (r + 1)) :
    (8 / 5 : ℝ) * ‖outerReadout (r + 1) (r + 4 + 1)
      (D - projectComponent (r + 1) (r + 4 + 1) true true D)‖ ^ 2 ≤ ‖deltaReadout r (r + 4) D‖ ^ 2 := by
  apply coercive_lower_bound
  simpa only [Nat.mul_comm] using rank_product_ge_five r

end ProjectiveTwistorEinsteinGerms.ActualSpencerEnergy
end
