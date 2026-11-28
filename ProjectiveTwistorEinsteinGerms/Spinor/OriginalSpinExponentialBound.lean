module

public import ProjectiveTwistorEinsteinGerms.Spinor.OriginalSpinExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalSpinExponentialBound

open FixedTangent Spinor SpinConnectionAlgebra FullSpinGroup OriginalSpinExponential
open scoped BigOperators Matrix.Norms.Operator NNReal Nat

private theorem entry_norm_le (A : SpinMatrix) (i j : SpinIndex) : ‖A i j‖ ≤ ‖A‖ := by
  have h : ‖A i j‖₊ ≤ ‖A‖₊ := by
    rw [Matrix.linfty_opNNNorm_def]
    exact (Finset.single_le_sum (f := fun k : SpinIndex => ‖A i k‖₊)
      (fun _ _ => bot_le) (Finset.mem_univ j)).trans
        (Finset.le_sup (f := fun k : SpinIndex => ∑ l : SpinIndex, ‖A k l‖₊) (Finset.mem_univ i))
  exact_mod_cast h

private theorem matrix_norm_le (M : ℝ) (hM : 0 ≤ M) (A : SpinMatrix)
    (hA : ∀ i j, ‖A i j‖ ≤ M) : ‖A‖ ≤ 2*M := by
  let N : ℝ≥0 := ⟨M,hM⟩
  have ha : ∀ i j, ‖A i j‖₊ ≤ N := by
    intro i j
    exact_mod_cast hA i j
  have h : ‖A‖₊ ≤ 2*N := by
    rw [Matrix.linfty_opNNNorm_def]
    refine Finset.sup_le (fun i _ => ?_)
    simpa only [Fin.sum_univ_two,two_mul] using add_le_add (ha i 0) (ha i 1)
  exact_mod_cast h

/-- The true algebra series gives the norm estimate;no missing general
matrix-exponential norm theorem is assumed. The norm is local to this proof. -/
private theorem norm_exp_le (A : SpinMatrix) : ‖NormedSpace.exp A‖ ≤ Real.exp ‖A‖ := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  have hr : HasSum (fun n : ℕ => (n !⁻¹ : ℝ) * ‖A‖^n) (Real.exp ‖A‖) := by
    simpa only [smul_eq_mul,Real.exp_eq_exp_ℝ] using
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) ‖A‖
  apply hs.norm_le_of_bounded hr
  intro n
  calc
    ‖(n !⁻¹ : ℂ) • A^n‖ = (n !⁻¹ : ℝ) * ‖A^n‖ := by
      simp only [norm_smul,norm_inv,Complex.norm_natCast]
    _ ≤ (n !⁻¹ : ℝ) * ‖A‖^n :=
      mul_le_mul_of_nonneg_left (norm_pow_le A n) (by positivity)

/-- A common positive complex-time disk,before both bounded generators. -/
def timeRadius (M : ℝ) : ℝ := Real.log 2 / (2*(M+1))

theorem timeRadius_pos (M : ℝ) (hM : 0 ≤ M) : 0 < timeRadius M := by
  exact div_pos (Real.log_pos (by norm_num)) (by positivity)

theorem matrixExp_entry_bound (M : ℝ) (hM : 0 ≤ M) (A : SpinMatrix)
    (hA : ∀ i j, ‖A i j‖ ≤ M) (z : ℂ) (hz : ‖z‖ ≤ timeRadius M) (i j : SpinIndex) :
    ‖matrixExp A z i j‖ ≤ 2 := by
  have hcap : ‖z‖*‖A‖ ≤ Real.log 2 := by
    have hA' : ‖A‖ ≤ 2*(M+1) := (matrix_norm_le M hM A hA).trans (by linarith)
    calc
      _ ≤ timeRadius M * (2*(M+1)) :=
        mul_le_mul hz hA' (norm_nonneg A) (timeRadius_pos M hM).le
      _ = Real.log 2 := by
        dsimp [timeRadius]
        field_simp [ne_of_gt (by positivity : 0 < M+1)]
  calc
    _ ≤ ‖matrixExp A z‖ := entry_norm_le _ i j
    _ ≤ Real.exp (‖z‖*‖A‖) := by
      simpa only [matrixExp,norm_smul] using norm_exp_le (z • A)
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hcap
    _ = 2 := Real.exp_log (by norm_num)

/-- BOTH genuine Spin factors have ONE closed time bound. No tracefree,
unitarity or output-convergence premise is used in the exponential estimate. -/
theorem spinExp_entries_bound (M : ℝ) (hM : 0 ≤ M) (D E : SpinMatrix)
    (hD : TraceFree D) (hE : TraceFree E)
    (hd : ∀ i j, ‖D i j‖ ≤ M) (he : ∀ i j, ‖E i j‖ ≤ M)
    (z : ℂ) (hz : ‖z‖ ≤ timeRadius M) (i j : SpinIndex) :
    ‖(spinExp D E hD hE z).1 i j‖ ≤ 2 ∧ ‖(spinExp D E hD hE z).2 i j‖ ≤ 2 :=
  ⟨matrixExp_entry_bound M hM D hd z hz i j,matrixExp_entry_bound M hM E he z hz i j⟩

end ProjectiveTwistorEinsteinGerms.OriginalSpinExponentialBound
