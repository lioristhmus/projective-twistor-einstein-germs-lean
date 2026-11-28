module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Actual finite nonzero-frequency moment inverse

The row order is the derivative order, so the source moment matrix is the
transpose of mathlib's Vandermonde matrix. No exponential derivative theorem
or analytic wave realization is asserted here.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FiniteMoments

open scoped BigOperators

def matrix (N : ℕ) (τ : Fin (N + 1) → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  (Matrix.vandermonde (fun l => Complex.I * (τ l : ℂ))).transpose

theorem matrix_apply (N : ℕ) (τ : Fin (N + 1) → ℝ) (j l : Fin (N + 1)) :
    matrix N τ j l = (Complex.I * (τ l : ℂ)) ^ j.val := rfl

theorem det_matrix_ne_zero (N : ℕ) (τ : Fin (N + 1) → ℝ) (hτ : Function.Injective τ) :
    (matrix N τ).det ≠ 0 := by
  rw [matrix, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
  intro a b h
  exact hτ (Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero h))

def coefficients (N : ℕ) (τ : Fin (N + 1) → ℝ) (r l : Fin (N + 1)) : ℂ :=
  (matrix N τ)⁻¹ l r

theorem moment_recovery (N : ℕ) (τ : Fin (N + 1) → ℝ) (hτ : Function.Injective τ)
    (j r : Fin (N + 1)) :
    ∑ l, (Complex.I * (τ l : ℂ)) ^ j.val * coefficients N τ r l =
      if j = r then 1 else 0 := by
  have hm := Matrix.mul_nonsing_inv (matrix N τ)
    (isUnit_iff_ne_zero.mpr (det_matrix_ne_zero N τ hτ))
  have he := congrArg (fun M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ => M j r) hm
  simpa only [Matrix.mul_apply, Matrix.one_apply, matrix_apply, coefficients] using he

def sourceFrequency (N : ℕ) (l : Fin (N + 1)) : ℝ := ((l.val + 1 : ℕ) : ℝ)

theorem sourceFrequency_ne_zero (N : ℕ) (l : Fin (N + 1)) : sourceFrequency N l ≠ 0 := by
  change ((l.val + 1 : ℕ) : ℝ) ≠ 0
  exact_mod_cast Nat.succ_ne_zero l.val

theorem sourceFrequency_injective (N : ℕ) : Function.Injective (sourceFrequency N) := by
  intro a b h
  have he : a.val + 1 = b.val + 1 := Nat.cast_injective h
  exact Fin.ext (Nat.add_right_cancel he)

def sourceCoefficients (N : ℕ) (r l : Fin (N + 1)) : ℂ :=
  coefficients N (sourceFrequency N) r l

theorem sourceMoment_recovery (N : ℕ) (j r : Fin (N + 1)) :
    ∑ l, (Complex.I * (sourceFrequency N l : ℂ)) ^ j.val * sourceCoefficients N r l =
      if j = r then 1 else 0 :=
  moment_recovery N (sourceFrequency N) (sourceFrequency_injective N) j r

end ProjectiveTwistorEinsteinGerms.FiniteMoments
