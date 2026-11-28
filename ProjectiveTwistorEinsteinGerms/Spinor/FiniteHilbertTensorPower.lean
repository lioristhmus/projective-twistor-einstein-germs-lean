module

public import ProjectiveTwistorEinsteinGerms.Spinor.FullTensorSlotHilbertBound
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FiniteHilbertTensorPower

open FixedTangent Spinor SpinConnectionAlgebra FullTensorSlotHilbertBound
open scoped BigOperators

abbrev Array (n : ℕ) := EuclideanSpace ℂ (Fin n → SpinIndex)

def consIndex (n : ℕ) : (Fin (n+1) → SpinIndex) ≃ SpinIndex × (Fin n → SpinIndex) where
  toFun u := (u 0, fun i => u i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv u := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> rfl
  right_inv p := by
    apply Prod.ext
    · rfl
    · rfl

theorem sum_cons {E : Type*} [AddCommMonoid E] (n : ℕ)
    (f : (Fin (n+1) → SpinIndex) → E) :
    (∑ u, f u) = ∑ b : SpinIndex, ∑ v : Fin n → SpinIndex, f (Fin.cons b v) := by
  calc
    _ = ∑ p : SpinIndex × (Fin n → SpinIndex), f ((consIndex n).symm p) :=
      Fintype.sum_equiv (consIndex n) _ _ (fun u => by simp)
    _ = _ := Fintype.sum_prod_type _

def row {n : ℕ} (T : Array (n+1)) (b : SpinIndex) : Array n :=
  WithLp.toLp 2 (fun v => T (Fin.cons b v))

theorem norm_sq_rows (n : ℕ) (T : Array (n+1)) :
    ‖T‖ ^ 2 = ∑ b : SpinIndex, ‖row T b‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, sum_cons]
  simp only [EuclideanSpace.norm_sq_eq, row]

def restApply {n : ℕ} (f : Array n → Array n) (T : Array (n+1)) : Array (n+1) :=
  WithLp.toLp 2 (fun u => f (row T (u 0)) (fun i => u i.succ))

theorem row_restApply {n : ℕ} (f : Array n → Array n) (T : Array (n+1)) (b : SpinIndex) :
    row (restApply f T) b = f (row T b) := by
  ext v
  rfl

theorem restApply_norm_le {n : ℕ} (f : Array n → Array n) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ T, ‖f T‖ ≤ C * ‖T‖) (T : Array (n+1)) : ‖restApply f T‖ ≤ C * ‖T‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  calc
    _ = ∑ b : SpinIndex, ‖f (row T b)‖ ^ 2 := by
      rw [norm_sq_rows]
      simp only [row_restApply]
    _ ≤ ∑ b : SpinIndex, (C * ‖row T b‖) ^ 2 := by
      apply Finset.sum_le_sum
      intro b _hb
      exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mpr (hf _)
    _ = C ^ 2 * (∑ b : SpinIndex, ‖row T b‖ ^ 2) := by
      simp only [mul_pow, Finset.mul_sum]
    _ = _ := by rw [← norm_sq_rows, mul_pow]

/-- Finite tensor product of independent two-dimensional transpose operators.
The Hilbert norm and every ordered index are unchanged. -/
def applyPower : (n : ℕ) → (Fin n → SpinMatrix) → Array n → Array n
  | 0, _A, T => T
  | n+1, A, T => fiberApply (consIndex n) (positiveOperator (A 0))
      (restApply (applyPower n (fun i => A i.succ)) T)

theorem applyPower_norm_le (n : ℕ) (A : Fin n → SpinMatrix) (T : Array n) :
    ‖applyPower n A T‖ ≤ (∏ i : Fin n, ‖positiveOperator (A i)‖) * ‖T‖ := by
  induction n with
  | zero => simp only [applyPower, Fin.prod_univ_zero, one_mul, le_refl]
  | succ n ih =>
    have hprod : 0 ≤ ∏ i : Fin n, ‖positiveOperator (A i.succ)‖ :=
      Finset.prod_nonneg (fun _ _ => norm_nonneg _)
    have hr := restApply_norm_le (applyPower n (fun i => A i.succ)) _ hprod
      (fun S => ih (fun i => A i.succ) S) T
    calc
      _ ≤ ‖positiveOperator (A 0)‖ *
          ‖restApply (applyPower n (fun i => A i.succ)) T‖ := fiberApply_norm_le _ _ _
      _ ≤ ‖positiveOperator (A 0)‖ * ((∏ i : Fin n, ‖positiveOperator (A i.succ)‖) * ‖T‖) :=
        mul_le_mul_of_nonneg_left hr (norm_nonneg _)
      _ = _ := by rw [Fin.prod_univ_succ, mul_assoc]

theorem applyPower_uniform_bound (n : ℕ) (A : Fin n → SpinMatrix) (T : Array n)
    (K : ℝ) (hA : ∀ i, ‖positiveOperator (A i)‖ ≤ K) :
    ‖applyPower n A T‖ ≤ K ^ n * ‖T‖ := by
  have hp : (∏ i : Fin n, ‖positiveOperator (A i)‖) ≤ ∏ _i : Fin n, K :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _hi => hA i)
  have h := (applyPower_norm_le n A T).trans (mul_le_mul_of_nonneg_right hp (norm_nonneg T))
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h

theorem applyPower_succ_apply (n : ℕ) (A : Fin (n+1) → SpinMatrix) (T : Array (n+1))
    (u : Fin (n+1) → SpinIndex) :
    applyPower (n+1) A T u = ∑ b : SpinIndex, A 0 b (u 0) *
      applyPower n (fun i => A i.succ) (row T b) (fun i => u i.succ) := by
  change positiveOperator (A 0)
    (slice (consIndex n) (restApply (applyPower n (fun i => A i.succ)) T)
      ((consIndex n) u).2) ((consIndex n) u).1 = _
  rw [positiveOperator_apply]
  rfl

/-- Exact finite component expansion, with independent matrices and independent ordered slots. -/
theorem applyPower_components (n : ℕ) (A : Fin n → SpinMatrix) (T : Array n)
    (u : Fin n → SpinIndex) :
    applyPower n A T u = ∑ v : Fin n → SpinIndex, (∏ i : Fin n, A i (v i) (u i)) * T v := by
  induction n with
  | zero =>
    simp only [applyPower, Fin.prod_univ_zero, one_mul, Fintype.sum_unique]
    apply congrArg (fun v => T v)
    exact Subsingleton.elim _ _
  | succ n ih =>
    rw [applyPower_succ_apply, sum_cons]
    apply Finset.sum_congr rfl
    intro b _hb
    rw [ih, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _hv
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, row, PiLp.toLp_apply]
    ring

end ProjectiveTwistorEinsteinGerms.FiniteHilbertTensorPower
