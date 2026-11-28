module

public import ProjectiveTwistorEinsteinGerms.Spinor.FullTensorHermitianNorm
public import ProjectiveTwistorEinsteinGerms.Spinor.TwoSpinSlotAction
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FullTensorSlotHilbertBound

open FixedTangent Spinor SpinConnectionAlgebra TwoSpinSlotAction
open scoped BigOperators

variable {J K : Type*} [Fintype J] [Fintype K]

/-- A genuine two-dimensional Hilbert slice of the FULL ordered tensor. -/
def slice (e : J ≃ SpinIndex × K) (T : EuclideanSpace ℂ J) (k : K) :
    EuclideanSpace ℂ SpinIndex := WithLp.toLp 2 (fun b => T (e.symm (b,k)))

theorem norm_sq_slices (e : J ≃ SpinIndex × K) (T : EuclideanSpace ℂ J) :
    ‖T‖ ^ 2 = ∑ k : K, ‖slice e T k‖ ^ 2 := by
  calc
    _ = ∑ j : J, ‖T j‖ ^ 2 := EuclideanSpace.norm_sq_eq T
    _ = ∑ p : SpinIndex × K, ‖T (e.symm p)‖ ^ 2 :=
      Fintype.sum_equiv e _ _ (fun j => by simp)
    _ = ∑ k : K, ∑ b : SpinIndex, ‖T (e.symm (b,k))‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = _ := by simp only [EuclideanSpace.norm_sq_eq, slice]

def fiberApply (e : J ≃ SpinIndex × K)
    (L : EuclideanSpace ℂ SpinIndex →L[ℂ] EuclideanSpace ℂ SpinIndex)
    (T : EuclideanSpace ℂ J) : EuclideanSpace ℂ J :=
  WithLp.toLp 2 (fun j => L (slice e T (e j).2) (e j).1)

omit [Fintype J] [Fintype K] in
theorem slice_fiberApply (e : J ≃ SpinIndex × K)
    (L : EuclideanSpace ℂ SpinIndex →L[ℂ] EuclideanSpace ℂ SpinIndex)
    (T : EuclideanSpace ℂ J) (k : K) :
    slice e (fiberApply e L T) k = L (slice e T k) := by
  ext b
  simp only [slice, fiberApply, PiLp.toLp_apply, Equiv.apply_symm_apply]

/-- Tensoring with the identity on all other ordered slots costs no dimension factor. -/
theorem fiberApply_norm_le (e : J ≃ SpinIndex × K)
    (L : EuclideanSpace ℂ SpinIndex →L[ℂ] EuclideanSpace ℂ SpinIndex)
    (T : EuclideanSpace ℂ J) : ‖fiberApply e L T‖ ≤ ‖L‖ * ‖T‖ := by
  have hsq : ‖fiberApply e L T‖ ^ 2 ≤ (‖L‖ * ‖T‖) ^ 2 := by
    calc
      _ = ∑ k : K, ‖L (slice e T k)‖ ^ 2 := by
        rw [norm_sq_slices e]
        simp only [slice_fiberApply]
      _ ≤ ∑ k : K, (‖L‖ * ‖slice e T k‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro k _hk
        exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
          (L.le_opNorm _)
      _ = ‖L‖ ^ 2 * (∑ k : K, ‖slice e T k‖ ^ 2) := by
        simp only [mul_pow, Finset.mul_sum]
      _ = _ := by rw [← norm_sq_slices e, mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- Positive changed-frame insertion is A-transpose on the two-dimensional Hilbert space.
The active dual generator is its negative, a separate sign bridge. -/
def positiveOperator (A : SpinMatrix) :
    EuclideanSpace ℂ SpinIndex →L[ℂ] EuclideanSpace ℂ SpinIndex :=
  (Matrix.toEuclideanLin A.transpose).toContinuousLinearMap

theorem positiveOperator_apply (A : SpinMatrix) (x : EuclideanSpace ℂ SpinIndex)
    (a : SpinIndex) : positiveOperator A x a = ∑ b : SpinIndex, A b a * x b := rfl

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

abbrev Tensor (ι κ : Type*) [Fintype ι] [Fintype κ] :=
  EuclideanSpace ℂ ((ι → SpinIndex) × (κ → SpinIndex))

def leftIndexEquiv (s : ι) : ((ι → SpinIndex) × (κ → SpinIndex)) ≃
    SpinIndex × (({j : ι // j ≠ s} → SpinIndex) × (κ → SpinIndex)) :=
  ((Equiv.funSplitAt s SpinIndex).prodCongr (Equiv.refl (κ → SpinIndex))).trans
    (Equiv.prodAssoc _ _ _)

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem leftIndexEquiv_replace (s : ι) (u : ι → SpinIndex) (p : κ → SpinIndex)
    (b : SpinIndex) :
    (leftIndexEquiv (κ := κ) s).symm (b,((leftIndexEquiv s) (u,p)).2) =
      (Function.update u s b,p) := by
  apply Prod.ext
  · funext j
    by_cases hj : j = s
    · subst j
      simp [leftIndexEquiv, Equiv.funSplitAt, Equiv.piSplitAt]
    · simp [leftIndexEquiv, Equiv.funSplitAt, Equiv.piSplitAt, hj]
  · rfl

def rightIndexEquiv (s : κ) : ((ι → SpinIndex) × (κ → SpinIndex)) ≃
    SpinIndex × (({j : κ // j ≠ s} → SpinIndex) × (ι → SpinIndex)) :=
  (Equiv.prodComm _ _).trans (leftIndexEquiv (κ := ι) s)

omit [Fintype ι] [Fintype κ] [DecidableEq ι] in
theorem rightIndexEquiv_replace (s : κ) (u : ι → SpinIndex) (p : κ → SpinIndex)
    (b : SpinIndex) :
    (rightIndexEquiv (ι := ι) s).symm (b,((rightIndexEquiv s) (u,p)).2) =
      (u,Function.update p s b) := by
  have h := leftIndexEquiv_replace s p u b
  exact congrArg Prod.swap h

def leftSlot (A : SpinMatrix) (s : ι) (T : Tensor ι κ) : Tensor ι κ :=
  fiberApply (leftIndexEquiv s) (positiveOperator A) T

def rightSlot (A : SpinMatrix) (s : κ) (T : Tensor ι κ) : Tensor ι κ :=
  fiberApply (rightIndexEquiv s) (positiveOperator A) T

omit [DecidableEq κ] in
theorem leftSlot_apply (A : SpinMatrix) (s : ι) (T : Tensor ι κ)
    (u : ι → SpinIndex) (p : κ → SpinIndex) :
    leftSlot A s T (u,p) = ∑ b : SpinIndex, A b (u s) * T (Function.update u s b,p) := by
  change positiveOperator A (slice (leftIndexEquiv s) T ((leftIndexEquiv s) (u,p)).2)
    ((leftIndexEquiv s) (u,p)).1 = _
  rw [positiveOperator_apply]
  change (∑ b : SpinIndex, A b (u s) *
    T ((leftIndexEquiv s).symm (b,((leftIndexEquiv s) (u,p)).2))) = _
  simp only [leftIndexEquiv_replace]

omit [DecidableEq ι] in
theorem rightSlot_apply (A : SpinMatrix) (s : κ) (T : Tensor ι κ)
    (u : ι → SpinIndex) (p : κ → SpinIndex) :
    rightSlot A s T (u,p) = ∑ b : SpinIndex, A b (p s) * T (u,Function.update p s b) := by
  change positiveOperator A (slice (rightIndexEquiv s) T ((rightIndexEquiv s) (u,p)).2)
    ((rightIndexEquiv s) (u,p)).1 = _
  rw [positiveOperator_apply]
  change (∑ b : SpinIndex, A b (p s) *
    T ((rightIndexEquiv s).symm (b,((rightIndexEquiv s) (u,p)).2))) = _
  simp only [rightIndexEquiv_replace]

theorem leftSlot_norm_le (A : SpinMatrix) (s : ι) (T : Tensor ι κ) :
    ‖leftSlot A s T‖ ≤ ‖positiveOperator A‖ * ‖T‖ :=
  fiberApply_norm_le _ _ _

theorem rightSlot_norm_le (A : SpinMatrix) (s : κ) (T : Tensor ι κ) :
    ‖rightSlot A s T‖ ≤ ‖positiveOperator A‖ * ‖T‖ :=
  fiberApply_norm_le _ _ _

def tensorAction (A B : SpinMatrix) (T : Tensor ι κ) : Tensor ι κ :=
  (∑ s : ι, leftSlot A s T) + ∑ s : κ, rightSlot B s T

theorem tensorAction_apply (A B : SpinMatrix) (T : Tensor ι κ)
    (u : ι → SpinIndex) (p : κ → SpinIndex) :
    tensorAction A B T (u,p) = action A B (fun v w => T (v,w)) u p := by
  let ev : Tensor ι κ →ₗ[ℂ] ℂ := PiLp.projₗ 2 (fun _ => ℂ) (u,p)
  change ev (∑ s : ι, leftSlot A s T) + ev (∑ s : κ, rightSlot B s T) = _
  rw [map_sum, map_sum]
  change (∑ s : ι, leftSlot A s T (u,p)) + (∑ s : κ, rightSlot B s T (u,p)) = _
  simp only [leftSlot_apply, rightSlot_apply]
  rfl

/-- ALL ordered slots, including their full multiplicity, in the original Hilbert norm. -/
theorem tensorAction_norm_le (A B : SpinMatrix) (T : Tensor ι κ) :
    ‖tensorAction A B T‖ ≤
      ((Fintype.card ι : ℝ) * ‖positiveOperator A‖ +
        (Fintype.card κ : ℝ) * ‖positiveOperator B‖) * ‖T‖ := by
  calc
    _ ≤ ‖∑ s : ι, leftSlot A s T‖ + ‖∑ s : κ, rightSlot B s T‖ := norm_add_le _ _
    _ ≤ (∑ s : ι, ‖leftSlot A s T‖) + ∑ s : κ, ‖rightSlot B s T‖ :=
      add_le_add (norm_sum_le _ _) (norm_sum_le _ _)
    _ ≤ (∑ _s : ι, ‖positiveOperator A‖ * ‖T‖) +
        ∑ _s : κ, ‖positiveOperator B‖ * ‖T‖ :=
      add_le_add (Finset.sum_le_sum (fun s _hs => leftSlot_norm_le A s T))
        (Finset.sum_le_sum (fun s _hs => rightSlot_norm_le B s T))
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end ProjectiveTwistorEinsteinGerms.FullTensorSlotHilbertBound
