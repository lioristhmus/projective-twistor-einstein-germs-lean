module

public import ProjectiveTwistorEinsteinGerms.Spinor.ActualBiTensorSelection
public import ProjectiveTwistorEinsteinGerms.Spinor.AveragedTensorDiagonal
public import ProjectiveTwistorEinsteinGerms.Spinor.FullTensorHermitianNorm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.TensorUpperIsometry

open FixedTangent Spinor FullTensorHermitianNorm
open TensorSlotDiagonal ActualTensorSlotDiagonal BiTensorDiagonal ActualBiTensorSelection
open AveragedTensorDiagonal
open scoped BigOperators

theorem sum_cons {R : Type*} [AddCommMonoid R] (n : ℕ)
    (P : (Fin (n + 1) → SpinIndex) → R) :
    (∑ s, P s) = ∑ a : SpinIndex, ∑ s : Fin n → SpinIndex, P (Fin.cons a s) := by
  calc
    _ = ∑ z : SpinIndex × (Fin n → SpinIndex), P ((splitFirst n).symm z) :=
      (Fintype.sum_bijective (splitFirst n).symm (splitFirst n).symm.bijective _ _ (fun _ => rfl)).symm
    _ = _ := Fintype.sum_prod_type _

def leftUpper (n m : ℕ) (U : MixedInput ℂ (n + 1) m) (a : SpinIndex) : MixedInput ℂ n m :=
  selectedLeft (n + 1) m [a] U

def rightUpper (n m : ℕ) (U : MixedInput ℂ n (m + 1)) (a : SpinIndex) : MixedInput ℂ n m :=
  selectedRight n (m + 1) [a] U

theorem leftUpper_components (n m : ℕ) (U : MixedInput ℂ (n + 1) m) (a : SpinIndex)
    (s : Fin n → SpinIndex) (t : Fin m → SpinIndex) :
    tensorArray n m (leftUpper n m U a) s t = tensorArray (n + 1) m U (Fin.cons a s) t := by
  exact selectedLeft_components (n + 1) m [a] U s t

theorem rightUpper_components (n m : ℕ) (U : MixedInput ℂ n (m + 1)) (a : SpinIndex)
    (s : Fin n → SpinIndex) (t : Fin m → SpinIndex) :
    tensorArray n m (rightUpper n m U a) s t = tensorArray n (m + 1) U s (Fin.cons a t) := by
  exact selectedRight_components n (m + 1) [a] U s t

/-- The original upper inclusion is the degree-normalized single derivative,
since the falling factorial at one selected slot is exactly n+1. -/
theorem joint_leftUpper (n m : ℕ) (U : MixedInput ℂ (n + 1) m) (a : SpinIndex) :
    jointDiagonal n m (leftUpper n m U a) =
      BiTensorDifferentiation.leftNormalized (n + 1) [a] (jointDiagonal (n + 1) m U) :=
  (joint_left_normalized (n + 1) m [a] U (by simp)).symm

theorem joint_rightUpper (n m : ℕ) (U : MixedInput ℂ n (m + 1)) (a : SpinIndex) :
    jointDiagonal n m (rightUpper n m U a) =
      BiTensorDifferentiation.rightNormalized (m + 1) [a] (jointDiagonal n (m + 1) U) :=
  (joint_right_normalized n (m + 1) [a] U (by simp)).symm

theorem leftUpper_energy (n m : ℕ) (U : MixedInput ℂ (n + 1) m) :
    (∑ a : SpinIndex, fullNorm n m (leftUpper n m U a) ^ 2) = fullNorm (n + 1) m U ^ 2 := by
  simp_rw [fullNorm_sq_eq, Fintype.sum_prod_type]
  change (∑ a : SpinIndex, ∑ s : Fin n → SpinIndex, ∑ t : Fin m → SpinIndex,
    ‖tensorArray n m (leftUpper n m U a) s t‖ ^ 2) =
      ∑ s : Fin (n + 1) → SpinIndex, ∑ t : Fin m → SpinIndex, ‖tensorArray (n + 1) m U s t‖ ^ 2
  simp_rw [leftUpper_components]
  rw [sum_cons n]

theorem rightUpper_energy (n m : ℕ) (U : MixedInput ℂ n (m + 1)) :
    (∑ a : SpinIndex, fullNorm n m (rightUpper n m U a) ^ 2) = fullNorm n (m + 1) U ^ 2 := by
  simp_rw [fullNorm_sq_eq, Fintype.sum_prod_type]
  change (∑ a : SpinIndex, ∑ s : Fin n → SpinIndex, ∑ t : Fin m → SpinIndex,
    ‖tensorArray n m (rightUpper n m U a) s t‖ ^ 2) =
      ∑ s : Fin n → SpinIndex, ∑ t : Fin (m + 1) → SpinIndex, ‖tensorArray n (m + 1) U s t‖ ^ 2
  simp_rw [rightUpper_components]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  exact (sum_cons m (fun t => ‖tensorArray n (m + 1) U s t‖ ^ 2)).symm

def leftUpperReadout (n m : ℕ) (U : MixedInput ℂ (n + 1) m) :
    EuclideanSpace ℂ (SpinIndex × FullIndex n m) :=
  WithLp.toLp 2 (fun x => fullTensor n m (leftUpper n m U x.1) x.2)

def rightUpperReadout (n m : ℕ) (U : MixedInput ℂ n (m + 1)) :
    EuclideanSpace ℂ (SpinIndex × FullIndex n m) :=
  WithLp.toLp 2 (fun x => fullTensor n m (rightUpper n m U x.1) x.2)

theorem leftUpperReadout_norm_sq (n m : ℕ) (U : MixedInput ℂ (n + 1) m) :
    ‖leftUpperReadout n m U‖ ^ 2 = fullNorm (n + 1) m U ^ 2 := by
  calc
    _ = ∑ a : SpinIndex, fullNorm n m (leftUpper n m U a) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      exact (EuclideanSpace.norm_sq_eq (fullTensor n m (leftUpper n m U a))).symm
    _ = _ := leftUpper_energy n m U

theorem rightUpperReadout_norm_sq (n m : ℕ) (U : MixedInput ℂ n (m + 1)) :
    ‖rightUpperReadout n m U‖ ^ 2 = fullNorm n (m + 1) U ^ 2 := by
  calc
    _ = ∑ a : SpinIndex, fullNorm n m (rightUpper n m U a) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      exact (EuclideanSpace.norm_sq_eq (fullTensor n m (rightUpper n m U a))).symm
    _ = _ := rightUpper_energy n m U

theorem leftUpper_isometry (n m : ℕ) (U : MixedInput ℂ (n + 1) m) :
    ‖leftUpperReadout n m U‖ = fullNorm (n + 1) m U :=
  (sq_eq_sq₀ (norm_nonneg _) (fullNorm_nonneg _ _ _)).mp (leftUpperReadout_norm_sq n m U)

theorem rightUpper_isometry (n m : ℕ) (U : MixedInput ℂ n (m + 1)) :
    ‖rightUpperReadout n m U‖ = fullNorm n (m + 1) U :=
  (sq_eq_sq₀ (norm_nonneg _) (fullNorm_nonneg _ _ _)).mp (rightUpperReadout_norm_sq n m U)

end ProjectiveTwistorEinsteinGerms.TensorUpperIsometry
end
