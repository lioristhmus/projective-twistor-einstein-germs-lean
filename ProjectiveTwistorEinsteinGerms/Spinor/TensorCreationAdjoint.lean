module

public import ProjectiveTwistorEinsteinGerms.Spinor.TensorAverageAdjoint
public import ProjectiveTwistorEinsteinGerms.Spinor.TensorUpperIsometry

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.TensorCreationAdjoint

open FixedTangent Spinor MvPolynomial FullTensorHermitianNorm NormalizedFreeIndexPolynomial
open TensorSlotDiagonal ActualTensorSlotDiagonal BiTensorDiagonal AveragedTensorDiagonal
open TensorProductNorm TensorAverageAdjoint TensorUpperIsometry
open scoped BigOperators

/-- Insert one basis covector before the existing input, and average ONLY
the free outputs using the original factorial projection. -/
def rawCreate (n m : ℕ) (U : MixedInput ℂ n m) (b : SpinIndex) : TensorArray (n + 1) m :=
  fun s t => if s 0 = b then tensorArray n m U (Fin.tail s) t else 0

def create (n m : ℕ) (U : MixedInput ℂ n m) (b : SpinIndex) : MixedInput ℂ (n + 1) m :=
  averagedTensor (n + 1) m (rawCreate n m U b)

theorem diagonal_create (n : ℕ) (T : Components n) (b : SpinIndex) :
    diagonal (n + 1) (fun s => if s 0 = b then T (Fin.tail s) else 0) = X b * diagonal n T := by
  rw [diagonal]
  simp only [Fin.cons_zero, Fin.tail_cons]
  rw [Finset.sum_eq_single b]
  · simp
  · intro a _ hab
    simp [hab, diagonal_expansion]
  · simp

theorem joint_create (n m : ℕ) (U : MixedInput ℂ n m) (b : SpinIndex) :
    jointDiagonal (n + 1) m (create n m U b) = C (X b) * jointDiagonal n m U := by
  calc
    _ = arrayDiagonal (n + 1) m (rawCreate n m U b) := joint_averagedTensor _ _ _
    _ = diagonalOver m (fun t => X b * diagonal n (leftComponents n m U t)) := by
      rw [arrayDiagonal_as_rows]
      apply congrArg (diagonalOver m)
      funext t
      exact diagonal_create n (leftComponents n m U t) b
    _ = _ := by
      simp only [diagonalOver, jointDiagonal, Finset.mul_sum, C_mul_monomial]

theorem rawCreate_inner (n m : ℕ) (U : MixedInput ℂ n m)
    (V : MixedInput ℂ (n + 1) m) (b : SpinIndex) :
    inner ℂ (arrayReadout (n + 1) m (rawCreate n m U b)) (fullTensor (n + 1) m V) =
      inner ℂ (fullTensor n m U) (fullTensor n m (leftUpper n m V b)) := by
  change (∑ x : FullIndex (n + 1) m,
      inner ℂ (rawCreate n m U b x.1 x.2) (tensorArray (n + 1) m V x.1 x.2)) =
    ∑ x : FullIndex n m, inner ℂ (tensorArray n m U x.1 x.2)
      (tensorArray n m (leftUpper n m V b) x.1 x.2)
  simp only [Fintype.sum_prod_type]
  rw [sum_cons n]
  rw [Finset.sum_eq_single b]
  · simp only [rawCreate, Fin.cons_zero, Fin.tail_cons, ite_true, leftUpper_components]
  · intro a _ hab
    simp [rawCreate, hab]
  · simp

/-- True Hermitian adjunction between the original averaged insertion
and actual normalized single-slot upper selection, at every rank. -/
theorem create_adjoint (n m : ℕ) (U : MixedInput ℂ n m)
    (V : MixedInput ℂ (n + 1) m) (b : SpinIndex) :
    inner ℂ (fullTensor (n + 1) m (create n m U b)) (fullTensor (n + 1) m V) =
      inner ℂ (fullTensor n m U) (fullTensor n m (leftUpper n m V b)) := by
  rw [create, averagedTensor_inner]
  exact rawCreate_inner n m U V b

end ProjectiveTwistorEinsteinGerms.TensorCreationAdjoint
end
