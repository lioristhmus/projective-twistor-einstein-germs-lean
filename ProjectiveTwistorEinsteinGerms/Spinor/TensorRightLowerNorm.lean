module

public import ProjectiveTwistorEinsteinGerms.Spinor.TensorLowerNorm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.TensorRightLowerNorm

open FixedTangent Spinor MvPolynomial TensorProduct FullTensorHermitianNorm
open TensorSlotDiagonal BiTensorDiagonal AveragedTensorDiagonal TensorAverageAdjoint
open TensorProductNorm TensorUpperIsometry TensorCreationAdjoint TensorLowerNorm
open scoped BigOperators

def swap (n m : ℕ) (U : MixedInput ℂ n m) : MixedInput ℂ m n :=
  TensorProduct.comm ℂ (symmetricForms ℂ n) (symmetricForms ℂ m) U

theorem swap_components (n m : ℕ) (U : MixedInput ℂ n m)
    (s : Fin n → SpinIndex) (t : Fin m → SpinIndex) :
    tensorArray m n (swap n m U) t s = tensorArray n m U s t :=
  mixedComponent_comm ℂ n m U (onesCount s) (onesCount t)

theorem fullNorm_swap (n m : ℕ) (U : MixedInput ℂ n m) :
    fullNorm m n (swap n m U) = fullNorm n m U := by
  apply (sq_eq_sq₀ (fullNorm_nonneg _ _ _) (fullNorm_nonneg _ _ _)).mp
  rw [fullNorm_sq_eq, fullNorm_sq_eq]
  change (∑ x : FullIndex m n, ‖tensorArray m n (swap n m U) x.1 x.2‖ ^ 2) =
    ∑ x : FullIndex n m, ‖tensorArray n m U x.1 x.2‖ ^ 2
  simp only [Fintype.sum_prod_type, swap_components]
  rw [Finset.sum_comm]

def transposeArray (n m : ℕ) (A : TensorArray n m) : TensorArray m n := fun t s => A s t

theorem average_transpose (n m : ℕ) (A : TensorArray n m) :
    NestedFreeProjection.average (transposeArray n m A) =
      transposeArray n m (NestedFreeProjection.average A) := by
  classical
  funext t s
  simp only [NestedFreeProjection.average, transposeArray, Fintype.card_perm, Fintype.card_fin]
  rw [mul_comm (m.factorial : ℂ) (n.factorial : ℂ), Finset.sum_comm]

theorem swap_averagedTensor (n m : ℕ) (A : TensorArray n m) :
    swap n m (averagedTensor n m A) = averagedTensor m n (transposeArray n m A) := by
  apply mixedComponent_ext
  intro a b
  simp only [swap, mixedComponent_comm, averagedTensor, mixedComponent_inverse]
  exact (congrArg (fun B : TensorArray m n => B (canonicalSlots a) (canonicalSlots b))
    (average_transpose n m A)).symm

def rightRawCreate (n m : ℕ) (U : MixedInput ℂ n m) (b : SpinIndex) : TensorArray n (m + 1) :=
  fun s t => if t 0 = b then tensorArray n m U s (Fin.tail t) else 0

def rightCreate (n m : ℕ) (U : MixedInput ℂ n m) (b : SpinIndex) : MixedInput ℂ n (m + 1) :=
  swap (m + 1) n (create m n (swap n m U) b)

theorem rightCreate_actual (n m : ℕ) (U : MixedInput ℂ n m) (b : SpinIndex) :
    rightCreate n m U b = averagedTensor n (m + 1) (rightRawCreate n m U b) := by
  rw [rightCreate, create, swap_averagedTensor]
  apply congrArg (averagedTensor n (m + 1))
  funext s t
  change (if t 0 = b then tensorArray m n (swap n m U) (Fin.tail t) s else 0) = _
  rw [swap_components]
  rfl

theorem slotExponent_cons (m : ℕ) (b : SpinIndex) (t : Fin m → SpinIndex) :
    slotExponent (m + 1) (Fin.cons b t) = Finsupp.single b 1 + slotExponent m t := by
  simp [slotExponent, Fin.sum_univ_succ]

theorem diagonalOver_create {R : Type*} [CommSemiring R] (m : ℕ)
    (T : (Fin m → SpinIndex) → R) (b : SpinIndex) :
    diagonalOver (m + 1) (fun t => if t 0 = b then T (Fin.tail t) else 0) = X b * diagonalOver m T := by
  unfold diagonalOver
  rw [sum_cons m, Finset.sum_eq_single b]
  · simp only [Fin.cons_zero, Fin.tail_cons, ite_true, slotExponent_cons]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    simp only [X, monomial_mul_monomial, one_mul]
  · intro a _ hab
    simp [hab]
  · simp

theorem joint_rightCreate (n m : ℕ) (U : MixedInput ℂ n m) (b : SpinIndex) :
    jointDiagonal n (m + 1) (rightCreate n m U b) = X b * jointDiagonal n m U := by
  rw [rightCreate_actual, joint_averagedTensor, arrayDiagonal_as_rows]
  calc
    _ = diagonalOver (m + 1) (fun t =>
        if t 0 = b then diagonal n (ActualTensorSlotDiagonal.leftComponents n m U (Fin.tail t)) else 0) := by
      apply congrArg (diagonalOver (m + 1))
      funext t
      by_cases h : t 0 = b
      · simp only [rightRawCreate, ite_eq_left h]
        apply congrArg (diagonal n)
        funext s
        rfl
      · simp [rightRawCreate, h, diagonal_expansion]
    _ = _ := diagonalOver_create m
      (fun t => diagonal n (ActualTensorSlotDiagonal.leftComponents n m U t)) b

def rightLower (n m : ℕ) (U : MixedInput ℂ n m) (a : SpinIndex) : MixedInput ℂ n (m + 1) :=
  if a = 0 then -(rightCreate n m U 1) else rightCreate n m U 0

theorem joint_rightLower (n m : ℕ) (U : MixedInput ℂ n m) (a : SpinIndex) :
    jointDiagonal n (m + 1) (rightLower n m U a) =
      if a = 0 then -(X 1 * jointDiagonal n m U) else X 0 * jointDiagonal n m U := by
  have hn : jointDiagonal n (m + 1) (-(rightCreate n m U 1)) =
      -(jointDiagonal n (m + 1) (rightCreate n m U 1)) := by
    simpa only [jointLinear_apply] using (jointLinear n (m + 1)).map_neg (rightCreate n m U 1)
  by_cases ha : a = 0
  · simp only [rightLower, ite_eq_left ha, hn, joint_rightCreate]
  · simp only [rightLower, ite_eq_right ha, joint_rightCreate]

theorem rightLower_energy (n m : ℕ) (U : MixedInput ℂ n m) :
    (∑ a : SpinIndex, fullNorm n (m + 1) (rightLower n m U a) ^ 2) =
      ((((m + 2 : ℕ) : ℝ)) / (((m + 1 : ℕ) : ℝ))) * fullNorm n m U ^ 2 := by
  have h0 : rightLower n m U 0 = -(rightCreate n m U 1) := rfl
  have h1 : rightLower n m U 1 = rightCreate n m U 0 := rfl
  rw [Fin.sum_univ_two, h0, h1, fullNorm_neg]
  simp only [rightCreate, fullNorm_swap]
  rw [add_comm]
  have h := creation_energy m n (swap n m U)
  rw [fullNorm_swap] at h
  simpa only [Fin.sum_univ_two] using h

def rightLowerReadout (n m : ℕ) (U : MixedInput ℂ n m) :
    EuclideanSpace ℂ (SpinIndex × FullIndex n (m + 1)) :=
  WithLp.toLp 2 (fun x => fullTensor n (m + 1) (rightLower n m U x.1) x.2)

theorem rightLowerReadout_norm_sq (n m : ℕ) (U : MixedInput ℂ n m) :
    ‖rightLowerReadout n m U‖ ^ 2 =
      ((((m + 2 : ℕ) : ℝ)) / (((m + 1 : ℕ) : ℝ))) * fullNorm n m U ^ 2 := by
  calc
    _ = ∑ a : SpinIndex, fullNorm n (m + 1) (rightLower n m U a) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      exact (EuclideanSpace.norm_sq_eq (fullTensor n (m + 1) (rightLower n m U a))).symm
    _ = _ := rightLower_energy n m U

theorem rightLowerReadout_norm_sq_le_two (n m : ℕ) (U : MixedInput ℂ n m) :
    ‖rightLowerReadout n m U‖ ^ 2 ≤ 2 * fullNorm n m U ^ 2 := by
  rw [rightLowerReadout_norm_sq]
  have hr : (((m + 2 : ℕ) : ℝ)) / (((m + 1 : ℕ) : ℝ)) ≤ 2 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))).mpr
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  exact mul_le_mul_of_nonneg_right hr (sq_nonneg _)

end ProjectiveTwistorEinsteinGerms.TensorRightLowerNorm
end
