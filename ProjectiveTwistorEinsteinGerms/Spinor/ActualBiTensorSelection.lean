module

public import ProjectiveTwistorEinsteinGerms.Spinor.BiTensorDifferentiation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualBiTensorSelection

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open TensorSlotDiagonal ActualTensorSlotDiagonal TensorDiagonalRecovery BiTensorDiagonal BiTensorDifferentiation
open scoped BigOperators

theorem selected_add (n : ℕ) (w : List SpinIndex) (T S : Components n)
    (r : Fin (remainingSlots n w) → SpinIndex) :
    selectComponents n w (T + S) r = selectComponents n w T r + selectComponents n w S r := by
  induction w generalizing n T S with
  | nil => rfl
  | cons a w ih =>
    cases n with
    | zero => simp [selectComponents]
    | succ n => exact ih n (fun s => T (Fin.cons a s)) (fun s => S (Fin.cons a s)) r

theorem selected_smul (n : ℕ) (w : List SpinIndex) (c : ℂ) (T : Components n)
    (r : Fin (remainingSlots n w) → SpinIndex) :
    selectComponents n w (c • T) r = c • selectComponents n w T r := by
  induction w generalizing n T with
  | nil => rfl
  | cons a w ih =>
    cases n with
    | zero => simp [selectComponents]
    | succ n => exact ih n (fun s => T (Fin.cons a s)) r

def selectedLinear (n : ℕ) (w : List SpinIndex) (r : Fin (remainingSlots n w) → SpinIndex) :
    Components n →ₗ[ℂ] ℂ where
  toFun T := selectComponents n w T r
  map_add' T S := selected_add n w T S r
  map_smul' c T := selected_smul n w c T r

theorem selectedLinear_apply (n : ℕ) (w : List SpinIndex)
    (r : Fin (remainingSlots n w) → SpinIndex) (T : Components n) :
    selectedLinear n w r T = selectComponents n w T r := rfl

theorem diagonal_coeff_expansion (n : ℕ) (T : Components n) (d : SpinIndex →₀ ℕ) :
    (diagonal n T).coeff d = ∑ s : Fin n → SpinIndex,
      T s * ((∏ i : Fin n, X (s i) : Poly).coeff d) := by
  rw [diagonal_expansion, coeff_sum]
  apply Finset.sum_congr rfl
  intro s _
  rw [C_mul', coeff_smul, smul_eq_mul]

/-- Literal selection of primed slots commutes with the finite unprimed
diagonal coefficient sum, retaining every original ordered component. -/
theorem selected_diagonal_coeff (n m : ℕ) (w : List SpinIndex)
    (r : Fin (remainingSlots m w) → SpinIndex)
    (A : (Fin n → SpinIndex) → Components m) (d : SpinIndex →₀ ℕ) :
    selectComponents m w (fun t => (diagonal n (fun s => A s t)).coeff d) r =
      (diagonal n (fun s => selectComponents m w (A s) r)).coeff d := by
  let E := selectedLinear m w r
  let k := fun s : Fin n → SpinIndex => ((∏ i : Fin n, X (s i) : Poly).coeff d)
  have ha : (fun t => (diagonal n (fun s => A s t)).coeff d) =
      ∑ s : Fin n → SpinIndex, k s • A s := by
    funext t
    rw [diagonal_coeff_expansion]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro s _
    exact mul_comm _ _
  calc
    _ = E (∑ s : Fin n → SpinIndex, k s • A s) := congrArg E ha
    _ = ∑ s : Fin n → SpinIndex, k s * selectComponents m w (A s) r := by
      simp only [map_sum, map_smul, E, selectedLinear_apply, smul_eq_mul]
    _ = _ := by
      rw [diagonal_coeff_expansion]
      apply Finset.sum_congr rfl
      intro s _
      exact mul_comm _ _

theorem joint_left_normalized (n m : ℕ) (w : List SpinIndex) (U : MixedInput ℂ n m)
    (hw : w.length ≤ n) :
    leftNormalized n w (jointDiagonal n m U) =
      jointDiagonal (remainingSlots n w) m (selectedLeft n m w U) := by
  unfold jointDiagonal diagonalOver
  rw [map_sum]
  simp_rw [leftNormalized_monomial]
  apply Finset.sum_congr rfl
  intro t _
  exact congrArg (monomial (slotExponent m t)) (normalized_actual_left n m w U t hw)

theorem joint_right_normalized (n m : ℕ) (w : List SpinIndex) (U : MixedInput ℂ n m)
    (hw : w.length ≤ m) :
    rightNormalized m w (jointDiagonal n m U) =
      jointDiagonal n (remainingSlots m w) (selectedRight n m w U) := by
  apply coefficientSlice_ext
  intro d
  simp only [coefficientSlice_rightNormalized, coefficientSlice_joint]
  rw [normalized_word_diagonal m w _ (row_coeff_countSymmetric n m U d) hw]
  apply congrArg (diagonal (remainingSlots m w))
  funext r
  calc
    _ = (diagonal n (fun s => selectComponents m w (rightComponents n m U s) r)).coeff d :=
      selected_diagonal_coeff n m w r (rightComponents n m U) d
    _ = _ := by
      apply congrArg (fun T : Components n => (diagonal n T).coeff d)
      funext s
      exact (selectedRight_components n m w U s r).symm

/-- The SAME original mixed tensor with actual slots selected in either
order; the equality is obtained through the proved faithful joint diagonal. -/
theorem selected_commute (n m : ℕ) (w z : List SpinIndex) (U : MixedInput ℂ n m)
    (hw : w.length ≤ n) (hz : z.length ≤ m) :
    selectedLeft n (remainingSlots m z) w (selectedRight n m z U) =
      selectedRight (remainingSlots n w) m z (selectedLeft n m w U) := by
  apply joint_diagonal_injective (remainingSlots n w) (remainingSlots m z)
  calc
    _ = leftNormalized n w (jointDiagonal n (remainingSlots m z) (selectedRight n m z U)) :=
      (joint_left_normalized n (remainingSlots m z) w (selectedRight n m z U) hw).symm
    _ = leftNormalized n w (rightNormalized m z (jointDiagonal n m U)) :=
      congrArg (leftNormalized n w) (joint_right_normalized n m z U hz).symm
    _ = rightNormalized m z (leftNormalized n w (jointDiagonal n m U)) := normalized_commute n m w z _
    _ = rightNormalized m z (jointDiagonal (remainingSlots n w) m (selectedLeft n m w U)) :=
      congrArg (rightNormalized m z) (joint_left_normalized n m w U hw)
    _ = _ := joint_right_normalized (remainingSlots n w) m z (selectedLeft n m w U) hz

theorem joint_selected_both (n m : ℕ) (w z : List SpinIndex) (U : MixedInput ℂ n m)
    (hw : w.length ≤ n) (hz : z.length ≤ m) :
    leftNormalized n w (rightNormalized m z (jointDiagonal n m U)) =
      jointDiagonal (remainingSlots n w) (remainingSlots m z)
        (selectedLeft n (remainingSlots m z) w (selectedRight n m z U)) := by
  rw [joint_right_normalized n m z U hz,
    joint_left_normalized n (remainingSlots m z) w (selectedRight n m z U) hw]

end ProjectiveTwistorEinsteinGerms.ActualBiTensorSelection
end
