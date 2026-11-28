module

public import ProjectiveTwistorEinsteinGerms.Spinor.NormalizedProductAssignments
public import ProjectiveTwistorEinsteinGerms.Spinor.BiTensorHomogeneous
public import ProjectiveTwistorEinsteinGerms.Spinor.BiSpinSwap
public import ProjectiveTwistorEinsteinGerms.Spinor.ActualBiTensorSelection
public import ProjectiveTwistorEinsteinGerms.Spinor.FiniteTensorProduct

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.BiNormalizedProduct

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open BiTensorDiagonal BiTensorDifferentiation BiTensorHomogeneous BiTensorSeparation
open TensorSlotDiagonal ActualTensorSlotDiagonal TensorDiagonalRecovery
open ActualBiTensorSelection NormalizedProductAssignments BiSpinSwap
open scoped BigOperators

theorem linear_list_sum {E F : Type*} [AddCommMonoid E] [AddCommMonoid F]
    [Module ℂ E] [Module ℂ F] (T : E →ₗ[ℂ] F) (L : List E) :
    T L.sum = (L.map T).sum := by
  induction L with
  | nil => exact T.map_zero
  | cons x L ih => simp only [List.sum_cons, List.map_cons, map_add, ih]

theorem coeff_list_sum (L : List BiPoly) (d : SpinIndex →₀ ℕ) :
    L.sum.coeff d = (L.map (fun P => P.coeff d)).sum := by
  induction L with
  | nil => simp
  | cons P L ih => simp only [List.sum_cons, List.map_cons,
      AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

theorem list_finset_sum {α β E : Type*} [AddCommMonoid E]
    (L : List α) (s : Finset β) (F : α → β → E) :
    (L.map (fun a => ∑ b ∈ s, F a b)).sum =
      ∑ b ∈ s, (L.map (fun a => F a b)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih,
      Finset.sum_add_distrib]

theorem flip_list_sum (L : List BiPoly) : flip L.sum = (L.map flip).sum := by
  exact linear_list_sum flip.toLinearMap L

/-- Lift the proved ORIGINAL word product coefficient by coefficient,
retaining the complete independent primed convolution. -/
theorem left_binary (p q : ℕ) (w : List SpinIndex) (P Q : BiPoly)
    (hP : ∀ d, (P.coeff d).IsHomogeneous p)
    (hQ : ∀ d, (Q.coeff d).IsHomogeneous q) :
    leftNormalized (p + q) w (P * Q) =
      ((splits w).map (fun a => (splitWeight p q w.length a : ℂ) •
        (leftNormalized p a.1 P * leftNormalized q a.2 Q))).sum := by
  classical
  apply MvPolynomial.ext
  intro d
  have hc :
      (((splits w).map (fun a => (splitWeight p q w.length a : ℂ) •
        (leftNormalized p a.1 P * leftNormalized q a.2 Q))).sum).coeff d =
      ∑ e ∈ Finset.antidiagonal d,
        ((splits w).map (fun a => (splitWeight p q w.length a : ℂ) •
          (normalized p a.1 (P.coeff e.1) * normalized q a.2 (Q.coeff e.2)))).sum := by
    rw [coeff_list_sum, List.map_map]
    simp only [Function.comp_def, coeff_smul, coeff_mul, leftNormalized_coeff,
      Finset.smul_sum]
    exact list_finset_sum _ _ _
  rw [hc, leftNormalized_coeff, coeff_mul]
  change normalizedLinear (p + q) w
    (∑ e ∈ Finset.antidiagonal d, P.coeff e.1 * Q.coeff e.2) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro e _
  exact normalized_word_product p q w _ _ (hP e.1) (hQ e.2)

theorem actual_left_binary (n m k l : ℕ) (w : List SpinIndex)
    (U : MixedInput ℂ n m) (V : MixedInput ℂ k l) :
    leftNormalized (n + k) w (jointDiagonal n m U * jointDiagonal k l V) =
      ((splits w).map (fun a => (splitWeight n k w.length a : ℂ) •
        (leftNormalized n a.1 (jointDiagonal n m U) *
          leftNormalized k a.2 (jointDiagonal k l V)))).sum :=
  left_binary n k w _ _ (joint_coeff_homogeneous n m U) (joint_coeff_homogeneous k l V)

/-- Primed slots are obtained by the existing exact tensor commutor,
without identifying the physical spin variables or restricting inputs. -/
theorem actual_right_binary (n m k l : ℕ) (z : List SpinIndex)
    (U : MixedInput ℂ n m) (V : MixedInput ℂ k l) :
    rightNormalized (m + l) z (jointDiagonal n m U * jointDiagonal k l V) =
      ((splits z).map (fun b => (splitWeight m l z.length b : ℂ) •
        (rightNormalized m b.1 (jointDiagonal n m U) *
          rightNormalized l b.2 (jointDiagonal k l V)))).sum := by
  have h := left_binary m l z (flip (jointDiagonal n m U))
    (flip (jointDiagonal k l V))
    (by rw [flip_joint]; exact joint_coeff_homogeneous m n _)
    (by rw [flip_joint]; exact joint_coeff_homogeneous l k _)
  have hf := congrArg BiSpinSwap.flip h
  simpa only [map_mul, flip_leftNormalized, flip_involutive, flip_list_sum,
    List.map_map, Function.comp_def, map_smul] using hf

/-- Exact two-spin positional Leibniz expansion of arbitrary actual inputs.
Overfull local assignments have zero weight; no arity or order loss. -/
theorem actual_both_binary (n m k l : ℕ) (w z : List SpinIndex)
    (U : MixedInput ℂ n m) (V : MixedInput ℂ k l) :
    leftNormalized (n + k) w
      (rightNormalized (m + l) z (jointDiagonal n m U * jointDiagonal k l V)) =
      ((splits z).map (fun b => ((splits w).map (fun a =>
        ((splitWeight m l z.length b * splitWeight n k w.length a : ℝ) : ℂ) •
          (leftNormalized n a.1 (rightNormalized m b.1 (jointDiagonal n m U)) *
            leftNormalized k a.2 (rightNormalized l b.2 (jointDiagonal k l V))))).sum)).sum := by
  rw [actual_right_binary, linear_list_sum]
  simp only [List.map_map, Function.comp_def, map_smul]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  by_cases hb : b.1.length ≤ m ∧ b.2.length ≤ l
  · have hU : ∀ d, ((rightNormalized m b.1 (jointDiagonal n m U)).coeff d).IsHomogeneous n := by
      rw [joint_right_normalized n m b.1 U hb.1]
      exact joint_coeff_homogeneous _ _ _
    have hV : ∀ d, ((rightNormalized l b.2 (jointDiagonal k l V)).coeff d).IsHomogeneous k := by
      rw [joint_right_normalized k l b.2 V hb.2]
      exact joint_coeff_homogeneous _ _ _
    rw [left_binary n k w _ _ hU hV]
    have hs (L : List (List SpinIndex × List SpinIndex)) :
        (splitWeight m l z.length b : ℂ) •
          (L.map (fun a => (splitWeight n k w.length a : ℂ) •
            (leftNormalized n a.1 (rightNormalized m b.1 (jointDiagonal n m U)) *
              leftNormalized k a.2 (rightNormalized l b.2 (jointDiagonal k l V))))).sum =
        (L.map (fun a =>
          ((splitWeight m l z.length b * splitWeight n k w.length a : ℝ) : ℂ) •
            (leftNormalized n a.1 (rightNormalized m b.1 (jointDiagonal n m U)) *
              leftNormalized k a.2 (rightNormalized l b.2 (jointDiagonal k l V))))).sum := by
      induction L with
      | nil => simp
      | cons a L ih => simp only [List.map_cons, List.sum_cons, smul_add,
          smul_smul, Complex.ofReal_mul, ih]
    exact hs _
  · have hh : m < b.1.length ∨ l < b.2.length := by omega
    have hz := splitWeight_unavailable_factor m l z.length b hh
    simp [hz]

def selectedBoth (n m : ℕ) (w z : List SpinIndex) (U : MixedInput ℂ n m) :
    MixedInput ℂ (remainingSlots n w) (remainingSlots m z) :=
  selectedLeft n (remainingSlots m z) w (selectedRight n m z U)

theorem selectedBoth_joint (n m : ℕ) (w z : List SpinIndex) (U : MixedInput ℂ n m)
    (hw : w.length ≤ n) (hz : z.length ≤ m) :
    jointDiagonal _ _ (selectedBoth n m w z U) =
      leftNormalized n w (rightNormalized m z (jointDiagonal n m U)) :=
  (joint_selected_both n m w z U hw hz).symm

theorem binary_joint_weight_sum (n m k l : ℕ) (w z : List SpinIndex)
    (hw : w.length ≤ n + k) (hz : z.length ≤ m + l) :
    ((splits z).map (fun b => ((splits w).map (fun a =>
      splitWeight m l z.length b * splitWeight n k w.length a)).sum)).sum = 1 := by
  simp only [List.sum_map_mul_left, splitWeight_sum n k w hw, mul_one,
    splitWeight_sum m l z hz]

end ProjectiveTwistorEinsteinGerms.BiNormalizedProduct
end
