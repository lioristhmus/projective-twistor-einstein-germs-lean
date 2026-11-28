module

public import ProjectiveTwistorEinsteinGerms.Spinor.TwoSpinSlotAction
public import ProjectiveTwistorEinsteinGerms.Curvature.Algebraic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ChiralCurvatureAction

open FixedTangent Spinor OrderZeroCurvature SpinConnectionAlgebra TwoSpinSlotAction
open NestedFreeProjection
open scoped BigOperators

theorem update_four {α : Type*} (u : Fin 4 → α) (k : Fin 4) (e : α) :
    Function.update u k e = ![if 0 = k then e else u 0, if 1 = k then e else u 1,
      if 2 = k then e else u 2, if 3 = k then e else u 3] := by
  classical
  funext j
  fin_cases j <;> simp [Function.update]

def biTensor (T : Tensor) : BiArray (Fin 4) (Fin 4) :=
  fun u p => T (u 0, p 0) (u 1, p 1) (u 2, p 2) (u 3, p 3)

def curvatureAction (A B : SpinMatrix) (T : Tensor) : Tensor := fun a b c d =>
  ∑ k : Fin 4, ∑ e : Index, tensorSum A B e (![a, b, c, d] k) *
    T ((Function.update ![a, b, c, d] k e) 0) ((Function.update ![a, b, c, d] k e) 1)
      ((Function.update ![a, b, c, d] k e) 2) ((Function.update ![a, b, c, d] k e) 3)

theorem matrix_action (A B : SpinMatrix) (c : Index) (F : Index → ℂ) :
    (∑ e : Index, tensorSum A B e c * F e) =
      (∑ s : SpinIndex, A s c.1 * F (s, c.2)) +
      ∑ s : SpinIndex, B s c.2 * F (c.1, s) := by
  simp only [tensorSum, Fintype.sum_prod_type, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp [mul_ite, ite_mul]
  · rw [Finset.sum_comm]
    simp [ite_mul]

theorem curvatureAction_bi (A B : SpinMatrix) (T : Tensor)
    (u p : Fin 4 → SpinIndex) :
    biTensor (curvatureAction A B T) u p = action A B (biTensor T) u p := by
  unfold biTensor curvatureAction
  simp_rw [matrix_action]
  simp only [Fin.sum_univ_four]
  simp [action, leftAction, rightAction, update_four, Fin.sum_univ_four]
  ring

/-- EXACT original -1/4 contraction by the two original upper epsilon pairs. -/
def contraction : ((Fin 4 → SpinIndex) → ℂ) →ₗ[ℂ] ℂ where
  toFun F := -(1 / 4 : ℂ) * ∑ a : SpinIndex, ∑ b : SpinIndex,
    ∑ c : SpinIndex, ∑ d : SpinIndex, epsilonUpper a b * epsilonUpper c d * F ![a, b, c, d]
  map_add' F G := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' z F := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro d _
    ring

theorem contraction_left (A : SpinMatrix) (T : BiArray (Fin 4) (Fin 4)) (u : Fin 4 → SpinIndex) :
    contraction (fun p => leftAction A T u p) =
      ∑ s : Fin 4, ∑ e : SpinIndex, A e (u s) * contraction (fun p => T (Function.update u s e) p) := by
  have he : (fun p => leftAction A T u p) =
      ∑ s : Fin 4, ∑ e : SpinIndex, A e (u s) • (fun p => T (Function.update u s e) p) := by
    funext p
    change (∑ s : Fin 4, ∑ e : SpinIndex, A e (u s) * T (Function.update u s e) p) = _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [he, map_sum]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- Acting on both contracted pairs gives twice the trace, before any
symmetry or curvature hypothesis. The factor is killed ONLY by tracefreeness. -/
theorem contraction_slot_action (B : SpinMatrix) (F : (Fin 4 → SpinIndex) → ℂ) :
    contraction (fun p => ∑ s : Fin 4, ∑ e : SpinIndex, B e (p s) * F (Function.update p s e)) =
      2 * (B 0 0 + B 1 1) * contraction F := by
  norm_num [contraction, Fin.sum_univ_four, Fin.sum_univ_two, update_four,
    epsilonUpper, epsilonLower]
  ring

theorem contraction_right_zero (B : SpinMatrix) (hB : TraceFree B)
    (T : BiArray (Fin 4) (Fin 4)) (u : Fin 4 → SpinIndex) :
    contraction (fun p => rightAction B T u p) = 0 := by
  have ht : B 0 0 + B 1 1 = 0 := by simpa only [TraceFree, Fin.sum_univ_two] using hB
  change contraction (fun p => ∑ s : Fin 4, ∑ e : SpinIndex,
    B e (p s) * T u (Function.update p s e)) = 0
  rw [contraction_slot_action, ht, mul_zero, zero_mul]

theorem contraction_action (A B : SpinMatrix) (hB : TraceFree B)
    (T : BiArray (Fin 4) (Fin 4)) (u : Fin 4 → SpinIndex) :
    contraction (fun p => action A B T u p) =
      ∑ s : Fin 4, ∑ e : SpinIndex, A e (u s) * contraction (fun p => T (Function.update u s e) p) := by
  change contraction ((fun p => leftAction A T u p) + (fun p => rightAction B T u p)) = _
  rw [map_add, contraction_right_zero B hB, add_zero, contraction_left]

/-- Arbitrary original 4-covariant tensor: no algebraic, Einstein, pure
tensor or zero-Ricci premise is needed for this chiral action readout. -/
theorem readPlus_action (A B : SpinMatrix) (hB : TraceFree B) (T : Tensor)
    (u : Fin 4 → SpinIndex) :
    readPlus (curvatureAction A B T) (u 0) (u 1) (u 2) (u 3) =
      ∑ s : Fin 4, ∑ e : SpinIndex, A e (u s) *
        readPlus T ((Function.update u s e) 0) ((Function.update u s e) 1)
          ((Function.update u s e) 2) ((Function.update u s e) 3) := by
  change contraction (fun p => biTensor (curvatureAction A B T) u p) = _
  have he : (fun p => biTensor (curvatureAction A B T) u p) =
      fun p => action A B (biTensor T) u p := funext (curvatureAction_bi A B T u)
  rw [he, contraction_action A B hB]
  rfl

/-- The second factor acts on the ORIGINAL negative readout. It is not
identified with the first factor or with its complex conjugate. -/
theorem readMinus_action (A B : SpinMatrix) (hA : TraceFree A) (T : Tensor)
    (u : Fin 4 → SpinIndex) :
    readMinus (curvatureAction A B T) (u 0) (u 1) (u 2) (u 3) =
      ∑ s : Fin 4, ∑ e : SpinIndex, B e (u s) *
        readMinus T ((Function.update u s e) 0) ((Function.update u s e) 1)
          ((Function.update u s e) 2) ((Function.update u s e) 3) := by
  change contraction (fun p => biTensor (curvatureAction A B T) p u) = _
  have he : (fun p => biTensor (curvatureAction A B T) p u) =
      fun p => action B A (fun v w => biTensor T w v) u p := by
    funext p
    rw [curvatureAction_bi]
    exact (congrFun (congrFun (action_flip A B (biTensor T)) u) p).symm
  rw [he, contraction_action B A hA]
  rfl

end ProjectiveTwistorEinsteinGerms.ChiralCurvatureAction
end
