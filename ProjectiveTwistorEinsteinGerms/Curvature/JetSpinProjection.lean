module

public import ProjectiveTwistorEinsteinGerms.Curvature.ChiralCurvatureAction
public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteRows

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.JetSpinProjection

open FixedTangent Spinor HighestCurvature OrderZeroCurvature FiniteCurvature SpinConnectionAlgebra
open TwoSpinSlotAction ChiralCurvatureAction
open scoped BigOperators

def sliceLinear (negative : Bool) (u : Fin 4 → SpinIndex) :
    Tensor →ₗ[ℂ] ((Fin 4 → SpinIndex) → ℂ) where
  toFun T p := if negative then biTensor T p u else biTensor T u p
  map_add' T S := by funext p; cases negative <;> rfl
  map_smul' z T := by funext p; cases negative <;> rfl

def readLinear (negative : Bool) (u : Fin 4 → SpinIndex) : Tensor →ₗ[ℂ] ℂ :=
  contraction.comp (sliceLinear negative u)

def derivativeAction (A B : SpinMatrix) (r : ℕ) (J : Jet r) (v : Fin r → Index) : Tensor :=
  ∑ i : Fin r, ∑ e : Index, tensorSum A B e (v i) • J (Function.update v i e)

def jetAction (A B : SpinMatrix) (r : ℕ) (J : Jet r) : Jet r :=
  fun v => derivativeAction A B r J v + curvatureAction A B (J v)

theorem read_derivative (negative : Bool) (u : Fin 4 → SpinIndex)
    (A B : SpinMatrix) (r : ℕ) (J : Jet r) (v : Fin r → Index) :
    readLinear negative u (derivativeAction A B r J v) =
      ∑ i : Fin r, ∑ e : Index, tensorSum A B e (v i) *
        readLinear negative u (J (Function.update v i e)) := by
  unfold derivativeAction
  rw [map_sum]
  simp only [map_sum, map_smul, smul_eq_mul]

/-- All ordered derivative slots are retained, in addition to all four
curvature slots. No field equation or symmetry hypothesis is needed. -/
theorem plusArray_jetAction (A B : SpinMatrix) (hB : TraceFree B) (r : ℕ) (J : Jet r) :
    plusArray (jetAction A B r J) = action A B (plusArray J) := by
  funext u p
  let v : Fin r → Index := fun i => (u (.inl i), p i)
  let w : Fin 4 → SpinIndex := fun k => u (.inr k)
  have hU (i : Fin r) (e : SpinIndex) :
      plusArray J (Function.update u (.inl i) e) p =
        readPlus (J (Function.update v i (e, p i))) (w 0) (w 1) (w 2) (w 3) := by
    unfold plusArray
    have hv : (fun j => ((Function.update u (.inl i) e) (.inl j), p j)) =
        Function.update v i (e, p i) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [v]
      · simp [Function.update, hj, v]
    rw [hv]
    simp [Function.update, w]
  have hP (i : Fin r) (e : SpinIndex) :
      plusArray J u (Function.update p i e) =
        readPlus (J (Function.update v i (u (.inl i), e))) (w 0) (w 1) (w 2) (w 3) := by
    unfold plusArray
    have hv : (fun j => (u (.inl j), Function.update p i e j)) =
        Function.update v i (u (.inl i), e) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [v]
      · simp [Function.update, hj, v]
    rw [hv]
  have hC (k : Fin 4) (e : SpinIndex) :
      plusArray J (Function.update u (.inr k) e) p =
        readPlus (J v) ((Function.update w k e) 0) ((Function.update w k e) 1)
          ((Function.update w k e) 2) ((Function.update w k e) 3) := by
    unfold plusArray
    have hv : (fun j => ((Function.update u (.inr k) e) (.inl j), p j)) = v := by
      funext j
      simp [Function.update, v]
    rw [hv]
    simp [Function.update, w]
  have hD : readPlus (derivativeAction A B r J v) (w 0) (w 1) (w 2) (w 3) =
      (∑ i : Fin r, ∑ e : SpinIndex, A e (u (.inl i)) * plusArray J (Function.update u (.inl i) e) p) +
        ∑ i : Fin r, ∑ e : SpinIndex, B e (p i) * plusArray J u (Function.update p i e) := by
    change readLinear false w (derivativeAction A B r J v) = _
    rw [read_derivative]
    simp_rw [matrix_action]
    rw [Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro e _
      rw [hU]
      rfl
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro e _
      rw [hP]
      rfl
  have hK : readPlus (curvatureAction A B (J v)) (w 0) (w 1) (w 2) (w 3) =
      ∑ k : Fin 4, ∑ e : SpinIndex, A e (u (.inr k)) * plusArray J (Function.update u (.inr k) e) p := by
    rw [readPlus_action A B hB (J v) w]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro e _
    rw [hC]
  change readLinear false w (derivativeAction A B r J v + curvatureAction A B (J v)) = _
  rw [map_add]
  change readPlus (derivativeAction A B r J v) (w 0) (w 1) (w 2) (w 3) +
    readPlus (curvatureAction A B (J v)) (w 0) (w 1) (w 2) (w 3) = _
  rw [hD, hK]
  change _ = (∑ s : HighestSpinor.Slots r, ∑ e : SpinIndex,
    A e (u s) * plusArray J (Function.update u s e) p) +
      ∑ i : Fin r, ∑ e : SpinIndex, B e (p i) * plusArray J u (Function.update p i e)
  rw [Fintype.sum_sum_type]
  ring

theorem minusArray_jetAction (A B : SpinMatrix) (hA : TraceFree A) (r : ℕ) (J : Jet r) :
    minusArray (jetAction A B r J) = action B A (minusArray J) := by
  funext u p
  let v : Fin r → Index := fun i => (p i, u (.inl i))
  let w : Fin 4 → SpinIndex := fun k => u (.inr k)
  have hU (i : Fin r) (e : SpinIndex) :
      minusArray J (Function.update u (.inl i) e) p =
        readMinus (J (Function.update v i (p i, e))) (w 0) (w 1) (w 2) (w 3) := by
    unfold minusArray
    have hv : (fun j => (p j, (Function.update u (.inl i) e) (.inl j))) =
        Function.update v i (p i, e) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [v]
      · simp [Function.update, hj, v]
    rw [hv]
    simp [Function.update, w]
  have hP (i : Fin r) (e : SpinIndex) :
      minusArray J u (Function.update p i e) =
        readMinus (J (Function.update v i (e, u (.inl i)))) (w 0) (w 1) (w 2) (w 3) := by
    unfold minusArray
    have hv : (fun j => (Function.update p i e j, u (.inl j))) =
        Function.update v i (e, u (.inl i)) := by
      funext j
      by_cases hj : j = i
      · subst j; simp [v]
      · simp [Function.update, hj, v]
    rw [hv]
  have hC (k : Fin 4) (e : SpinIndex) :
      minusArray J (Function.update u (.inr k) e) p =
        readMinus (J v) ((Function.update w k e) 0) ((Function.update w k e) 1)
          ((Function.update w k e) 2) ((Function.update w k e) 3) := by
    unfold minusArray
    have hv : (fun j => (p j, (Function.update u (.inr k) e) (.inl j))) = v := by
      funext j
      simp [Function.update, v]
    rw [hv]
    simp [Function.update, w]
  have hD : readMinus (derivativeAction A B r J v) (w 0) (w 1) (w 2) (w 3) =
      (∑ i : Fin r, ∑ e : SpinIndex, A e (p i) * minusArray J u (Function.update p i e)) +
        ∑ i : Fin r, ∑ e : SpinIndex, B e (u (.inl i)) * minusArray J (Function.update u (.inl i) e) p := by
    change readLinear true w (derivativeAction A B r J v) = _
    rw [read_derivative]
    simp_rw [matrix_action]
    rw [Finset.sum_add_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro e _
      rw [hP]
      rfl
    · apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro e _
      rw [hU]
      rfl
  have hK : readMinus (curvatureAction A B (J v)) (w 0) (w 1) (w 2) (w 3) =
      ∑ k : Fin 4, ∑ e : SpinIndex, B e (u (.inr k)) * minusArray J (Function.update u (.inr k) e) p := by
    rw [readMinus_action A B hA (J v) w]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro e _
    rw [hC]
  change readLinear true w (derivativeAction A B r J v + curvatureAction A B (J v)) = _
  rw [map_add]
  change readMinus (derivativeAction A B r J v) (w 0) (w 1) (w 2) (w 3) +
    readMinus (curvatureAction A B (J v)) (w 0) (w 1) (w 2) (w 3) = _
  rw [hD, hK]
  change _ = (∑ s : HighestSpinor.Slots r, ∑ e : SpinIndex,
    B e (u s) * minusArray J (Function.update u s e) p) +
      ∑ i : Fin r, ∑ e : SpinIndex, A e (p i) * minusArray J u (Function.update p i e)
  rw [Fintype.sum_sum_type]
  ring

def plusInputAction (A B : SpinMatrix) (r : ℕ) (U : FreePlus ℂ r) : FreePlus ℂ r :=
  HighestSpinor.plusProjection (action A B (HighestSpinor.ofInput U))

def minusInputAction (A B : SpinMatrix) (r : ℕ) (U : FreeMinus ℂ r) : FreeMinus ℂ r :=
  HighestSpinor.minusProjection (action B A (HighestSpinor.ofNegative U))

theorem ofNegative_minusProjection (r : ℕ) (T : HighestSpinor.Array r) :
    HighestSpinor.ofNegative (HighestSpinor.minusProjection T) = HighestSpinor.average T := by
  change HighestSpinor.ofInput ((TensorProduct.comm ℂ (symmetricForms ℂ r)
    (symmetricForms ℂ (r + 4))) ((TensorProduct.comm ℂ (symmetricForms ℂ r)
      (symmetricForms ℂ (r + 4))).symm (HighestSpinor.plusProjection T))) = _
  rw [LinearEquiv.apply_symm_apply, HighestSpinor.ofInput_plusProjection]

theorem plusInput_jetAction (A B : SpinMatrix) (hB : TraceFree B) (r : ℕ) (J : Jet r) :
    plusInput (jetAction A B r J) = plusInputAction A B r (plusInput J) := by
  change HighestSpinor.plusProjection (plusArray (jetAction A B r J)) =
    HighestSpinor.plusProjection (action A B (HighestSpinor.ofInput
      (HighestSpinor.plusProjection (plusArray J))))
  rw [plusArray_jetAction A B hB, HighestSpinor.ofInput_plusProjection, highest_average_action]
  unfold HighestSpinor.plusProjection
  rw [HighestSpinor.average_idempotent]

theorem minusInput_jetAction (A B : SpinMatrix) (hA : TraceFree A) (r : ℕ) (J : Jet r) :
    minusInput (jetAction A B r J) = minusInputAction A B r (minusInput J) := by
  change HighestSpinor.minusProjection (minusArray (jetAction A B r J)) =
    HighestSpinor.minusProjection (action B A (HighestSpinor.ofNegative
      (HighestSpinor.minusProjection (minusArray J))))
  rw [minusArray_jetAction A B hA, ofNegative_minusProjection, highest_average_action]
  unfold HighestSpinor.minusProjection HighestSpinor.plusProjection
  rw [HighestSpinor.average_idempotent]

end ProjectiveTwistorEinsteinGerms.JetSpinProjection
end
