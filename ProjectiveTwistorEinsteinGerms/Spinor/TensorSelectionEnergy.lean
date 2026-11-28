module

public import ProjectiveTwistorEinsteinGerms.Spinor.ContractionKernelNorm
public import ProjectiveTwistorEinsteinGerms.Spinor.TensorUpperIsometry

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.TensorSelectionEnergy

open FixedTangent Spinor FullTensorHermitianNorm TensorSlotDiagonal ActualTensorSlotDiagonal
open AveragedTensorDiagonal TensorUpperIsometry
open scoped BigOperators

theorem tensorArray_ext {n m : ℕ} {U V : MixedInput ℂ n m}
    (h : ∀ s t, tensorArray n m U s t = tensorArray n m V s t) : U = V := by
  apply fullTensor_injective n m
  ext x
  exact h x.1 x.2

theorem selectedLeft_nil (n m : ℕ) (U : MixedInput ℂ n m) : selectedLeft n m [] U = U := by
  apply tensorArray_ext
  intro s t
  exact selectedLeft_components n m [] U s t

theorem selectedRight_nil (n m : ℕ) (U : MixedInput ℂ n m) : selectedRight n m [] U = U := by
  apply tensorArray_ext
  intro s t
  exact selectedRight_components n m [] U s t

theorem selectedLeft_cons (n m : ℕ) (a : SpinIndex) (w : List SpinIndex)
    (U : MixedInput ℂ (n + 1) m) :
    selectedLeft (n + 1) m (a :: w) U = selectedLeft n m w (leftUpper n m U a) := by
  apply tensorArray_ext
  intro s t
  calc
    _ = selectComponents (n + 1) (a :: w) (leftComponents (n + 1) m U t) s :=
      selectedLeft_components (n + 1) m (a :: w) U s t
    _ = selectComponents n w (leftComponents n m (leftUpper n m U a) t) s := by
      change selectComponents n w (fun r => leftComponents (n + 1) m U t (Fin.cons a r)) s = _
      apply congrArg (fun T : Components n => selectComponents n w T s)
      funext r
      exact (leftUpper_components n m U a r t).symm
    _ = _ := (selectedLeft_components n m w (leftUpper n m U a) s t).symm

theorem selectedRight_cons (n m : ℕ) (a : SpinIndex) (w : List SpinIndex)
    (U : MixedInput ℂ n (m + 1)) :
    selectedRight n (m + 1) (a :: w) U = selectedRight n m w (rightUpper n m U a) := by
  apply tensorArray_ext
  intro s t
  calc
    _ = selectComponents (m + 1) (a :: w) (rightComponents n (m + 1) U s) t :=
      selectedRight_components n (m + 1) (a :: w) U s t
    _ = selectComponents m w (rightComponents n m (rightUpper n m U a) s) t := by
      change selectComponents m w (fun r => rightComponents n (m + 1) U s (Fin.cons a r)) t = _
      apply congrArg (fun T : Components m => selectComponents m w T t)
      funext r
      exact (rightUpper_components n m U a s r).symm
    _ = _ := (selectedRight_components n m w (rightUpper n m U a) s t).symm

theorem selectedLeft_cons_norm (n m : ℕ) (a : SpinIndex) (w : List SpinIndex)
    (U : MixedInput ℂ (n + 1) m) :
    fullNorm (remainingSlots (n + 1) (a :: w)) m (selectedLeft (n + 1) m (a :: w) U) =
      fullNorm (remainingSlots n w) m (selectedLeft n m w (leftUpper n m U a)) :=
  congrArg (fullNorm (remainingSlots n w) m) (selectedLeft_cons n m a w U)

theorem selectedRight_cons_norm (n m : ℕ) (a : SpinIndex) (w : List SpinIndex)
    (U : MixedInput ℂ n (m + 1)) :
    fullNorm n (remainingSlots (m + 1) (a :: w)) (selectedRight n (m + 1) (a :: w) U) =
      fullNorm n (remainingSlots m w) (selectedRight n m w (rightUpper n m U a)) :=
  congrArg (fullNorm n (remainingSlots m w)) (selectedRight_cons n m a w U)

theorem left_ofFn_cons_norm (h n m : ℕ) (a : SpinIndex) (s : Fin h → SpinIndex)
    (U : MixedInput ℂ (n + 1) m) :
    fullNorm (remainingSlots (n + 1) (List.ofFn (Fin.cons a s))) m
      (selectedLeft (n + 1) m (List.ofFn (Fin.cons a s)) U) =
        fullNorm (remainingSlots n (List.ofFn s)) m
          (selectedLeft n m (List.ofFn s) (leftUpper n m U a)) := by
  have hw : List.ofFn (Fin.cons a s) = a :: List.ofFn s := by
    rw [List.ofFn_succ]
    rfl
  rw [hw]
  exact selectedLeft_cons_norm n m a (List.ofFn s) U

theorem right_ofFn_cons_norm (k n m : ℕ) (a : SpinIndex) (t : Fin k → SpinIndex)
    (U : MixedInput ℂ n (m + 1)) :
    fullNorm n (remainingSlots (m + 1) (List.ofFn (Fin.cons a t)))
      (selectedRight n (m + 1) (List.ofFn (Fin.cons a t)) U) =
        fullNorm n (remainingSlots m (List.ofFn t))
          (selectedRight n m (List.ofFn t) (rightUpper n m U a)) := by
  have hw : List.ofFn (Fin.cons a t) = a :: List.ofFn t := by
    rw [List.ofFn_succ]
    rfl
  rw [hw]
  exact selectedRight_cons_norm n m a (List.ofFn t) U

/-- Summing over ALL ordered selected labels preserves the exact original
input energy. This includes empty and saturated selections. -/
theorem left_word_energy (h n m : ℕ) (U : MixedInput ℂ n m) (hh : h ≤ n) :
    (∑ s : Fin h → SpinIndex,
      fullNorm (remainingSlots n (List.ofFn s)) m (selectedLeft n m (List.ofFn s) U) ^ 2) =
        fullNorm n m U ^ 2 := by
  induction h generalizing n with
  | zero =>
    calc
      _ = ∑ _s : Fin 0 → SpinIndex, fullNorm n m U ^ 2 := by
        apply Finset.sum_congr rfl
        intro s _
        have hw : List.ofFn s = [] := List.ofFn_zero
        rw [hw]
        exact congrArg (fun V : MixedInput ℂ n m => fullNorm n m V ^ 2) (selectedLeft_nil n m U)
      _ = _ := by simp
  | succ h ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [sum_cons h]
      calc
        _ = ∑ a : SpinIndex, ∑ s : Fin h → SpinIndex,
            fullNorm (remainingSlots n (List.ofFn s)) m
              (selectedLeft n m (List.ofFn s) (leftUpper n m U a)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro s _
          exact congrArg (fun r : ℝ => r ^ 2) (left_ofFn_cons_norm h n m a s U)
        _ = ∑ a : SpinIndex, fullNorm n m (leftUpper n m U a) ^ 2 := by
          apply Finset.sum_congr rfl
          intro a _
          exact ih n (leftUpper n m U a) (by omega)
        _ = _ := leftUpper_energy n m U

theorem right_word_energy (k n m : ℕ) (U : MixedInput ℂ n m) (hk : k ≤ m) :
    (∑ t : Fin k → SpinIndex,
      fullNorm n (remainingSlots m (List.ofFn t)) (selectedRight n m (List.ofFn t) U) ^ 2) =
        fullNorm n m U ^ 2 := by
  induction k generalizing m with
  | zero =>
    calc
      _ = ∑ _t : Fin 0 → SpinIndex, fullNorm n m U ^ 2 := by
        apply Finset.sum_congr rfl
        intro t _
        have hw : List.ofFn t = [] := List.ofFn_zero
        rw [hw]
        exact congrArg (fun V : MixedInput ℂ n m => fullNorm n m V ^ 2) (selectedRight_nil n m U)
      _ = _ := by simp
  | succ k ih =>
    cases m with
    | zero => omega
    | succ m =>
      rw [sum_cons k]
      calc
        _ = ∑ a : SpinIndex, ∑ t : Fin k → SpinIndex,
            fullNorm n (remainingSlots m (List.ofFn t))
              (selectedRight n m (List.ofFn t) (rightUpper n m U a)) ^ 2 := by
          apply Finset.sum_congr rfl
          intro a _
          apply Finset.sum_congr rfl
          intro t _
          exact congrArg (fun r : ℝ => r ^ 2) (right_ofFn_cons_norm k n m a t U)
        _ = ∑ a : SpinIndex, fullNorm n m (rightUpper n m U a) ^ 2 := by
          apply Finset.sum_congr rfl
          intro a _
          exact ih m (rightUpper n m U a) (by omega)
        _ = _ := rightUpper_energy n m U

theorem both_words_energy (h k n m : ℕ) (U : MixedInput ℂ n m) (hh : h ≤ n) (hk : k ≤ m) :
    (∑ s : Fin h → SpinIndex, ∑ t : Fin k → SpinIndex,
      fullNorm (remainingSlots n (List.ofFn s)) (remainingSlots m (List.ofFn t))
        (selectedLeft n (remainingSlots m (List.ofFn t)) (List.ofFn s)
          (selectedRight n m (List.ofFn t) U)) ^ 2) = fullNorm n m U ^ 2 := by
  rw [Finset.sum_comm]
  calc
    _ = ∑ t : Fin k → SpinIndex,
        fullNorm n (remainingSlots m (List.ofFn t)) (selectedRight n m (List.ofFn t) U) ^ 2 := by
      apply Finset.sum_congr rfl
      intro t _
      exact left_word_energy h n (remainingSlots m (List.ofFn t))
        (selectedRight n m (List.ofFn t) U) hh
    _ = _ := right_word_energy k n m U hk

end ProjectiveTwistorEinsteinGerms.TensorSelectionEnergy
end
