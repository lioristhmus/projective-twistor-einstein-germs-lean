module

public import ProjectiveTwistorEinsteinGerms.Spinor.TensorSlotDiagonal
public import ProjectiveTwistorEinsteinGerms.Spinor.MixedRecords

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualTensorSlotDiagonal

open FixedTangent Spinor MvPolynomial NormalizedFreeIndexPolynomial NormalizedLowerProduct
open TensorSlotDiagonal
open scoped BigOperators

def components (n : ℕ) (ψ : symmetricForms ℂ n) : Components n :=
  fun s => ψ.val (fun i => basisVector ℂ (s i))

theorem components_countSymmetric (n : ℕ) (ψ : symmetricForms ℂ n) :
    CountSymmetric n (components n ψ) := by
  intro s t h
  unfold components
  rw [component_eq_generalRecord ℂ ψ s, component_eq_generalRecord ℂ ψ t, h]

/-- This polynomial evaluates to the ORIGINAL multilinear form on the
diagonal. Its coefficients were not replaced by an independent proxy. -/
theorem diagonal_evaluates_actual (n : ℕ) (ψ : symmetricForms ℂ n) (u : Space ℂ) :
    eval u (diagonal n (components n ψ)) = ψ.val (fun _ => u) := by
  rw [diagonal_expansion]
  calc
    _ = coordinateForm ℂ (components n ψ) (fun _ => u) := by
      simp only [map_sum, map_mul, map_prod, eval_C, eval_X,
        coordinateForm, sum_apply, smul_apply, MultilinearMap.compLinearMap_apply,
        MultilinearMap.mkPiAlgebra_apply, LinearMap.proj_apply, smul_eq_mul]
    _ = _ := congrArg (fun A : MultilinearMap ℂ (fun _ : Fin n => Space ℂ) ℂ => A (fun _ => u))
      (coordinateForm_components ℂ ψ.val)

def selectedForm (n : ℕ) (w : List SpinIndex) (ψ : symmetricForms ℂ n) :
    symmetricForms ℂ (remainingSlots n w) :=
  fromRecord ℂ (remainingSlots n w)
    (fun k => selectComponents n w (components n ψ) (canonicalSlots k))

theorem selectedForm_components (n : ℕ) (w : List SpinIndex) (ψ : symmetricForms ℂ n)
    (s : Fin (remainingSlots n w) → SpinIndex) :
    components (remainingSlots n w) (selectedForm n w ψ) s = selectComponents n w (components n ψ) s := by
  change (fromRecord ℂ (remainingSlots n w)
    (fun k => selectComponents n w (components n ψ) (canonicalSlots k))).val
      (fun i => basisVector ℂ (s i)) = _
  rw [fromRecord_component]
  exact selected_countSymmetric n w _ (components_countSymmetric n ψ)
    (canonicalSlots (onesCount s)) s (onesCount_canonicalSlots _)

theorem normalized_actual_form (n : ℕ) (w : List SpinIndex) (ψ : symmetricForms ℂ n)
    (hw : w.length ≤ n) :
    normalized n w (diagonal n (components n ψ)) =
      diagonal (remainingSlots n w) (components (remainingSlots n w) (selectedForm n w ψ)) := by
  rw [normalized_word_diagonal n w _ (components_countSymmetric n ψ) hw]
  apply congrArg (diagonal (remainingSlots n w))
  funext s
  exact (selectedForm_components n w ψ s).symm

theorem normalized_actual_form_eval (n : ℕ) (w : List SpinIndex) (ψ : symmetricForms ℂ n)
    (hw : w.length ≤ n) (u : Space ℂ) :
    eval u (normalized n w (diagonal n (components n ψ))) =
      (selectedForm n w ψ).val (fun _ => u) := by
  rw [normalized_actual_form n w ψ hw, diagonal_evaluates_actual]

/-- All ordered components of the other spin factor remain visible.
U is an arbitrary ORIGINAL tensor-product input, not only a pure tensor. -/
def leftComponents (n m : ℕ) (U : MixedInput ℂ n m) (t : Fin m → SpinIndex) : Components n :=
  fun s => mixedComponent ℂ n m (onesCount s) (onesCount t) U

def rightComponents (n m : ℕ) (U : MixedInput ℂ n m) (s : Fin n → SpinIndex) : Components m :=
  fun t => mixedComponent ℂ n m (onesCount s) (onesCount t) U

theorem left_countSymmetric (n m : ℕ) (U : MixedInput ℂ n m) (t : Fin m → SpinIndex) :
    CountSymmetric n (leftComponents n m U t) := by
  intro s r h
  simp only [leftComponents, h]

theorem right_countSymmetric (n m : ℕ) (U : MixedInput ℂ n m) (s : Fin n → SpinIndex) :
    CountSymmetric m (rightComponents n m U s) := by
  intro t r h
  simp only [rightComponents, h]

/-- Reconstruct the ACTUAL lower-valence tensor via the existing source
record equivalence. The next theorem proves every ordered component. -/
def selectedLeft (n m : ℕ) (w : List SpinIndex) (U : MixedInput ℂ n m) :
    MixedInput ℂ (remainingSlots n w) m :=
  (mixedRecordLinearEquiv ℂ (remainingSlots n w) m).symm
    (fun k => selectComponents n w (leftComponents n m U (canonicalSlots k.2)) (canonicalSlots k.1))

def selectedRight (n m : ℕ) (w : List SpinIndex) (U : MixedInput ℂ n m) :
    MixedInput ℂ n (remainingSlots m w) :=
  (mixedRecordLinearEquiv ℂ n (remainingSlots m w)).symm
    (fun k => selectComponents m w (rightComponents n m U (canonicalSlots k.1)) (canonicalSlots k.2))

theorem selectedLeft_components (n m : ℕ) (w : List SpinIndex) (U : MixedInput ℂ n m)
    (s : Fin (remainingSlots n w) → SpinIndex) (t : Fin m → SpinIndex) :
    leftComponents (remainingSlots n w) m (selectedLeft n m w U) t s =
      selectComponents n w (leftComponents n m U t) s := by
  change mixedComponent ℂ (remainingSlots n w) m (onesCount s) (onesCount t) (selectedLeft n m w U) = _
  rw [selectedLeft, mixedComponent_inverse]
  have ht : leftComponents n m U (canonicalSlots (onesCount t)) = leftComponents n m U t := by
    funext a
    simp only [leftComponents, onesCount_canonicalSlots]
  rw [ht]
  exact selected_countSymmetric n w _ (left_countSymmetric n m U t)
    (canonicalSlots (onesCount s)) s (onesCount_canonicalSlots _)

theorem selectedRight_components (n m : ℕ) (w : List SpinIndex) (U : MixedInput ℂ n m)
    (s : Fin n → SpinIndex) (t : Fin (remainingSlots m w) → SpinIndex) :
    rightComponents n (remainingSlots m w) (selectedRight n m w U) s t =
      selectComponents m w (rightComponents n m U s) t := by
  change mixedComponent ℂ n (remainingSlots m w) (onesCount s) (onesCount t) (selectedRight n m w U) = _
  rw [selectedRight, mixedComponent_inverse]
  have hs : rightComponents n m U (canonicalSlots (onesCount s)) = rightComponents n m U s := by
    funext b
    simp only [rightComponents, onesCount_canonicalSlots]
  rw [hs]
  exact selected_countSymmetric m w _ (right_countSymmetric n m U s)
    (canonicalSlots (onesCount t)) t (onesCount_canonicalSlots _)

theorem normalized_actual_left (n m : ℕ) (w : List SpinIndex) (U : MixedInput ℂ n m)
    (t : Fin m → SpinIndex) (hw : w.length ≤ n) :
    normalized n w (diagonal n (leftComponents n m U t)) =
      diagonal (remainingSlots n w) (leftComponents (remainingSlots n w) m (selectedLeft n m w U) t) := by
  rw [normalized_word_diagonal n w _ (left_countSymmetric n m U t) hw]
  apply congrArg (diagonal (remainingSlots n w))
  funext s
  exact (selectedLeft_components n m w U s t).symm

theorem normalized_actual_right (n m : ℕ) (w : List SpinIndex) (U : MixedInput ℂ n m)
    (s : Fin n → SpinIndex) (hw : w.length ≤ m) :
    normalized m w (diagonal m (rightComponents n m U s)) =
      diagonal (remainingSlots m w) (rightComponents n (remainingSlots m w) (selectedRight n m w U) s) := by
  rw [normalized_word_diagonal m w _ (right_countSymmetric n m U s) hw]
  apply congrArg (diagonal (remainingSlots m w))
  funext t
  exact (selectedRight_components n m w U s t).symm

end ProjectiveTwistorEinsteinGerms.ActualTensorSlotDiagonal
end
