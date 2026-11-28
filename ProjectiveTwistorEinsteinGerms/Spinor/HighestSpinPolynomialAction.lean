module

public import ProjectiveTwistorEinsteinGerms.Spinor.TwoSpinPolynomialAction
public import ProjectiveTwistorEinsteinGerms.Curvature.JetSpinProjection

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.HighestSpinPolynomialAction

open FixedTangent Spinor SpinConnectionAlgebra NestedFreeProjection AveragedTensorDiagonal
open TwoSpinSlotAction TwoSpinPolynomialAction BiTensorDiagonal JetSpinProjection
open scoped BigOperators

/-- Original derivative/Weyl slot numbering; only the index type is transported. -/
def numbered (r : ℕ) (T : HighestSpinor.Array r) : TensorArray (r + 4) r :=
  fun s p => T (s ∘ HighestSpinor.numbering r) p

theorem update_equiv {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (s : κ → SpinIndex) (i : ι) (b : SpinIndex) :
    Function.update s (e i) b ∘ e = Function.update (s ∘ e) i b := by
  funext k
  by_cases h : k = i
  · subst k; simp
  · have he : e k ≠ e i := fun hki => h (e.injective hki)
    simp only [Function.comp_apply, Function.update_of_ne h, Function.update_of_ne he]

theorem numbered_left (A : SpinMatrix) (r : ℕ) (T : HighestSpinor.Array r) :
    numbered r (leftAction A T) = leftAction A (numbered r T) := by
  funext s p
  change (∑ i : HighestSpinor.Slots r, ∑ b : SpinIndex,
    A b ((s ∘ HighestSpinor.numbering r) i) *
      T (Function.update (s ∘ HighestSpinor.numbering r) i b) p) =
    ∑ i : Fin (r + 4), ∑ b : SpinIndex,
      A b (s i) * T (Function.update s i b ∘ HighestSpinor.numbering r) p
  calc
    _ = ∑ i : Fin (r + 4), ∑ b : SpinIndex,
        A b ((s ∘ HighestSpinor.numbering r) ((HighestSpinor.numbering r).symm i)) *
          T (Function.update (s ∘ HighestSpinor.numbering r)
            ((HighestSpinor.numbering r).symm i) b) p :=
      ((HighestSpinor.numbering r).symm.sum_comp (fun i => ∑ b : SpinIndex,
        A b ((s ∘ HighestSpinor.numbering r) i) *
          T (Function.update (s ∘ HighestSpinor.numbering r) i b) p)).symm
    _ = _ := by
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro b _
      apply congrArg (fun u => A b (s i) * T u p)
      have h : Function.update s i b ∘ HighestSpinor.numbering r =
          Function.update (s ∘ HighestSpinor.numbering r) ((HighestSpinor.numbering r).symm i) b := by
        simpa only [Equiv.apply_symm_apply] using
          update_equiv (HighestSpinor.numbering r) s ((HighestSpinor.numbering r).symm i) b
      exact h.symm

theorem numbered_right (B : SpinMatrix) (r : ℕ) (T : HighestSpinor.Array r) :
    numbered r (rightAction B T) = rightAction B (numbered r T) := by
  funext s p
  rfl

theorem numbered_action (A B : SpinMatrix) (r : ℕ) (T : HighestSpinor.Array r) :
    numbered r (action A B T) = action A B (numbered r T) := by
  change numbered r (leftAction A T + rightAction B T) = _
  have ha : numbered r (leftAction A T + rightAction B T) =
      numbered r (leftAction A T) + numbered r (rightAction B T) := rfl
  rw [ha, numbered_left, numbered_right]
  rfl

theorem numbered_average (r : ℕ) (T : HighestSpinor.Array r) :
    numbered r (HighestSpinor.average T) = NestedFreeProjection.average (numbered r T) := by
  change transport (HighestSpinor.numbering r).symm (Equiv.refl (Fin r))
    (HighestSpinor.average T) =
      NestedFreeProjection.average (transport (HighestSpinor.numbering r).symm (Equiv.refl (Fin r)) T)
  rw [← average_eq_original r T]
  exact (average_transport (HighestSpinor.numbering r).symm (Equiv.refl (Fin r)) T).symm

theorem numbered_ofInput (r : ℕ) (U : FreePlus ℂ r) :
    numbered r (HighestSpinor.ofInput U) = tensorArray (r + 4) r U := by
  funext s p
  have hc : HighestSpinor.count (s ∘ HighestSpinor.numbering r) = onesCount s := by
    unfold HighestSpinor.count
    congr 1
    funext i
    simp
  change mixedComponent ℂ (r + 4) r (HighestSpinor.count (s ∘ HighestSpinor.numbering r))
    (onesCount p) U = _
  rw [hc]
  rfl

theorem plusProjection_averaged (r : ℕ) (T : HighestSpinor.Array r) :
    HighestSpinor.plusProjection T = averagedTensor (r + 4) r (numbered r T) := by
  apply mixedComponent_ext ℂ
  intro i j
  unfold HighestSpinor.plusProjection HighestSpinor.inputOf averagedTensor
  rw [mixedComponent_inverse, mixedComponent_inverse]
  change HighestSpinor.average T (HighestSpinor.canonical i) (canonicalSlots j) =
    NestedFreeProjection.average (numbered r T) (canonicalSlots i) (canonicalSlots j)
  rw [← numbered_average]
  rfl

theorem tensorArray_comm (n m : ℕ) (U : MixedInput ℂ n m) :
    tensorArray m n (TensorProduct.comm ℂ (symmetricForms ℂ n) (symmetricForms ℂ m) U) =
      fun s p => tensorArray n m U p s := by
  funext s p
  exact mixedComponent_comm ℂ n m U (onesCount p) (onesCount s)

theorem numbered_ofNegative (r : ℕ) (U : FreeMinus ℂ r) :
    numbered r (HighestSpinor.ofNegative U) = fun s p => tensorArray r (r + 4) U p s := by
  change numbered r (HighestSpinor.ofInput
    (TensorProduct.comm ℂ (symmetricForms ℂ r) (symmetricForms ℂ (r + 4)) U)) = _
  rw [numbered_ofInput, tensorArray_comm]

theorem average_flip {ι κ : Type*} [Fintype ι] [Fintype κ] (T : BiArray ι κ) :
    NestedFreeProjection.average (fun p u => T u p) =
      fun p u => NestedFreeProjection.average T u p := by
  classical
  funext p u
  simp only [NestedFreeProjection.average]
  rw [Finset.sum_comm,
    mul_comm (Fintype.card (Equiv.Perm κ) : ℂ) (Fintype.card (Equiv.Perm ι) : ℂ)]

theorem averagedTensor_comm (n m : ℕ) (T : TensorArray n m) :
    TensorProduct.comm ℂ (symmetricForms ℂ n) (symmetricForms ℂ m) (averagedTensor n m T) =
      averagedTensor m n (fun p u => T u p) := by
  apply mixedComponent_ext ℂ
  intro i j
  rw [mixedComponent_comm ℂ n m (averagedTensor n m T) j i]
  unfold averagedTensor
  rw [mixedComponent_inverse, mixedComponent_inverse]
  change NestedFreeProjection.average T (canonicalSlots j) (canonicalSlots i) =
    NestedFreeProjection.average (fun p u => T u p) (canonicalSlots i) (canonicalSlots j)
  rw [average_flip]

theorem plusInputAction_averaged (A B : SpinMatrix) (r : ℕ) (U : FreePlus ℂ r) :
    plusInputAction A B r U = averagedTensor (r + 4) r (action A B (tensorArray (r + 4) r U)) := by
  unfold plusInputAction
  rw [plusProjection_averaged, numbered_action, numbered_ofInput]

theorem minusInputAction_averaged (A B : SpinMatrix) (r : ℕ) (U : FreeMinus ℂ r) :
    minusInputAction A B r U = averagedTensor r (r + 4) (action A B (tensorArray r (r + 4) U)) := by
  apply (TensorProduct.comm ℂ (symmetricForms ℂ r) (symmetricForms ℂ (r + 4))).injective
  unfold minusInputAction HighestSpinor.minusProjection
  rw [LinearEquiv.apply_symm_apply, plusProjection_averaged, numbered_action,
    numbered_ofNegative, averagedTensor_comm, action_flip]

/-- The exact original highest-slot projection has the original joint polynomial. -/
theorem joint_plusInputAction (A B : SpinMatrix) (r : ℕ) (U : FreePlus ℂ r) :
    jointDiagonal (r + 4) r (plusInputAction A B r U) =
      leftPolynomialAction A (jointDiagonal (r + 4) r U) +
        rightPolynomialAction B (jointDiagonal (r + 4) r U) := by
  rw [plusInputAction_averaged]
  exact joint_averaged_action A B (r + 4) r U

theorem joint_minusInputAction (A B : SpinMatrix) (r : ℕ) (U : FreeMinus ℂ r) :
    jointDiagonal r (r + 4) (minusInputAction A B r U) =
      leftPolynomialAction A (jointDiagonal r (r + 4) U) +
        rightPolynomialAction B (jointDiagonal r (r + 4) U) := by
  rw [minusInputAction_averaged]
  exact joint_averaged_action A B r (r + 4) U

end ProjectiveTwistorEinsteinGerms.HighestSpinPolynomialAction
end
