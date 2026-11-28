module

public import ProjectiveTwistorEinsteinGerms.Spinor.ProjectedOriginalTensorCML
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGroupedAnalyticRecordSpace

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.GroupedSpinTensorCML

open FixedTangent Spinor SpinConnectionAlgebra FullTensorHermitianNorm
open FiniteHilbertTensorPower FiniteSpinOriginalHilbert HilbertTensorSlotMultilinear
open FullTensorSlotHilbertBound FiniteSpinCovariantAction NormalizedQGroupedInput FullSpinGroup
open ActualGroupedAnalyticRecordSpace ProjectedOriginalTensorCML
open scoped BigOperators

def mixedEquiv (n m : ℕ) : MixedInput ℂ n m ≃ₗ[ℂ] TensorFiber n m :=
  LinearEquiv.ofBijective (fullTensor n m).rangeRestrict (by
    constructor
    · intro X Y h
      exact fullTensor_injective n m (congrArg Subtype.val h)
    · rintro ⟨T,X,hX⟩
      exact ⟨X,Subtype.ext hX⟩)

theorem mixedEquiv_apply (n m : ℕ) (U : MixedInput ℂ n m) :
    mixedEquiv n m U = tensorInput n m U := rfl

theorem mixedEquiv_symm_norm (n m : ℕ) (X : TensorFiber n m) :
    fullNorm n m ((mixedEquiv n m).symm X) = ‖X‖ := by
  have h := tensorInput_norm n m ((mixedEquiv n m).symm X)
  rw [← mixedEquiv_apply, LinearEquiv.apply_symm_apply] at h
  exact h.symm

def sectorPlus (r : ℕ) : Fiber r →ₗ[ℂ] TensorFiber (r+4) r :=
  (mixedEquiv (r+4) r).toLinearMap.comp
    ((plusProjection r).comp (fiberEquiv r).symm.toLinearMap)

def sectorMinus (r : ℕ) : Fiber r →ₗ[ℂ] TensorFiber r (r+4) :=
  (mixedEquiv r (r+4)).toLinearMap.comp
    ((minusProjection r).comp (fiberEquiv r).symm.toLinearMap)

theorem sectorPlus_fiberEquiv (r : ℕ) (X : GroupedInput r) :
    sectorPlus r (fiberEquiv r X) = tensorInput (r+4) r X.1.1 := by
  change mixedEquiv (r+4) r (plusProjection r ((fiberEquiv r).symm (fiberEquiv r X))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem sectorMinus_fiberEquiv (r : ℕ) (X : GroupedInput r) :
    sectorMinus r (fiberEquiv r X) = tensorInput r (r+4) X.1.2 := by
  change mixedEquiv r (r+4) (minusProjection r ((fiberEquiv r).symm (fiberEquiv r X))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

/-- Recombine the two ORIGINAL images in the SAME grouped Fiber, with scalar zero. -/
def sectorJoin (r : ℕ) :
    (TensorFiber (r+4) r × TensorFiber r (r+4)) →ₗ[ℂ] Fiber r :=
  (fiberEquiv r).toLinearMap.comp
    ((((mixedEquiv (r+4) r).symm.toLinearMap.comp (LinearMap.fst ℂ _ _)).prod
      ((mixedEquiv r (r+4)).symm.toLinearMap.comp (LinearMap.snd ℂ _ _))).prod 0)

theorem sectorJoin_norm_sq (r : ℕ) (P : TensorFiber (r+4) r × TensorFiber r (r+4)) :
    ‖sectorJoin r P‖^2 = ‖P.1‖^2 + ‖P.2‖^2 := by
  change ‖fiberEquiv r (((mixedEquiv (r+4) r).symm P.1,
    (mixedEquiv r (r+4)).symm P.2),0)‖^2 = _
  rw [fiber_norm, groupedNorm_sq, mixedEquiv_symm_norm, mixedEquiv_symm_norm]
  simp

theorem sector_input_norm_sq (r : ℕ) (X : Fiber r) :
    ‖sectorPlus r X‖^2 + ‖sectorMinus r X‖^2 ≤ ‖X‖^2 := by
  rcases (fiberEquiv r).surjective X with ⟨Y,rfl⟩
  rw [sectorPlus_fiberEquiv, sectorMinus_fiberEquiv, tensorInput_norm, tensorInput_norm,
    fiber_norm, groupedNorm_sq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

abbrev Position (r : ℕ) := Fin (r+4) ⊕ Fin r

abbrev GroupSlot (r : ℕ) : Position r ⊕ Unit → Type
  | .inl _ => Operator × Operator
  | .inr _ => Fiber r

instance groupSlotNormedAddCommGroup (r : ℕ) (s : Position r ⊕ Unit) :
    NormedAddCommGroup (GroupSlot r s) := by
  cases s <;> dsimp only [GroupSlot] <;> infer_instance

instance groupSlotNormedSpace (r : ℕ) (s : Position r ⊕ Unit) :
    NormedSpace ℂ (GroupSlot r s) := by
  cases s <;> dsimp only [GroupSlot] <;> infer_instance

def plusFin (r : ℕ) : Position r ≃ Fin ((r+4)+r) := finSumFinEquiv

def minusFin (r : ℕ) : Position r ≃ Fin (r+(r+4)) :=
  (Equiv.sumComm _ _).trans finSumFinEquiv

def plusIndex (r : ℕ) : Fin ((r+4)+r) ⊕ Unit ≃ Position r ⊕ Unit :=
  Equiv.sumCongr (plusFin r).symm (Equiv.refl Unit)

def minusIndex (r : ℕ) : Fin (r+(r+4)) ⊕ Unit ≃ Position r ⊕ Unit :=
  Equiv.sumCongr (minusFin r).symm (Equiv.refl Unit)

def plusInput (r : ℕ) (s : Position r ⊕ Unit) :
    GroupSlot r s →ₗ[ℂ] ProjectedOriginalTensorCML.InputSlot (r+4) r ((plusIndex r).symm s) := by
  cases s with
  | inl _ =>
    change (Operator × Operator) →ₗ[ℂ] Operator
    exact LinearMap.fst ℂ Operator Operator
  | inr _ =>
    change Fiber r →ₗ[ℂ] TensorFiber (r+4) r
    exact sectorPlus r

def minusInput (r : ℕ) (s : Position r ⊕ Unit) :
    GroupSlot r s →ₗ[ℂ] ProjectedOriginalTensorCML.InputSlot r (r+4) ((minusIndex r).symm s) := by
  cases s with
  | inl _ =>
    change (Operator × Operator) →ₗ[ℂ] Operator
    exact LinearMap.snd ℂ Operator Operator
  | inr _ =>
    change Fiber r →ₗ[ℂ] TensorFiber r (r+4)
    exact sectorMinus r

def plusRaw (r : ℕ) : MultilinearMap ℂ (GroupSlot r) (TensorFiber (r+4) r) :=
  ((MultilinearMap.domDomCongrLinearEquiv' ℂ ℂ
    (ProjectedOriginalTensorCML.InputSlot (r+4) r) (TensorFiber (r+4) r) (plusIndex r))
    (projectedCML (r+4) r).toMultilinearMap).compLinearMap (plusInput r)

def minusRaw (r : ℕ) : MultilinearMap ℂ (GroupSlot r) (TensorFiber r (r+4)) :=
  ((MultilinearMap.domDomCongrLinearEquiv' ℂ ℂ
    (ProjectedOriginalTensorCML.InputSlot r (r+4)) (TensorFiber r (r+4)) (minusIndex r))
    (projectedCML r (r+4)).toMultilinearMap).compLinearMap (minusInput r)

def plusOperators (r : ℕ) (z : ∀ s, GroupSlot r s) (i : Fin ((r+4)+r)) : Operator :=
  (z (.inl ((plusFin r).symm i))).1

def minusOperators (r : ℕ) (z : ∀ s, GroupSlot r s) (i : Fin (r+(r+4))) : Operator :=
  (z (.inl ((minusFin r).symm i))).2

theorem plusRaw_apply (r : ℕ) (z : ∀ s, GroupSlot r s) :
    plusRaw r z = projectedCML (r+4) r
      (operatorInputs (r+4) r (plusOperators r z) (sectorPlus r (z (.inr ())))) := by
  unfold plusRaw
  change (projectedCML (r+4) r)
    (((plusIndex r).piCongrLeft' _).symm (fun s => plusInput r s (z s))) = _
  congr 1
  funext s
  rcases (plusIndex r).symm.surjective s with ⟨b,rfl⟩
  rw [Equiv.piCongrLeft'_symm_apply_apply]
  cases b with
  | inl b =>
    change (z (.inl b)).1 = (z (.inl ((plusFin r).symm (plusFin r b)))).1
    rw [Equiv.symm_apply_apply]
  | inr b => cases b; rfl

theorem minusRaw_apply (r : ℕ) (z : ∀ s, GroupSlot r s) :
    minusRaw r z = projectedCML r (r+4)
      (operatorInputs r (r+4) (minusOperators r z) (sectorMinus r (z (.inr ())))) := by
  unfold minusRaw
  change (projectedCML r (r+4))
    (((minusIndex r).piCongrLeft' _).symm (fun s => minusInput r s (z s))) = _
  congr 1
  funext s
  rcases (minusIndex r).symm.surjective s with ⟨b,rfl⟩
  rw [Equiv.piCongrLeft'_symm_apply_apply]
  cases b with
  | inl b =>
    change (z (.inl b)).2 = (z (.inl ((minusFin r).symm (minusFin r b)))).2
    rw [Equiv.symm_apply_apply]
  | inr b => cases b; rfl

def commonProduct (r : ℕ) (z : ∀ s, GroupSlot r s) : ℝ := ∏ i : Position r, ‖z (.inl i)‖

theorem commonProduct_nonneg (r : ℕ) (z : ∀ s, GroupSlot r s) : 0 ≤ commonProduct r z :=
  Finset.prod_nonneg (fun _ _ => norm_nonneg _)

theorem plus_product_bound (r : ℕ) (z : ∀ s, GroupSlot r s) :
    (∏ i, ‖plusOperators r z i‖) ≤ commonProduct r z := by
  calc
    _ ≤ ∏ i, ‖z (.inl ((plusFin r).symm i))‖ :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_fst_le _)
    _ = _ := (plusFin r).symm.prod_comp (fun i => ‖z (.inl i)‖)

theorem minus_product_bound (r : ℕ) (z : ∀ s, GroupSlot r s) :
    (∏ i, ‖minusOperators r z i‖) ≤ commonProduct r z := by
  calc
    _ ≤ ∏ i, ‖z (.inl ((minusFin r).symm i))‖ :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => norm_snd_le _)
    _ = _ := (minusFin r).symm.prod_comp (fun i => ‖z (.inl i)‖)

/-- Both ORIGINAL sectors in their ORIGINAL grouped image;scalar is zero here. -/
def groupedRaw (r : ℕ) : MultilinearMap ℂ (GroupSlot r) (Fiber r) :=
  (sectorJoin r).compMultilinearMap ((plusRaw r).prod (minusRaw r))

theorem groupedRaw_norm_sq (r : ℕ) (z : ∀ s, GroupSlot r s) :
    ‖groupedRaw r z‖^2 = ‖plusRaw r z‖^2 + ‖minusRaw r z‖^2 := by
  change ‖sectorJoin r (plusRaw r z, minusRaw r z)‖^2 = _
  exact sectorJoin_norm_sq r (plusRaw r z, minusRaw r z)

theorem plusRaw_bound (r : ℕ) (z : ∀ s, GroupSlot r s) :
    ‖plusRaw r z‖ ≤ commonProduct r z * ‖sectorPlus r (z (.inr ()))‖ := by
  rw [plusRaw_apply]
  exact (projectedCML_product_bound (r+4) r (plusOperators r z) (sectorPlus r (z (.inr ())))).trans
    (mul_le_mul_of_nonneg_right (plus_product_bound r z) (norm_nonneg _))

theorem minusRaw_bound (r : ℕ) (z : ∀ s, GroupSlot r s) :
    ‖minusRaw r z‖ ≤ commonProduct r z * ‖sectorMinus r (z (.inr ()))‖ := by
  rw [minusRaw_apply]
  exact (projectedCML_product_bound r (r+4) (minusOperators r z) (sectorMinus r (z (.inr ())))).trans
    (mul_le_mul_of_nonneg_right (minus_product_bound r z) (norm_nonneg _))

/-- Common squared-norm estimate adds NO block-count prefactor. -/
theorem groupedRaw_bound (r : ℕ) (z : ∀ s, GroupSlot r s) :
    ‖groupedRaw r z‖ ≤ 1 * ∏ s, ‖z s‖ := by
  let P := commonProduct r z
  have hP : 0 ≤ P := commonProduct_nonneg r z
  have hp := plusRaw_bound r z
  have hm := minusRaw_bound r z
  have hp2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hP (norm_nonneg _))).mpr hp
  have hm2 := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hP (norm_nonneg _))).mpr hm
  have hs : ‖groupedRaw r z‖^2 ≤ (P * ‖z (.inr ())‖)^2 := by
    calc
      _ = ‖plusRaw r z‖^2 + ‖minusRaw r z‖^2 := groupedRaw_norm_sq r z
      _ ≤ (P * ‖sectorPlus r (z (.inr ()))‖)^2 +
          (P * ‖sectorMinus r (z (.inr ()))‖)^2 := add_le_add hp2 hm2
      _ = P^2 * (‖sectorPlus r (z (.inr ()))‖^2 + ‖sectorMinus r (z (.inr ()))‖^2) := by ring
      _ ≤ P^2 * ‖z (.inr ())‖^2 := mul_le_mul_of_nonneg_left
        (sector_input_norm_sq r _) (sq_nonneg P)
      _ = _ := by ring
  have h := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hP (norm_nonneg _))).mp hs
  simpa only [P, commonProduct, one_mul, Fintype.prod_sum_type, Fintype.prod_unique] using h

def groupedCML (r : ℕ) : ContinuousMultilinearMap ℂ (GroupSlot r) (Fiber r) :=
  (groupedRaw r).mkContinuous 1 (groupedRaw_bound r)

theorem groupedCML_norm_le (r : ℕ) : ‖groupedCML r‖ ≤ 1 :=
  (groupedRaw r).mkContinuous_norm_le zero_le_one (groupedRaw_bound r)

def pairMatrices (r : ℕ) (A B : SpinMatrix) : Position r → Operator × Operator
  | .inl _ => (positiveOperator A, positiveOperator B)
  | .inr _ => (positiveOperator B, positiveOperator A)

def groupInputs (r : ℕ) (A B : SpinMatrix) (X : GroupedInput r) : ∀ s, GroupSlot r s
  | .inl i => pairMatrices r A B i
  | .inr _ => fiberEquiv r X

theorem plusOperators_groupInputs (r : ℕ) (A B : SpinMatrix) (X : GroupedInput r) :
    plusOperators r (groupInputs r A B X) = fun i => positiveOperator (matrices A B (r+4) r i) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [plusOperators, groupInputs, pairMatrices, plusFin, matrices]
  · simp [plusOperators, groupInputs, pairMatrices, plusFin, matrices]

theorem minusOperators_groupInputs (r : ℕ) (A B : SpinMatrix) (X : GroupedInput r) :
    minusOperators r (groupInputs r A B X) = fun i => positiveOperator (matrices A B r (r+4) i) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp [minusOperators, groupInputs, pairMatrices, minusFin, matrices]
  · simp [minusOperators, groupInputs, pairMatrices, minusFin, matrices]

theorem plusRaw_groupInputs (r : ℕ) (A B : SpinMatrix) (X : GroupedInput r) :
    plusRaw r (groupInputs r A B X) =
      tensorInput (r+4) r (mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) (r+4) r X.1.1) := by
  rw [plusRaw_apply, plusOperators_groupInputs]
  change projectedCML (r+4) r (operatorInputs (r+4) r _ (sectorPlus r (fiberEquiv r X))) = _
  rw [sectorPlus_fiberEquiv]
  exact projectedCML_matrixInputs A B (r+4) r X.1.1

theorem minusRaw_groupInputs (r : ℕ) (A B : SpinMatrix) (X : GroupedInput r) :
    minusRaw r (groupInputs r A B X) =
      tensorInput r (r+4) (mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) r (r+4) X.1.2) := by
  rw [minusRaw_apply, minusOperators_groupInputs]
  change projectedCML r (r+4) (operatorInputs r (r+4) _ (sectorMinus r (fiberEquiv r X))) = _
  rw [sectorMinus_fiberEquiv]
  exact projectedCML_matrixInputs A B r (r+4) X.1.2

/-- Tensor part of the actual matrix action, with scalar output zero. -/
theorem groupedCML_groupInputs (r : ℕ) (A B : SpinMatrix) (X : GroupedInput r) :
    groupedCML r (groupInputs r A B X) = fiberEquiv r
      ((mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) (r+4) r X.1.1,
        mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) r (r+4) X.1.2),0) := by
  change sectorJoin r (plusRaw r (groupInputs r A B X),minusRaw r (groupInputs r A B X)) = _
  rw [plusRaw_groupInputs, minusRaw_groupInputs]
  change fiberEquiv r (((mixedEquiv (r+4) r).symm (tensorInput (r+4) r _),
    (mixedEquiv r (r+4)).symm (tensorInput r (r+4) _)),0) = _
  rw [← mixedEquiv_apply, ← mixedEquiv_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.symm_apply_apply]

/-- The fixed Lambda contribution is LINEAR in the original input,not in matrix slots. -/
def lambdaLinear (r : ℕ) : Fiber r →ₗ[ℂ] Fiber r :=
  (fiberEquiv r).toLinearMap.comp
    ((0 : Fiber r →ₗ[ℂ] (MixedInput ℂ (r+4) r × MixedInput ℂ r (r+4))).prod
      ((LinearMap.snd ℂ _ _).comp (fiberEquiv r).symm.toLinearMap))

theorem lambdaLinear_fiberEquiv (r : ℕ) (X : GroupedInput r) :
    lambdaLinear r (fiberEquiv r X) = fiberEquiv r ((0,0),X.2) := by
  change fiberEquiv r ((0,0),((fiberEquiv r).symm (fiberEquiv r X)).2) = _
  rw [LinearEquiv.symm_apply_apply]

theorem lambdaLinear_bound (r : ℕ) (X : Fiber r) : ‖lambdaLinear r X‖ ≤ ‖X‖ := by
  rcases (fiberEquiv r).surjective X with ⟨Y,rfl⟩
  rw [lambdaLinear_fiberEquiv, fiber_norm, fiber_norm]
  apply (sq_le_sq₀ (groupedNorm_nonneg _ _) (groupedNorm_nonneg _ _)).mp
  rw [groupedNorm_sq, groupedNorm_sq]
  have hp := sq_nonneg (fullNorm (r+4) r Y.1.1)
  have hm := sq_nonneg (fullNorm r (r+4) Y.1.2)
  simp only [fullNorm, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  change (∑ k : ScalarIndex r, ‖Y.2 k‖^2) ≤
    fullNorm (r+4) r Y.1.1 ^2 + fullNorm r (r+4) Y.1.2 ^2 + ∑ k : ScalarIndex r, ‖Y.2 k‖^2
  linarith

def lambdaCLM (r : ℕ) : Fiber r →L[ℂ] Fiber r :=
  (lambdaLinear r).mkContinuous 1 (fun X => by simpa only [one_mul] using lambdaLinear_bound r X)

theorem lambdaCLM_norm_le (r : ℕ) : ‖lambdaCLM r‖ ≤ 1 :=
  (lambdaLinear r).mkContinuous_norm_le zero_le_one
    (fun X => by simpa only [one_mul] using lambdaLinear_bound r X)

theorem lambdaCLM_fiberEquiv (r : ℕ) (X : GroupedInput r) :
    lambdaCLM r (fiberEquiv r X) = fiberEquiv r ((0,0),X.2) := lambdaLinear_fiberEquiv r X

/-- BOTH original native sectors AND prescribed Lambda equal the SAME actual matrix pullback. -/
theorem actual_matrix_diagonal (r : ℕ) (A B : SpinMatrix) (X : GroupedInput r) :
    groupedCML r (groupInputs r A B X) + lambdaCLM r (fiberEquiv r X) = fiberEquiv r
      ((mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) (r+4) r X.1.1,
        mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) r (r+4) X.1.2),X.2) := by
  rw [groupedCML_groupInputs, lambdaCLM_fiberEquiv, ← map_add]
  congr 1
  exact Prod.ext (Prod.ext (add_zero _) (add_zero _)) (zero_add _)

/-- Active full Spin uses EXPLICIT GROUP inverse labels in the genuine native matrices. -/
theorem active_fullSpin_diagonal (g : FullSpinGroup.Spin) (r : ℕ) (X : GroupedInput r) :
    groupedCML r (groupInputs r ((g.1⁻¹ : FullSpinGroup.Factor) : SpinMatrix)
      ((g.2⁻¹ : FullSpinGroup.Factor) : SpinMatrix) X) + lambdaCLM r (fiberEquiv r X) =
      fiberEquiv r (groupedAction g r X) := by
  simpa only [groupedAction, active, changedFrame, Prod.fst_inv, Prod.snd_inv, spinorAction,
    Matrix.SpecialLinearGroup.toLin'_to_linearMap] using
      actual_matrix_diagonal r ((g.1⁻¹ : FullSpinGroup.Factor) : SpinMatrix)
        ((g.2⁻¹ : FullSpinGroup.Factor) : SpinMatrix) X

/-- The manuscript's changed-frame label is the inverse ACTIVE label. -/
theorem changed_frame_fullSpin_diagonal (g : FullSpinGroup.Spin) (r : ℕ) (X : GroupedInput r) :
    groupedCML r (groupInputs r (g.1 : SpinMatrix) (g.2 : SpinMatrix) X) +
      lambdaCLM r (fiberEquiv r X) = fiberEquiv r (groupedAction g⁻¹ r X) := by
  simpa only [Prod.fst_inv, Prod.snd_inv, inv_inv] using active_fullSpin_diagonal g⁻¹ r X

end ProjectiveTwistorEinsteinGerms.GroupedSpinTensorCML
