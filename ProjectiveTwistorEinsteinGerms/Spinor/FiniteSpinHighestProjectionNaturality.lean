module

public import ProjectiveTwistorEinsteinGerms.Spinor.FiniteBiTensorPullback
public import ProjectiveTwistorEinsteinGerms.Spinor.FiniteSpinOriginalHilbert

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FiniteSpinHighestProjectionNaturality

open FixedTangent Spinor SpinConnectionAlgebra FullSpinGroup FullTensorHermitianNorm
open NestedFreeProjection FiniteBiTensorPullback FiniteSpinOriginalHilbert FiniteSpinCovariantAction
open scoped BigOperators

theorem biPullback_transport {ι κ ι' κ' : Type*}
    [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']
    [DecidableEq ι] [DecidableEq κ] [DecidableEq ι'] [DecidableEq κ']
    (A B : SpinMatrix) (e : ι ≃ ι') (f : κ ≃ κ') (T : BiArray ι' κ') :
    biPullback A B (transport e f T) = transport e f (biPullback A B T) := by
  funext u p
  change (∑ v : ι → SpinIndex,∑ w : κ → SpinIndex,
      ((∏ i : ι,A (v i) (u i)) * (∏ j : κ,B (w j) (p j))) *
        T (v ∘ e.symm) (w ∘ f.symm)) =
    ∑ v : ι' → SpinIndex,∑ w : κ' → SpinIndex,
      ((∏ i : ι',A (v i) ((u ∘ e.symm) i)) * (∏ j : κ',B (w j) ((p ∘ f.symm) j))) * T v w
  apply Fintype.sum_equiv (Equiv.arrowCongr e (Equiv.refl SpinIndex))
  intro v
  apply Fintype.sum_equiv (Equiv.arrowCongr f (Equiv.refl SpinIndex))
  intro w
  change ((∏ i : ι,A (v i) (u i)) * (∏ j : κ,B (w j) (p j))) *
      T (v ∘ e.symm) (w ∘ f.symm) =
    ((∏ i : ι',A (v (e.symm i)) (u (e.symm i))) *
      (∏ j : κ',B (w (f.symm j)) (p (f.symm j)))) * T (v ∘ e.symm) (w ∘ f.symm)
  rw [Equiv.prod_comp e.symm (fun i => A (v i) (u i)),
    Equiv.prod_comp f.symm (fun j => B (w j) (p j))]

/-- Only a readout of the SAME full ordered Hilbert tensor;no norm is replaced. -/
def tensorArray (n m : ℕ) (U : MixedInput ℂ n m) : BiArray (Fin n) (Fin m) :=
  fun s t => fullTensor n m U (s,t)

theorem tensorArray_mixedPullback (A B : SpinMatrix) (n m : ℕ) (U : MixedInput ℂ n m) :
    tensorArray n m (mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) n m U) =
      biPullback A B (tensorArray n m U) := by
  funext s t
  exact fullTensor_matrixPullback_components A B n m U s t

theorem ofInput_transport (r : ℕ) (U : FreePlus ℂ r) :
    HighestSpinor.ofInput U =
      transport (HighestSpinor.numbering r) (Equiv.refl (Fin r)) (tensorArray (r+4) r U) := rfl

/-- ALL actual mixed tensors,from their ALL ordered readouts rather than pure inputs. -/
theorem ofInput_mixedPullback (A B : SpinMatrix) (r : ℕ) (U : FreePlus ℂ r) :
    HighestSpinor.ofInput (mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) (r+4) r U) =
      biPullback A B (HighestSpinor.ofInput U) := by
  rw [ofInput_transport,tensorArray_mixedPullback,← biPullback_transport,
    ← ofInput_transport]

/-- The actual ORIGINAL separately factorial-normalized projection of ANY array. -/
theorem plusProjection_mixedPullback (A B : SpinMatrix) (r : ℕ) (T : HighestSpinor.Array r) :
    HighestSpinor.plusProjection (biPullback A B T) =
      mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) (r+4) r
        (HighestSpinor.plusProjection T) := by
  have h : HighestSpinor.ofInput (HighestSpinor.plusProjection (biPullback A B T)) =
      HighestSpinor.ofInput (mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) (r+4) r
        (HighestSpinor.plusProjection T)) := by
    rw [HighestSpinor.ofInput_plusProjection,ofInput_mixedPullback,
      HighestSpinor.ofInput_plusProjection,biPullback_original_average]
  simpa only [HighestSpinor.inputOf_ofInput] using congrArg HighestSpinor.inputOf h

theorem mixedPullback_comm (A B : SpinMatrix) (n m : ℕ) (U : MixedInput ℂ n m) :
    TensorProduct.comm ℂ (symmetricForms ℂ n) (symmetricForms ℂ m)
        (mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) n m U) =
      mixedPullback (Matrix.toLin' B) (Matrix.toLin' A) m n
        (TensorProduct.comm ℂ (symmetricForms ℂ n) (symmetricForms ℂ m) U) := by
  induction U using TensorProduct.inductionOn with
  | tmul ψ φ => simp only [mixedPullback_tmul,TensorProduct.comm_tmul]
  | add U V hU hV => simp only [map_add,hU,hV]

/-- Large primed array first;the ORIGINAL FreeMinus output is unprimed r,primed r+4. -/
theorem minusProjection_mixedPullback (A B : SpinMatrix) (r : ℕ) (T : HighestSpinor.Array r) :
    HighestSpinor.minusProjection (biPullback B A T) =
      mixedPullback (Matrix.toLin' A) (Matrix.toLin' B) r (r+4)
        (HighestSpinor.minusProjection T) := by
  simp only [HighestSpinor.minusProjection,TensorProduct.comm_symm]
  rw [plusProjection_mixedPullback]
  exact mixedPullback_comm B A (r+4) r (HighestSpinor.plusProjection T)

theorem plusProjection_changedFrame (g : Spin) (r : ℕ) (T : HighestSpinor.Array r) :
    HighestSpinor.plusProjection (biPullback (g.1 : SpinMatrix) (g.2 : SpinMatrix) T) =
      changedFrame g (r+4) r (HighestSpinor.plusProjection T) := by
  simpa only [changedFrame,spinorAction,Matrix.SpecialLinearGroup.toLin'_to_linearMap] using
    plusProjection_mixedPullback (g.1 : SpinMatrix) (g.2 : SpinMatrix) r T

theorem minusProjection_changedFrame (g : Spin) (r : ℕ) (T : HighestSpinor.Array r) :
    HighestSpinor.minusProjection (biPullback (g.2 : SpinMatrix) (g.1 : SpinMatrix) T) =
      changedFrame g r (r+4) (HighestSpinor.minusProjection T) := by
  simpa only [changedFrame,spinorAction,Matrix.SpecialLinearGroup.toLin'_to_linearMap] using
    minusProjection_mixedPullback (g.1 : SpinMatrix) (g.2 : SpinMatrix) r T

theorem plusProjection_active (g : Spin) (r : ℕ) (T : HighestSpinor.Array r) :
    HighestSpinor.plusProjection
        (biPullback ((g.1⁻¹ : Factor) : SpinMatrix) ((g.2⁻¹ : Factor) : SpinMatrix) T) =
      active g (r+4) r (HighestSpinor.plusProjection T) := by
  simpa only [active,Prod.fst_inv,Prod.snd_inv] using plusProjection_changedFrame g⁻¹ r T

theorem minusProjection_active (g : Spin) (r : ℕ) (T : HighestSpinor.Array r) :
    HighestSpinor.minusProjection
        (biPullback ((g.2⁻¹ : Factor) : SpinMatrix) ((g.1⁻¹ : Factor) : SpinMatrix) T) =
      active g r (r+4) (HighestSpinor.minusProjection T) := by
  simpa only [active,Prod.fst_inv,Prod.snd_inv] using minusProjection_changedFrame g⁻¹ r T

end ProjectiveTwistorEinsteinGerms.FiniteSpinHighestProjectionNaturality
