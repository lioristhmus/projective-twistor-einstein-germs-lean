module

public import ProjectiveTwistorEinsteinGerms.Curvature.OriginalComplexSpinCandidate
public import Mathlib.LinearAlgebra.Multilinear.Curry

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalOuterPointSpinInsertion

open FixedTangent PlaneWaves TensorCurvature HighestCurvature FullSpinGroup
open OriginalRecordPointHorizontal ActualMarkedFrameSpinNaturality FiniteSpinAllJetProjection
open scoped BigOperators

/-- One new OUTERMOST derivative;all other ordered slots stay independent. -/
def outerArguments (r : ℕ) (a : TensorCurvature.Vector)
    (v : TensorCurvature.Slots r → TensorCurvature.Vector) :
    TensorCurvature.Slots (r+1) → TensorCurvature.Vector :=
  Sum.elim (Fin.cons a (fun i => v (.inl i))) (fun j => v (.inr j))

/-- Actual partial evaluation of the original full ordered Form,not a symmetrization. -/
def outerInsertion (a : TensorCurvature.Vector) (r : ℕ) (f : TensorCurvature.Form (r+1)) :
    TensorCurvature.Form r := ((MultilinearMap.currySum f).curryLeft a).uncurrySum

theorem outerInsertion_apply (a : TensorCurvature.Vector) (r : ℕ)
    (f : TensorCurvature.Form (r+1)) (v : TensorCurvature.Slots r → TensorCurvature.Vector) :
    outerInsertion a r f v = f (outerArguments r a v) := rfl

theorem outerArguments_basis (r : ℕ) (h : Index) (v : Fin r → Index) (b c d e : Index) :
    outerArguments r (Pi.single h (1 : ℂ))
      (fun s => Pi.single (joint v b c d e s) 1) =
      fun s => Pi.single (joint (Fin.cons h v) b c d e s) 1 := by
  funext s
  cases s with
  | inl i => exact Fin.cases rfl (fun _ => rfl) i
  | inr i => rfl

theorem outerInsertion_basis (a : TensorCurvature.Vector) (r : ℕ)
    (f : TensorCurvature.Form (r+1)) (v : TensorCurvature.Slots r → TensorCurvature.Vector) :
    outerInsertion a r f v = ∑ i : Index, a i * outerInsertion (Pi.single i 1) r f v := by
  change ((MultilinearMap.currySum f).curryLeft a) (fun i => v (.inl i))
      (fun j => v (.inr j)) =
    ∑ i : Index, a i * ((MultilinearMap.currySum f).curryLeft (Pi.single i 1))
      (fun k => v (.inl k)) (fun j => v (.inr j))
  calc
    _ = ((MultilinearMap.currySum f).curryLeft
        (∑ i : Index, a i • Pi.single i (1 : ℂ)))
        (fun i => v (.inl i)) (fun j => v (.inr j)) := by
      rw [← vector_basis_expansion a]
    _ = _ := by
      simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul]

/-- Exact equality with the EXISTING prePoint,including its original coefficient ONE. -/
theorem outerInsertion_components (a : TensorCurvature.Vector) (r : ℕ)
    (f : TensorCurvature.Form (r+1)) :
    components (outerInsertion a r f) = prePoint a r (components f) := by
  funext v b c d e
  change outerInsertion a r f (fun s => Pi.single (joint v b c d e s) 1) =
    ∑ i : Index, a i * components f (Fin.cons i v) b c d e
  rw [outerInsertion_basis]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [outerInsertion_apply,outerArguments_basis]
  rfl

theorem tensor_prePoint (a : TensorCurvature.Vector) (r : ℕ)
    (f : TensorCurvature.Form (r+1)) :
    tensor (prePoint a r (components f)) = outerInsertion a r f := by
  apply components_injective r
  rw [components_tensor,outerInsertion_components]

theorem outerArguments_map (r : ℕ)
    (L : TensorCurvature.Vector →ₗ[ℂ] TensorCurvature.Vector)
    (a : TensorCurvature.Vector) (v : TensorCurvature.Slots r → TensorCurvature.Vector) :
    (fun s => L (outerArguments r a v s)) =
      outerArguments r (L a) (fun s => L (v s)) := by
  funext s
  cases s with
  | inl i => exact Fin.cases rfl (fun _ => rfl) i
  | inr i => rfl

/-- Naturality for ANY linear map in ALL remaining ordered slots. -/
theorem outerInsertion_pullback (L : TensorCurvature.Vector →ₗ[ℂ] TensorCurvature.Vector)
    (a : TensorCurvature.Vector) (r : ℕ) (f : TensorCurvature.Form (r+1)) :
    outerInsertion a r (FiniteSpinNativeTensorAction.pullback L (r+1) f) =
      FiniteSpinNativeTensorAction.pullback L r (outerInsertion (L a) r f) := by
  ext v
  change f (fun s => L (outerArguments r a v s)) =
    f (outerArguments r (L a) (fun s => L (v s)))
  rw [outerArguments_map]

/-- Active g acts by g inverse in all tensor arguments,and by g on the direction. -/
theorem outerInsertion_active (g : Spin) (a : TensorCurvature.Vector) (r : ℕ)
    (f : TensorCurvature.Form (r+1)) :
    outerInsertion (vectorAction g a) r (FiniteSpinNativeTensorAction.active g (r+1) f) =
      FiniteSpinNativeTensorAction.active g r (outerInsertion a r f) := by
  have hi : vectorAction g⁻¹ (vectorAction g a) = a := by
    rw [map_inv]
    exact (vectorAction g).symm_apply_apply a
  change outerInsertion (vectorAction g a) r
      (FiniteSpinNativeTensorAction.pullback (vectorAction g⁻¹).toLinearMap (r+1) f) =
    FiniteSpinNativeTensorAction.pullback (vectorAction g⁻¹).toLinearMap r (outerInsertion a r f)
  rw [outerInsertion_pullback]
  simp only [LinearEquiv.coe_coe,hi]

/-- The original Jet insertion and the ACTUAL native action;no scalar subtraction. -/
theorem prePoint_active (g : Spin) (a : TensorCurvature.Vector) (r : ℕ)
    (f : TensorCurvature.Form (r+1)) :
    prePoint (vectorAction g a) r
        (components (FiniteSpinNativeTensorAction.active g (r+1) f)) =
      jetPullback g⁻¹ r (prePoint a r (components f)) := by
  calc
    _ = components (outerInsertion (vectorAction g a) r
        (FiniteSpinNativeTensorAction.active g (r+1) f)) :=
      (outerInsertion_components _ _ _).symm
    _ = components (FiniteSpinNativeTensorAction.active g r (outerInsertion a r f)) :=
      congrArg components (outerInsertion_active g a r f)
    _ = _ := by
      rw [jetPullback_apply,tensor_prePoint]
      rfl

end ProjectiveTwistorEinsteinGerms.OriginalOuterPointSpinInsertion
