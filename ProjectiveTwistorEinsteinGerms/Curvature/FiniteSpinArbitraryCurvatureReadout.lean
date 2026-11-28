module

public import ProjectiveTwistorEinsteinGerms.Spinor.FiniteBiTensorPullback
public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteSpinOriginalChiralContraction
public import ProjectiveTwistorEinsteinGerms.Curvature.SpinInverseMetricRicciNaturality

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FiniteSpinArbitraryCurvatureReadout

open FixedTangent Spinor SpinConnectionAlgebra FullSpinGroup TensorCurvature OrderZeroCurvature
open NestedFreeProjection ChiralCurvatureAction FiniteBiTensorPullback
open FiniteSpinOriginalChiralContraction FiniteSpinNativeTensorAction
open scoped BigOperators

def curvatureSlots : TensorCurvature.Slots 0 ≃ Fin 4 where
  toFun := Sum.elim Fin.elim0 id
  invFun := Sum.inr
  left_inv s := by
    cases s with
    | inl i => exact Fin.elim0 i
    | inr i => rfl
  right_inv _ := rfl

/-- The SAME original full curvature Form,with only its empty derivative block removed. -/
def curvatureForm (T : Tensor) :
    MultilinearMap ℂ (fun _ : Fin 4 => TensorCurvature.Vector) ℂ :=
  (tensor (fun _ : Fin 0 → Index => T)).domDomCongr curvatureSlots

theorem curvatureForm_basis (T : Tensor) (q : Fin 4 → Index) :
    curvatureForm T (fun s => Pi.single (q s) 1) = T (q 0) (q 1) (q 2) (q 3) := by
  rw [curvatureForm,MultilinearMap.domDomCongr_apply]
  exact tensor_basis (fun _ : Fin 0 → Index => T) (fun s => q (curvatureSlots s))

/-- Changed-frame evaluation on ALL four independent original curvature slots. -/
def curvaturePullback (g : Spin) (T : Tensor) : Tensor := fun a b c d =>
  curvatureForm T (fun s => vectorAction g (Pi.single (![a,b,c,d] s) 1))

/-- Exact bridge to the ACTUAL all-slot native Form action,not a proxy transform. -/
theorem curvaturePullback_original (g : Spin) (T : Tensor) (a b c d : Index) :
    curvaturePullback g T a b c d =
      components (changedFrame g 0 (tensor (fun _ : Fin 0 → Index => T))) ![] a b c d := by
  rw [curvaturePullback,curvatureForm,MultilinearMap.domDomCongr_apply]
  simp only [components,FiniteSpinNativeTensorAction.changedFrame_apply]
  apply congrArg (tensor (fun _ : Fin 0 → Index => T))
  funext s
  cases s with
  | inl i => exact Fin.elim0 i
  | inr i => rfl

theorem multilinear_vector_basis {σ : Type*} [Fintype σ] [DecidableEq σ]
    (g : Spin) (f : MultilinearMap ℂ (fun _ : σ => TensorCurvature.Vector) ℂ)
    (u : σ → Index) :
    f (fun s => vectorAction g (Pi.single (u s) 1)) =
      ∑ q : σ → Index,(∏ s : σ,vectorMatrix g (q s) (u s)) *
        f (fun s => Pi.single (q s) 1) := by
  simp_rw [SpinInverseMetricRicciNaturality.vectorAction_basis_expansion]
  rw [f.map_sum]
  simp_rw [f.map_smul_univ,smul_eq_mul]

/-- Exact factorization of the ACTUAL vector action into its two finite spin kernels. -/
theorem curvaturePullback_bi (g : Spin) (T : Tensor) (u p : Fin 4 → SpinIndex) :
    biTensor (curvaturePullback g T) u p =
      biPullback (g.1 : SpinMatrix) (g.2 : SpinMatrix) (biTensor T) u p := by
  have ht : ![(u 0,p 0),(u 1,p 1),(u 2,p 2),(u 3,p 3)] = fun s => (u s,p s) := by
    funext s
    fin_cases s <;> rfl
  rw [biTensor,curvaturePullback]
  rw [ht,multilinear_vector_basis,sum_paired_assignments]
  simp only [vectorMatrix,Finset.prod_mul_distrib,curvatureForm_basis,biPullback_apply,biTensor]

/-- The contracted spin factor disappears on EVERY array,without curvature hypotheses. -/
theorem contraction_biPullback {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : SpinMatrix) (B : Factor) (T : BiArray ι (Fin 4)) (u : ι → SpinIndex) :
    contraction (fun p => biPullback A (B : SpinMatrix) T u p) =
      ∑ v : ι → SpinIndex,(∏ i : ι,A (v i) (u i)) * contraction (T v) := by
  classical
  have he : (fun p => biPullback A (B : SpinMatrix) T u p) =
      ∑ v : ι → SpinIndex,(∏ i : ι,A (v i) (u i)) • fourPullback (B : SpinMatrix) (T v) := by
    funext p
    simp only [biPullback_apply,fourPullback,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _hv
    apply Finset.sum_congr rfl
    intro w _hw
    ring
  rw [he,map_sum]
  simp only [map_smul,smul_eq_mul,contraction_factor]

theorem readPlus_as_contraction (T : Tensor) (u : Fin 4 → SpinIndex) :
    readPlus T (u 0) (u 1) (u 2) (u 3) = contraction (fun p => biTensor T u p) := rfl

theorem readMinus_as_contraction (T : Tensor) (u : Fin 4 → SpinIndex) :
    readMinus T (u 0) (u 1) (u 2) (u 3) = contraction (fun p => biTensor T p u) := rfl

/-- Original positive readout of an ARBITRARY four-covariant tensor. -/
theorem readPlus_curvaturePullback (g : Spin) (T : Tensor) (u : Fin 4 → SpinIndex) :
    readPlus (curvaturePullback g T) (u 0) (u 1) (u 2) (u 3) =
      fourPullback (g.1 : SpinMatrix)
        (fun v => readPlus T (v 0) (v 1) (v 2) (v 3)) u := by
  rw [readPlus_as_contraction]
  simp_rw [curvaturePullback_bi]
  exact contraction_biPullback (g.1 : SpinMatrix) g.2 (biTensor T) u

/-- Original negative readout keeps the independent second factor,NO conjugation. -/
theorem readMinus_curvaturePullback (g : Spin) (T : Tensor) (u : Fin 4 → SpinIndex) :
    readMinus (curvaturePullback g T) (u 0) (u 1) (u 2) (u 3) =
      fourPullback (g.2 : SpinMatrix)
        (fun v => readMinus T (v 0) (v 1) (v 2) (v 3)) u := by
  rw [readMinus_as_contraction]
  have he : (fun p => biTensor (curvaturePullback g T) p u) =
      fun p => biPullback (g.2 : SpinMatrix) (g.1 : SpinMatrix)
        (fun v w => biTensor T w v) u p := by
    funext p
    rw [curvaturePullback_bi]
    exact (congrFun (congrFun
      (biPullback_flip (g.1 : SpinMatrix) (g.2 : SpinMatrix) (biTensor T)) u) p).symm
  rw [he]
  exact contraction_biPullback (g.2 : SpinMatrix) g.1 (fun v w => biTensor T w v) u

end ProjectiveTwistorEinsteinGerms.FiniteSpinArbitraryCurvatureReadout
