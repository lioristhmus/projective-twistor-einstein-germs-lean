module

public import ProjectiveTwistorEinsteinGerms.Analysis.FullSpinRecordJointAnalytic
public import ProjectiveTwistorEinsteinGerms.Spinor.OriginalSpinGeneratorHilbert

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalSpinTensorDerivative

open FixedTangent Spinor SpinConnectionAlgebra FullSpinGroup
open FullTensorHermitianNorm FiniteSpinCovariantAction FiniteSpinOriginalHilbert
open TwoSpinSlotAction OriginalSpinGeneratorHilbert AveragedTensorDiagonal
open OriginalSpinInfinitesimalGroupCurve
open scoped BigOperators TensorProduct

private theorem derivative_pi {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)]
    {f : ℂ → ∀ i, E i} {d : ∀ i, E i} {x : ℂ} :
    HasDerivAt f d x ↔ ∀ i, HasDerivAt (fun z => f z i) (d i) x :=
  hasFDerivAtFilter_pi'

/-- Finite basis expansion constructs a continuous version of the SAME form.
No norm instance or symmetry hypothesis is changed. -/
def formCML (n : ℕ) (f : MultilinearMap ℂ (fun _ : Fin n => Space ℂ) ℂ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin n => Space ℂ) ℂ :=
  ∑ q : Fin n → SpinIndex, f (fun i => basisVector ℂ (q i)) •
    (ContinuousMultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compContinuousLinearMap
      (fun i => ContinuousLinearMap.proj (q i))

theorem formCML_apply (n : ℕ) (f : MultilinearMap ℂ (fun _ : Fin n => Space ℂ) ℂ)
    (v : Fin n → Space ℂ) : formCML n f v = f v := by
  have hv : v = fun i => ∑ b : SpinIndex, v i b • basisVector ℂ b := by
    funext i c
    fin_cases c <;> simp [basisVector, Pi.single_apply]
  conv_rhs => rw [hv, f.map_sum]
  simp only [formCML, sum_apply, smul_apply, smul_eq_mul,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebra_apply, ContinuousLinearMap.proj_apply,
    f.map_smul_univ]
  apply Finset.sum_congr rfl
  intro q _
  exact mul_comm _ _

/-- Every argument contributes once, including n=0. -/
theorem form_curve_hasDerivAt (n : ℕ)
    (f : MultilinearMap ℂ (fun _ : Fin n => Space ℂ) ℂ)
    (v : ℂ → Fin n → Space ℂ) (d : Fin n → Space ℂ)
    (hv : ∀ i, HasDerivAt (fun z => v z i) (d i) 0) :
    HasDerivAt (fun z => f (v z))
      (∑ i, f (Function.update (v 0) i (d i))) 0 := by
  have h := ((formCML n f).hasFDerivAt (v 0)).comp_hasDerivAt 0 (derivative_pi.mpr hv)
  change HasDerivAt (fun z => formCML n f (v z))
    ((formCML n f).linearDeriv (v 0) d) 0 at h
  simpa only [ContinuousMultilinearMap.linearDeriv_apply, formCML_apply] using h

theorem matrix_basis_hasDerivAt (A : ℂ → SpinMatrix) (D : SpinMatrix)
    (hA : ∀ i j, HasDerivAt (fun z => A z i j) (D i j) 0) (b : SpinIndex) :
    HasDerivAt (fun z => Matrix.toLin' (A z) (basisVector ℂ b))
      (Matrix.toLin' D (basisVector ℂ b)) 0 := by
  apply derivative_pi.mpr
  intro c
  change HasDerivAt (fun z => ∑ j : SpinIndex, A z c j * basisVector ℂ b j)
    (∑ j : SpinIndex, D c j * basisVector ℂ b j) 0
  exact HasDerivAt.fun_sum (fun j _ => (hA c j).mul_const _)

theorem form_matrix_hasDerivAt (n : ℕ)
    (f : MultilinearMap ℂ (fun _ : Fin n => Space ℂ) ℂ)
    (A : ℂ → SpinMatrix) (D : SpinMatrix) (hzero : A 0 = 1)
    (hA : ∀ i j, HasDerivAt (fun z => A z i j) (D i j) 0) (s : Fin n → SpinIndex) :
    HasDerivAt (fun z => f (fun i => Matrix.toLin' (A z) (basisVector ℂ (s i))))
      (∑ i : Fin n, ∑ b : SpinIndex,
        D b (s i) * f (fun j => basisVector ℂ (Function.update s i b j))) 0 := by
  have h := form_curve_hasDerivAt n f
    (fun z i => Matrix.toLin' (A z) (basisVector ℂ (s i)))
    (fun i => Matrix.toLin' D (basisVector ℂ (s i)))
    (fun i => matrix_basis_hasDerivAt A D hA (s i))
  have hz : (fun i => Matrix.toLin' (A 0) (basisVector ℂ (s i))) =
      (fun i => basisVector ℂ (s i)) := by
    rw [hzero]
    simp
  rw [hz] at h
  apply h.congr_deriv
  apply Finset.sum_congr rfl
  intro i _
  rw [matrix_basis_expansion, f.map_update_sum]
  simp only [f.map_update_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  apply congrArg f
  funext j
  by_cases hj : j = i
  · subst j
    simp
  · simp [Function.update_of_ne hj]

theorem tensorArray_tmul (n m : ℕ) (ψ : symmetricForms ℂ n) (φ : symmetricForms ℂ m)
    (s : Fin n → SpinIndex) (t : Fin m → SpinIndex) :
    tensorArray n m (ψ ⊗ₜ[ℂ] φ) s t =
      ψ.val (fun i => basisVector ℂ (s i)) * φ.val (fun j => basisVector ℂ (t j)) := by
  change fullTensor n m (ψ ⊗ₜ[ℂ] φ) (s,t) = _
  rw [fullTensor_orderedEvaluation, orderedEvaluation_tmul]

theorem tensorArray_add (n m : ℕ) (U V : MixedInput ℂ n m) :
    tensorArray n m (U+V) = tensorArray n m U + tensorArray n m V := by
  funext s t
  exact (mixedComponent ℂ n m (onesCount s) (onesCount t)).map_add U V

/-- ALL original mixed inputs, not only decomposable tensors; ALL ordered
argument slots and both chiral factors are retained with positive insertion. -/
theorem matrixPullback_component_hasDerivAt (A B : ℂ → SpinMatrix) (D E : SpinMatrix)
    (hA0 : A 0 = 1) (hB0 : B 0 = 1)
    (hA : ∀ i j, HasDerivAt (fun z => A z i j) (D i j) 0)
    (hB : ∀ i j, HasDerivAt (fun z => B z i j) (E i j) 0)
    (n m : ℕ) (U : MixedInput ℂ n m)
    (s : Fin n → SpinIndex) (t : Fin m → SpinIndex) :
    HasDerivAt (fun z => fullTensor n m
      (mixedPullback (Matrix.toLin' (A z)) (Matrix.toLin' (B z)) n m U) (s,t))
      (action D E (tensorArray n m U) s t) 0 := by
  induction U using TensorProduct.inductionOn with
  | tmul ψ φ =>
    have hp := form_matrix_hasDerivAt n ψ.val A D hA0 hA s
    have hq := form_matrix_hasDerivAt m φ.val B E hB0 hB t
    have h := hp.fun_mul hq
    have hz (z : ℂ) : fullTensor n m
        (mixedPullback (Matrix.toLin' (A z)) (Matrix.toLin' (B z)) n m (ψ ⊗ₜ[ℂ] φ)) (s,t) =
        ψ.val (fun i => Matrix.toLin' (A z) (basisVector ℂ (s i))) *
          φ.val (fun j => Matrix.toLin' (B z) (basisVector ℂ (t j))) := by
      rw [fullTensor_mixedPullback, orderedEvaluation_tmul]
    simp only [hA0,hB0,Matrix.toLin'_one,LinearMap.id_apply] at h
    change HasDerivAt (fun z => fullTensor n m
      (mixedPullback (Matrix.toLin' (A z)) (Matrix.toLin' (B z)) n m (ψ ⊗ₜ[ℂ] φ)) (s,t))
      ((∑ i : Fin n, ∑ b : SpinIndex,
          D b (s i) * tensorArray n m (ψ ⊗ₜ[ℂ] φ) (Function.update s i b) t) +
        ∑ j : Fin m, ∑ b : SpinIndex,
          E b (t j) * tensorArray n m (ψ ⊗ₜ[ℂ] φ) s (Function.update t j b)) 0
    simpa only [hz,tensorArray_tmul,Finset.sum_mul,Finset.mul_sum,mul_assoc,mul_left_comm] using! h
  | add U V hU hV =>
    simpa only [map_add,PiLp.add_apply,tensorArray_add,Pi.add_apply] using! hU.fun_add hV

theorem matrixPullback_original_generator (A B : ℂ → SpinMatrix) (D E : SpinMatrix)
    (hA0 : A 0 = 1) (hB0 : B 0 = 1)
    (hA : ∀ i j, HasDerivAt (fun z => A z i j) (D i j) 0)
    (hB : ∀ i j, HasDerivAt (fun z => B z i j) (E i j) 0)
    (n m : ℕ) (U : MixedInput ℂ n m)
    (s : Fin n → SpinIndex) (t : Fin m → SpinIndex) :
    HasDerivAt (fun z => fullTensor n m
      (mixedPullback (Matrix.toLin' (A z)) (Matrix.toLin' (B z)) n m U) (s,t))
      (fullTensor n m (mixedAction D E n m U) (s,t)) 0 := by
  rw [fullTensor_mixedAction, FullTensorSlotHilbertBound.tensorAction_apply]
  exact matrixPullback_component_hasDerivAt A B D E hA0 hB0 hA hB n m U s t

/-- A genuine Spin curve with specified tangent has the original POSITIVE
changed-frame generator. This is not the inverse-label active convention. -/
theorem changedFrame_original_generator (g : ℂ → Spin) (D E : SpinMatrix) (hg0 : g 0 = 1)
    (hA : ∀ i j, HasDerivAt (fun z => (g z).1 i j) (D i j) 0)
    (hB : ∀ i j, HasDerivAt (fun z => (g z).2 i j) (E i j) 0)
    (n m : ℕ) (U : MixedInput ℂ n m)
    (s : Fin n → SpinIndex) (t : Fin m → SpinIndex) :
    HasDerivAt (fun z => fullTensor n m (changedFrame (g z) n m U) (s,t))
      (fullTensor n m (mixedAction D E n m U) (s,t)) 0 := by
  have ha0 : ((g 0).1 : SpinMatrix) = 1 := by rw [hg0]; rfl
  have hb0 : ((g 0).2 : SpinMatrix) = 1 := by rw [hg0]; rfl
  exact matrixPullback_original_generator
    (fun z => ((g z).1 : SpinMatrix)) (fun z => ((g z).2 : SpinMatrix))
    D E ha0 hb0 hA hB n m U s t

/-- No curve/derivative existence premise: both actual determinant-one curves
are constructed for every pair of tracefree original infinitesimal factors. -/
theorem specified_spinCurve_original_generator (D E : SpinMatrix)
    (hD : TraceFree D) (hE : TraceFree E) (n m : ℕ) (U : MixedInput ℂ n m)
    (s : Fin n → SpinIndex) (t : Fin m → SpinIndex) :
    HasDerivAt (fun z => fullTensor n m (changedFrame (spinCurve D E z) n m U) (s,t))
      (fullTensor n m (mixedAction D E n m U) (s,t)) 0 :=
  changedFrame_original_generator (spinCurve D E) D E (spinCurve_zero D E)
    (factorCurve_entry_hasDerivAt D hD) (factorCurve_entry_hasDerivAt E hE) n m U s t

end ProjectiveTwistorEinsteinGerms.OriginalSpinTensorDerivative
