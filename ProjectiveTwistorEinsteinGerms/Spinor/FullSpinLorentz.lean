module

public import ProjectiveTwistorEinsteinGerms.Spinor.FullSpinSolder
public import ProjectiveTwistorEinsteinGerms.Curvature.PhysicalFrame

/-!
# The original Lorentz real structure of the two-spinor action

The second matrix is the complex conjugate of the first. Vector conjugation
is the source's conjugate factor exchange, on its actual Hermitian subspace.
The full spin matrix remains retained, including its central sign.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FullSpinLorentz

open FixedTangent PlaneWaves FullSpinGroup LorentzWavePair ComplexConjugate
open scoped BigOperators TensorProduct

def conjugateMatrix (A : Factor) : Matrix SpinIndex SpinIndex ℂ :=
  (starRingEnd ℂ).mapMatrix A.val

theorem conjugateMatrix_det (A : Factor) : (conjugateMatrix A).det = 1 := by
  calc
    (conjugateMatrix A).det = conj A.val.det := ((starRingEnd ℂ).map_det A.val).symm
    _ = 1 := by rw [A.property, map_one]

def conjugateFactor (A : Factor) : Factor := ⟨conjugateMatrix A, conjugateMatrix_det A⟩

theorem conjugateFactor_apply (A : Factor) (a b : SpinIndex) :
    conjugateFactor A a b = conj (A a b) := rfl

theorem conjugateFactor_conjugateFactor (A : Factor) : conjugateFactor (conjugateFactor A) = A := by
  apply Matrix.SpecialLinearGroup.ext
  intro a b
  simp [conjugateFactor_apply]

theorem conjugateFactor_one : conjugateFactor 1 = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro a b
  fin_cases a <;> fin_cases b <;> norm_num [conjugateFactor, conjugateMatrix]

theorem conjugateFactor_mul (A B : Factor) :
    conjugateFactor (A * B) = conjugateFactor A * conjugateFactor B := by
  apply Matrix.SpecialLinearGroup.ext
  intro a b
  change conj (((A : Matrix SpinIndex SpinIndex ℂ) * B) a b) =
    ((conjugateFactor A : Matrix SpinIndex SpinIndex ℂ) * conjugateFactor B) a b
  simp only [Matrix.mul_apply, map_sum, map_mul, conjugateFactor_apply]

def lorentz : Factor →* Spin where
  toFun A := (A, conjugateFactor A)
  map_one' := by simp only [conjugateFactor_one]; rfl
  map_mul' A B := by simp only [conjugateFactor_mul]; rfl

theorem lorentz_injective : Function.Injective lorentz := fun _ _ h => congrArg Prod.fst h

theorem sigma_vectorAction (g : Spin) (v : Point) :
    sigma (vectorAction g v) =
      vectorAction (conjugateFactor g.2, conjugateFactor g.1) (sigma v) := by
  funext a
  simp only [sigma, vectorAction_apply, conjugateFactor_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two, Prod.swap, map_add, map_mul]
  ring

theorem lorentz_sigma (A : Factor) (v : Point) :
    sigma (vectorAction (lorentz A) v) = vectorAction (lorentz A) (sigma v) := by
  rw [sigma_vectorAction]
  change vectorAction (conjugateFactor (conjugateFactor A), conjugateFactor A) (sigma v) = _
  rw [conjugateFactor_conjugateFactor]
  rfl

theorem lorentz_preserves_hermitian (A : Factor) (v : Point) (hv : v ∈ hermitianSubspace) :
    vectorAction (lorentz A) v ∈ hermitianSubspace := by
  rw [mem_hermitianSubspace] at hv ⊢
  rw [lorentz_sigma, hv]

def realVectorAction (A : Factor) : ↥hermitianSubspace ≃ₗ[ℝ] ↥hermitianSubspace where
  toFun v := ⟨vectorAction (lorentz A) v, lorentz_preserves_hermitian A v v.property⟩
  invFun v := ⟨vectorAction (lorentz A⁻¹) v, lorentz_preserves_hermitian A⁻¹ v v.property⟩
  left_inv v := by
    apply Subtype.ext
    change vectorAction (lorentz A⁻¹) (vectorAction (lorentz A) v.val) = v.val
    rw [map_inv, map_inv]
    exact (vectorAction (lorentz A)).symm_apply_apply v.val
  right_inv v := by
    apply Subtype.ext
    change vectorAction (lorentz A) (vectorAction (lorentz A⁻¹) v.val) = v.val
    rw [map_inv, map_inv]
    exact (vectorAction (lorentz A)).apply_symm_apply v.val
  map_add' u v := by apply Subtype.ext; exact map_add (vectorAction (lorentz A)) u.val v.val
  map_smul' c v := by
    apply Subtype.ext
    exact ((vectorAction (lorentz A)).restrictScalars ℝ).map_smul c v.val

theorem realVectorAction_apply (A : Factor) (v : ↥hermitianSubspace) :
    (realVectorAction A v).val = vectorAction (lorentz A) v.val := rfl

theorem conjugateFactor_minusIdentity : conjugateFactor minusIdentity = minusIdentity := by
  apply Matrix.SpecialLinearGroup.ext
  intro a b
  fin_cases a <;> fin_cases b <;> norm_num [conjugateFactor, conjugateMatrix, minusIdentity]

theorem lorentz_minusIdentity : lorentz minusIdentity = central := by
  change (minusIdentity, conjugateFactor minusIdentity) = (minusIdentity, minusIdentity)
  rw [conjugateFactor_minusIdentity]

theorem lorentz_vector_kernel (A : Factor) : vectorAction (lorentz A) = 1 ↔ A = 1 ∨ A = minusIdentity := by
  rw [vectorAction_kernel]
  constructor
  · rintro (h | h)
    · exact Or.inl (congrArg Prod.fst h)
    · exact Or.inr (congrArg Prod.fst h)
  · rintro (rfl | rfl)
    · exact Or.inl lorentz.map_one
    · exact Or.inr lorentz_minusIdentity

theorem realVectorAction_kernel (A : Factor) :
    realVectorAction A = 1 ↔ A = 1 ∨ A = minusIdentity := by
  constructor
  · intro h
    apply (lorentz_vector_kernel A).mp
    apply LinearEquiv.toLinearMap_injective
    apply PhysicalFrame.complexFrameBasis.ext
    intro j
    let v : ↥hermitianSubspace :=
      ⟨PhysicalFrame.frame j, (mem_hermitianSubspace _).mpr (PhysicalFrame.frame_sigma j)⟩
    have he := congrArg (fun L : ↥hermitianSubspace ≃ₗ[ℝ] ↥hermitianSubspace => (L v).val) h
    change vectorAction (lorentz A) (PhysicalFrame.frame j) = PhysicalFrame.frame j at he
    simpa only [PhysicalFrame.complexFrameBasis_apply] using! he
  · intro h
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    change vectorAction (lorentz A) v.val = v.val
    rcases h with rfl | rfl
    · simp
    · rw [lorentz_minusIdentity, vectorAction_central]
      rfl

def realAction : Factor →* (↥hermitianSubspace ≃ₗ[ℝ] ↥hermitianSubspace) where
  toFun := realVectorAction
  map_one' := (realVectorAction_kernel 1).mpr (Or.inl rfl)
  map_mul' A B := by
    apply LinearEquiv.ext
    intro v
    apply Subtype.ext
    change vectorAction (lorentz (A * B)) v.val =
      vectorAction (lorentz A) (vectorAction (lorentz B) v.val)
    rw [map_mul, map_mul]
    rfl

def pointConjugation : Point ≃ₗ[ℝ] Point :=
  { sigmaCLM.toLinearMap with
    invFun := sigma
    left_inv := sigma_sigma
    right_inv := sigma_sigma }

def tensorConjugation : FullSpinSolder.TensorSpace ≃ₗ[ℝ] FullSpinSolder.TensorSpace :=
  (FullSpinSolder.tensorEquiv.restrictScalars ℝ).trans
    (pointConjugation.trans (FullSpinSolder.tensorEquiv.symm.restrictScalars ℝ))

theorem tensorEquiv_conjugation (t : FullSpinSolder.TensorSpace) :
    FullSpinSolder.tensorEquiv (tensorConjugation t) = sigma (FullSpinSolder.tensorEquiv t) := by
  change FullSpinSolder.tensorEquiv
    (FullSpinSolder.tensorEquiv.symm (sigma (FullSpinSolder.tensorEquiv t))) = _
  exact FullSpinSolder.tensorEquiv.apply_symm_apply _

theorem tensorConjugation_tmul (u v : FullSpinGroup.Spinor) :
    tensorConjugation (u ⊗ₜ[ℂ] v) =
      (fun a => conj (v a)) ⊗ₜ[ℂ] (fun a => conj (u a)) := by
  apply FullSpinSolder.tensorEquiv.injective
  rw [tensorEquiv_conjugation, FullSpinSolder.tensorEquiv_tmul,
    FullSpinSolder.tensorEquiv_tmul, sigma_spinCovector]

theorem tensorConjugation_involutive (t : FullSpinSolder.TensorSpace) :
    tensorConjugation (tensorConjugation t) = t := by
  apply FullSpinSolder.tensorEquiv.injective
  rw [tensorEquiv_conjugation, tensorEquiv_conjugation, sigma_sigma]

theorem frameEquiv_lorentz_sigma (M : Matrix Index Index ℂ)
    (hD : IndefiniteMetricFrame.Admissible M) (hM : ∀ a b, M a b = M b a)
    (hr : sigmaMatrix M = M) (A : Factor) (t : FullSpinSolder.TensorSpace) :
    FullSpinSolder.frameEquiv M hD hM (lorentz A) (tensorConjugation t) =
      sigma (FullSpinSolder.frameEquiv M hD hM (lorentz A) t) := by
  change MetricFrameBasis.frameEquiv M hD hM
    (vectorAction (lorentz A) (FullSpinSolder.tensorEquiv (tensorConjugation t))) = _
  rw [tensorEquiv_conjugation, ← lorentz_sigma, RealMetricFrame.frameEquiv_sigma M hD hM hr]
  rfl

theorem selectedFrameEquiv_lorentz_sigma (N : ℕ) (c : SelectedLorentzPrefix.Parameters N)
    (x : Point) (hx : sigma x = x) (hw : (c, x) ∈ SelectedWaveFamily.domain N)
    (A : Factor) (t : FullSpinSolder.TensorSpace) :
    FullSpinSolder.selectedFrameEquiv N (c, x) hw (lorentz A) (tensorConjugation t) =
      sigma (FullSpinSolder.selectedFrameEquiv N (c, x) hw (lorentz A) t) :=
  frameEquiv_lorentz_sigma _ _ _ (SelectedWaveFamily.metric_reality N c x hx) A t

end ProjectiveTwistorEinsteinGerms.FullSpinLorentz
