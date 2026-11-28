module

public import ProjectiveTwistorEinsteinGerms.Spinor.FullSpinGroup
public import ProjectiveTwistorEinsteinGerms.Spinor.FullTensorHermitianNorm

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FiniteSpinCovariantAction

open FixedTangent Spinor FullSpinGroup FullTensorHermitianNorm
open scoped BigOperators

/-- Literal argument precomposition on the ORIGINAL symmetric covariant forms. -/
def symmetricPullback (f : Space ℂ →ₗ[ℂ] Space ℂ) (n : ℕ) :
    symmetricForms ℂ n →ₗ[ℂ] symmetricForms ℂ n where
  toFun ψ := ⟨ψ.val.compLinearMap (fun _ => f), by
    intro σ v
    exact ψ.property σ (fun i => f (v i))⟩
  map_add' ψ φ := by
    apply Subtype.ext
    apply MultilinearMap.ext
    intro v
    rfl
  map_smul' c ψ := by
    apply Subtype.ext
    apply MultilinearMap.ext
    intro v
    rfl

theorem symmetricPullback_apply (f : Space ℂ →ₗ[ℂ] Space ℂ) (n : ℕ)
    (ψ : symmetricForms ℂ n) (v : Fin n → Space ℂ) :
    (symmetricPullback f n ψ).val v = ψ.val (fun i => f (v i)) := rfl

theorem symmetricPullback_id (n : ℕ) :
    symmetricPullback (LinearMap.id : Space ℂ →ₗ[ℂ] Space ℂ) n = LinearMap.id := by
  apply LinearMap.ext
  intro ψ
  apply Subtype.ext
  apply MultilinearMap.ext
  intro v
  rfl

/-- Pullback reverses composition, with no change of tensor convention. -/
theorem symmetricPullback_comp (f h : Space ℂ →ₗ[ℂ] Space ℂ) (n : ℕ) :
    symmetricPullback (f.comp h) n = (symmetricPullback h n).comp (symmetricPullback f n) := by
  apply LinearMap.ext
  intro ψ
  apply Subtype.ext
  apply MultilinearMap.ext
  intro v
  rfl

/-- TensorProduct.map acts on EVERY original mixed tensor, not just decomposable tensors. -/
def mixedPullback (f h : Space ℂ →ₗ[ℂ] Space ℂ) (n m : ℕ) :
    MixedInput ℂ n m →ₗ[ℂ] MixedInput ℂ n m :=
  TensorProduct.map (symmetricPullback f n) (symmetricPullback h m)

theorem mixedPullback_tmul (f h : Space ℂ →ₗ[ℂ] Space ℂ) (n m : ℕ)
    (ψ : symmetricForms ℂ n) (φ : symmetricForms ℂ m) :
    mixedPullback f h n m (ψ ⊗ₜ[ℂ] φ) =
      symmetricPullback f n ψ ⊗ₜ[ℂ] symmetricPullback h m φ := TensorProduct.map_tmul _ _ _ _

theorem mixedPullback_id (n m : ℕ) :
    mixedPullback LinearMap.id LinearMap.id n m = LinearMap.id := by
  simp only [mixedPullback, symmetricPullback_id, TensorProduct.map_id]

theorem mixedPullback_comp (f h f' h' : Space ℂ →ₗ[ℂ] Space ℂ) (n m : ℕ) :
    mixedPullback (f.comp f') (h.comp h') n m =
      (mixedPullback f' h' n m).comp (mixedPullback f h n m) := by
  simp only [mixedPullback, symmetricPullback_comp, TensorProduct.map_comp]

theorem spinorLinear_one : (spinorAction (1 : Factor)).toLinearMap = LinearMap.id :=
  congrArg LinearEquiv.toLinearMap Matrix.SpecialLinearGroup.toLin'.map_one

theorem spinorLinear_mul (g h : Factor) :
    (spinorAction (g*h)).toLinearMap =
      (spinorAction g).toLinearMap.comp (spinorAction h).toLinearMap :=
  congrArg LinearEquiv.toLinearMap (Matrix.SpecialLinearGroup.toLin'.map_mul g h)

/-- The manuscript's changed-frame pullback; its infinitesimal convention is POSITIVE. -/
def changedFrame (g : Spin) (n m : ℕ) : MixedInput ℂ n m →ₗ[ℂ] MixedInput ℂ n m :=
  mixedPullback (spinorAction g.1).toLinearMap (spinorAction g.2).toLinearMap n m

theorem changedFrame_one (n m : ℕ) : changedFrame (1 : Spin) n m = LinearMap.id := by
  simp only [changedFrame, Prod.fst_one, Prod.snd_one, spinorLinear_one, mixedPullback_id]

theorem changedFrame_mul (g h : Spin) (n m : ℕ) :
    changedFrame (g*h) n m = (changedFrame h n m).comp (changedFrame g n m) := by
  simp only [changedFrame, Prod.fst_mul, Prod.snd_mul, spinorLinear_mul, mixedPullback_comp]

/-- Genuine active LEFT action, with inverse arguments. Its generator is negative transpose.
The domain remains FULL Spin; its central labels have not been quotiented. -/
def active (g : Spin) (n m : ℕ) : MixedInput ℂ n m →ₗ[ℂ] MixedInput ℂ n m :=
  changedFrame g⁻¹ n m

theorem active_one (n m : ℕ) : active (1 : Spin) n m = LinearMap.id := by
  simp only [active, inv_one, changedFrame_one]

theorem active_mul (g h : Spin) (n m : ℕ) :
    active (g*h) n m = (active g n m).comp (active h n m) := by
  simp only [active, mul_inv_rev, changedFrame_mul]

def activeEquiv (g : Spin) (n m : ℕ) : MixedInput ℂ n m ≃ₗ[ℂ] MixedInput ℂ n m :=
  LinearEquiv.ofLinearMap (active g n m) (active g⁻¹ n m)
    (by rw [← active_mul, mul_inv_cancel, active_one])
    (by rw [← active_mul, inv_mul_cancel, active_one])

theorem active_inverse_left (g : Spin) (n m : ℕ) (U : MixedInput ℂ n m) :
    active g⁻¹ n m (active g n m U) = U :=
  (activeEquiv g n m).symm_apply_apply U

theorem active_inverse_right (g : Spin) (n m : ℕ) (U : MixedInput ℂ n m) :
    active g n m (active g⁻¹ n m U) = U :=
  (activeEquiv g n m).apply_symm_apply U

/-- Evaluate all independent original covariant arguments, before diagonal specialization. -/
def symmetricEvaluation (n : ℕ) (v : Fin n → Space ℂ) : symmetricForms ℂ n →ₗ[ℂ] ℂ where
  toFun ψ := ψ.val v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def orderedEvaluation (n m : ℕ) (v : Fin n → Space ℂ) (w : Fin m → Space ℂ) :
    MixedInput ℂ n m →ₗ[ℂ] ℂ :=
  TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂
    (symmetricEvaluation n v) (symmetricEvaluation m w))

theorem orderedEvaluation_tmul (n m : ℕ) (v : Fin n → Space ℂ) (w : Fin m → Space ℂ)
    (ψ : symmetricForms ℂ n) (φ : symmetricForms ℂ m) :
    orderedEvaluation n m v w (ψ ⊗ₜ[ℂ] φ) = ψ.val v * φ.val w := rfl

theorem orderedEvaluation_pullback (f h : Space ℂ →ₗ[ℂ] Space ℂ) (n m : ℕ)
    (v : Fin n → Space ℂ) (w : Fin m → Space ℂ) :
    (orderedEvaluation n m v w).comp (mixedPullback f h n m) =
      orderedEvaluation n m (fun i => f (v i)) (fun j => h (w j)) := by
  apply TensorProduct.ext'
  intro ψ φ
  rfl

/-- Actual fullTensor readout on ALL mixed inputs and ALL ordered component assignments. -/
theorem fullTensor_orderedEvaluation (n m : ℕ) (U : MixedInput ℂ n m)
    (s : Fin n → SpinIndex) (t : Fin m → SpinIndex) :
    fullTensor n m U (s,t) =
      orderedEvaluation n m (fun i => basisVector ℂ (s i)) (fun j => basisVector ℂ (t j)) U := by
  have he : mixedComponent ℂ n m (onesCount s) (onesCount t) =
      orderedEvaluation n m (fun i => basisVector ℂ (s i)) (fun j => basisVector ℂ (t j)) := by
    apply TensorProduct.ext'
    intro ψ φ
    rw [mixedComponent_tmul, orderedEvaluation_tmul,
      ← component_eq_generalRecord ℂ ψ s, ← component_eq_generalRecord ℂ φ t]
  exact congrArg (fun L => L U) he

theorem fullTensor_mixedPullback (f h : Space ℂ →ₗ[ℂ] Space ℂ) (n m : ℕ)
    (U : MixedInput ℂ n m) (s : Fin n → SpinIndex) (t : Fin m → SpinIndex) :
    fullTensor n m (mixedPullback f h n m U) (s,t) =
      orderedEvaluation n m (fun i => f (basisVector ℂ (s i)))
        (fun j => h (basisVector ℂ (t j))) U := by
  rw [fullTensor_orderedEvaluation]
  exact congrArg (fun L : MixedInput ℂ n m →ₗ[ℂ] ℂ => L U)
    (orderedEvaluation_pullback f h n m _ _)

/-- Literal original covariant inverse-argument readout, not a replacement tensor action. -/
theorem fullTensor_active (g : Spin) (n m : ℕ) (U : MixedInput ℂ n m)
    (s : Fin n → SpinIndex) (t : Fin m → SpinIndex) :
    fullTensor n m (active g n m U) (s,t) =
      orderedEvaluation n m (fun i => spinorAction g.1⁻¹ (basisVector ℂ (s i)))
        (fun j => spinorAction g.2⁻¹ (basisVector ℂ (t j))) U :=
  fullTensor_mixedPullback _ _ n m U s t

end ProjectiveTwistorEinsteinGerms.FiniteSpinCovariantAction
