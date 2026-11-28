module

public import ProjectiveTwistorEinsteinGerms.Curvature.NativeBianchi
public import ProjectiveTwistorEinsteinGerms.Spinor.FullSpinGroup

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FiniteSpinNativeTensorAction

open FixedTangent TensorCurvature FullSpinGroup

/-- The SAME linear map enters EVERY ordered derivative and curvature slot. -/
def pullback (L : TensorCurvature.Vector →ₗ[ℂ] TensorCurvature.Vector) (r : ℕ) :
    Form r →ₗ[ℂ] Form r where
  toFun f := f.compLinearMap (fun _ => L)
  map_add' f h := by ext v; rfl
  map_smul' c f := by ext v; rfl

theorem pullback_apply (L : TensorCurvature.Vector →ₗ[ℂ] TensorCurvature.Vector)
    (r : ℕ) (f : Form r) (v : Slots r → TensorCurvature.Vector) :
    pullback L r f v = f (fun s => L (v s)) := rfl

theorem pullback_id (r : ℕ) : pullback LinearMap.id r = LinearMap.id := by
  ext f v
  rfl

theorem pullback_comp (L M : TensorCurvature.Vector →ₗ[ℂ] TensorCurvature.Vector) (r : ℕ) :
    pullback (L.comp M) r = (pullback M r).comp (pullback L r) := by
  ext f v
  rfl

theorem pullback_domDomCongr (L : TensorCurvature.Vector →ₗ[ℂ] TensorCurvature.Vector)
    (r : ℕ) (f : Form r) (e : Equiv.Perm (Slots r)) :
    pullback L r (f.domDomCongr e) = (pullback L r f).domDomCongr e := by
  ext v
  rfl

/-- The actual four curvature symmetries,without derivative symmetrization. -/
theorem nativeAlgebraic_pullback (L : TensorCurvature.Vector →ₗ[ℂ] TensorCurvature.Vector)
    (r : ℕ) (f : Form r) (h : NativeAlgebraic f) :
    NativeAlgebraic (pullback L r f) := by
  constructor
  · rw [← pullback_domDomCongr,h.first_swap,map_neg]
  · rw [← pullback_domDomCongr,h.last_swap,map_neg]
  · rw [← pullback_domDomCongr,h.pair_swap]
  · have he := congrArg (pullback L r) h.bianchi
    simpa only [map_add,pullback_domDomCongr,map_zero] using he

theorem differentialCycle_pullback (L : TensorCurvature.Vector →ₗ[ℂ] TensorCurvature.Vector)
    (r : ℕ) (f : Form r) (i : Fin r) :
    differentialCycle (pullback L r f) i = pullback L r (differentialCycle f i) := by
  simp only [differentialCycle,map_add,pullback_domDomCongr]

/-- Exactly the last-derivative Bianchi condition on a nonlinear ordered jet. -/
theorem nativeInnermost_pullback (L : TensorCurvature.Vector →ₗ[ℂ] TensorCurvature.Vector)
    (r : ℕ) (f : Form r) (h : nativeInnermost r f) :
    nativeInnermost r (pullback L r f) := by
  cases r with
  | zero => trivial
  | succ n =>
    change differentialCycle f (Fin.last n) = 0 at h
    change differentialCycle (pullback L (n+1) f) (Fin.last n) = 0
    rw [differentialCycle_pullback,h,map_zero]

theorem vectorLinear_one : (vectorAction (1 : Spin)).toLinearMap = LinearMap.id :=
  congrArg LinearEquiv.toLinearMap (map_one vectorAction)

theorem vectorLinear_mul (g h : Spin) :
    (vectorAction (g*h)).toLinearMap =
      (vectorAction g).toLinearMap.comp (vectorAction h).toLinearMap :=
  congrArg LinearEquiv.toLinearMap (map_mul vectorAction g h)

/-- Original changed-frame pullback on the FULL ordered curvature tensor. -/
def changedFrame (g : Spin) (r : ℕ) : Form r →ₗ[ℂ] Form r :=
  pullback (vectorAction g).toLinearMap r

theorem changedFrame_apply (g : Spin) (r : ℕ) (f : Form r)
    (v : Slots r → TensorCurvature.Vector) :
    changedFrame g r f v = f (fun s => vectorAction g (v s)) := rfl

theorem changedFrame_one (r : ℕ) : changedFrame (1 : Spin) r = LinearMap.id := by
  rw [changedFrame,vectorLinear_one,pullback_id]

theorem changedFrame_mul (g h : Spin) (r : ℕ) :
    changedFrame (g*h) r = (changedFrame h r).comp (changedFrame g r) := by
  rw [changedFrame,vectorLinear_mul,pullback_comp]
  rfl

/-- Genuine FULL Spin active action uses g inverse in ALL slots. -/
def active (g : Spin) (r : ℕ) : Form r →ₗ[ℂ] Form r := changedFrame g⁻¹ r

theorem active_apply (g : Spin) (r : ℕ) (f : Form r)
    (v : Slots r → TensorCurvature.Vector) :
    active g r f v = f (fun s => vectorAction g⁻¹ (v s)) := rfl

theorem active_one (r : ℕ) : active (1 : Spin) r = LinearMap.id := by
  simp only [active,inv_one,changedFrame_one]

theorem active_mul (g h : Spin) (r : ℕ) :
    active (g*h) r = (active g r).comp (active h r) := by
  simp only [active,mul_inv_rev,changedFrame_mul]

theorem active_inverse_left (g : Spin) (r : ℕ) (f : Form r) :
    active g⁻¹ r (active g r f) = f := by
  change ((active g⁻¹ r).comp (active g r)) f = f
  rw [← active_mul,inv_mul_cancel,active_one,LinearMap.id_apply]

theorem active_inverse_right (g : Spin) (r : ℕ) (f : Form r) :
    active g r (active g⁻¹ r f) = f := by
  change ((active g r).comp (active g⁻¹ r)) f = f
  rw [← active_mul,mul_inv_cancel,active_one,LinearMap.id_apply]

theorem active_nativeAlgebraic (g : Spin) (r : ℕ) (f : Form r) (h : NativeAlgebraic f) :
    NativeAlgebraic (active g r f) := nativeAlgebraic_pullback _ r f h

theorem active_nativeInnermost (g : Spin) (r : ℕ) (f : Form r) (h : nativeInnermost r f) :
    nativeInnermost r (active g r f) := nativeInnermost_pullback _ r f h

/-- This is the actual curvature tensor Family,distinct from GroupedInput families. -/
def familyAction (g : Spin) : TensorCurvature.Family →ₗ[ℂ] TensorCurvature.Family :=
  LinearMap.pi (fun r => (active g r).comp (LinearMap.proj r))

theorem familyAction_apply (g : Spin) (Φ : TensorCurvature.Family) (r : ℕ) :
    familyAction g Φ r = active g r (Φ r) := rfl

theorem familyAction_one (Φ : TensorCurvature.Family) : familyAction 1 Φ = Φ := by
  funext r
  change active 1 r (Φ r) = Φ r
  rw [active_one,LinearMap.id_apply]

theorem familyAction_mul (g h : Spin) (Φ : TensorCurvature.Family) :
    familyAction (g*h) Φ = familyAction g (familyAction h Φ) := by
  funext r
  change active (g*h) r (Φ r) = active g r (active h r (Φ r))
  rw [active_mul,LinearMap.comp_apply]

theorem familyAction_inverse_left (g : Spin) (Φ : TensorCurvature.Family) :
    familyAction g⁻¹ (familyAction g Φ) = Φ := by
  rw [← familyAction_mul,inv_mul_cancel,familyAction_one]

theorem familyAction_inverse_right (g : Spin) (Φ : TensorCurvature.Family) :
    familyAction g (familyAction g⁻¹ Φ) = Φ := by
  rw [← familyAction_mul,mul_inv_cancel,familyAction_one]

end ProjectiveTwistorEinsteinGerms.FiniteSpinNativeTensorAction
