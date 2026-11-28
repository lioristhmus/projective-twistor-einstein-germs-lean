module

public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteSpinNativeTensorAction

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.SpinInverseMetricRicciNaturality

open FixedTangent TensorCurvature FullSpinGroup FiniteSpinNativeTensorAction
open scoped BigOperators

theorem vectorAction_basis_expansion (g : Spin) (a : Index) :
    vectorAction g (Pi.single a (1 : ℂ)) =
      ∑ i : Index, vectorMatrix g i a • (Pi.single i (1 : ℂ)) := by
  ext k
  simp [vectorAction_apply,vectorMatrix,Pi.single_apply]

theorem sum_pairs_exchange (F : Index → Index → Index → Index → ℂ) :
    (∑ a,∑ b,∑ i,∑ j,F a b i j) = ∑ i,∑ j,∑ a,∑ b,F a b i j := by
  calc
    _ = ∑ p : Index × Index,∑ q : Index × Index,F p.1 p.2 q.1 q.2 := by
      simp only [Fintype.sum_prod_type]
    _ = ∑ q : Index × Index,∑ p : Index × Index,F p.1 p.2 q.1 q.2 := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

theorem bilinear_matrix_expansion (g : Spin)
    (F : TensorCurvature.Vector →ₗ[ℂ] TensorCurvature.Vector →ₗ[ℂ] ℂ) (a b : Index) :
    F (vectorAction g (Pi.single a 1)) (vectorAction g (Pi.single b 1)) =
      ∑ i : Index,∑ j : Index,(vectorMatrix g i a * vectorMatrix g j b) *
        F (Pi.single i 1) (Pi.single j 1) := by
  classical
  simp only [vectorAction_basis_expansion,map_sum,map_smul,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _hi
  apply Finset.sum_congr rfl
  intro j _hj
  ring

/-- A genuine invariant inverse-metric contraction on EVERY complex bilinear form. -/
theorem inverseMetric_bilinear (g : Spin)
    (F : TensorCurvature.Vector →ₗ[ℂ] TensorCurvature.Vector →ₗ[ℂ] ℂ) :
    (∑ a : Index,∑ b : Index,metricInverse a b *
      F (vectorAction g (Pi.single a 1)) (vectorAction g (Pi.single b 1))) =
      ∑ i : Index,∑ j : Index,metricInverse i j * F (Pi.single i 1) (Pi.single j 1) := by
  classical
  simp_rw [bilinear_matrix_expansion,Finset.mul_sum]
  rw [sum_pairs_exchange]
  calc
    _ = ∑ i : Index,∑ j : Index,
        (∑ a : Index,∑ b : Index,vectorMatrix g i a * vectorMatrix g j b * metricInverse a b) *
          F (Pi.single i 1) (Pi.single j 1) := by
      apply Finset.sum_congr rfl
      intro i _hi
      apply Finset.sum_congr rfl
      intro j _hj
      simp only [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _ha
      apply Finset.sum_congr rfl
      intro b _hb
      ring
    _ = _ := by simp only [metricInverse_eq_metric,metric_tensor_preserved]

/-- Actual partial evaluation at curvature slots0 and3,with every other slot retained. -/
def twoSlotBilinear (r : ℕ) (f : Form r) (v : Slots r → TensorCurvature.Vector) :
    TensorCurvature.Vector →ₗ[ℂ] TensorCurvature.Vector →ₗ[ℂ] ℂ where
  toFun x := f.toLinearMap (Function.update v (.inr 0) x) (.inr 3)
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change f (Function.update (Function.update v (.inr 0) (x+y)) (.inr 3) z) =
      f (Function.update (Function.update v (.inr 0) x) (.inr 3) z) +
        f (Function.update (Function.update v (.inr 0) y) (.inr 3) z)
    simp only [Function.update_comm
      (show (Sum.inr (0 : Fin 4) : Slots r) ≠ .inr 3 from
        fun h => (by decide : (0 : Fin 4) ≠ 3) (Sum.inr.inj h)),
      f.map_update_add]
  map_smul' c x := by
    apply LinearMap.ext
    intro z
    change f (Function.update (Function.update v (.inr 0) (c • x)) (.inr 3) z) =
      c * f (Function.update (Function.update v (.inr 0) x) (.inr 3) z)
    simp only [Function.update_comm
      (show (Sum.inr (0 : Fin 4) : Slots r) ≠ .inr 3 from
        fun h => (by decide : (0 : Fin 4) ≠ 3) (Sum.inr.inj h)),
      f.map_update_smul,smul_eq_mul]

theorem twoSlotBilinear_apply (r : ℕ) (f : Form r) (v : Slots r → TensorCurvature.Vector)
    (x y : TensorCurvature.Vector) :
    twoSlotBilinear r f v x y =
      f (Function.update (Function.update v (.inr 0) x) (.inr 3) y) := rfl

theorem ricciContraction_changedFrame_apply (g : Spin) (r : ℕ) (f : Form r)
    (v : Slots r → TensorCurvature.Vector) :
    ricciContraction (changedFrame g r f) (fun s => v s.val) =
      ricciContraction f (fun s => vectorAction g (v s.val)) := by
  rw [ricciContraction_apply (changedFrame g r f) v,
    ricciContraction_apply f (fun s => vectorAction g (v s))]
  change (∑ a : Index,∑ d : Index,metricInverse a d *
    f ((vectorAction g) ∘ Function.update
      (Function.update v (.inr 0) (Pi.single a 1)) (.inr 3) (Pi.single d 1))) = _
  simp_rw [Function.comp_update]
  exact inverseMetric_bilinear g (twoSlotBilinear r f (fun s => vectorAction g (v s)))

/-- Actual multilinear Ricci contraction naturality on ALL remaining vector slots. -/
theorem ricciContraction_changedFrame (g : Spin) (r : ℕ) (f : Form r) :
    ricciContraction (changedFrame g r f) =
      (ricciContraction f).compLinearMap (fun _ => (vectorAction g).toLinearMap) := by
  ext v
  let w : Slots r → TensorCurvature.Vector :=
    fun s => if h : RicciRemaining r s then v ⟨s,h⟩ else 0
  have he := ricciContraction_changedFrame_apply g r f w
  have hw : (fun s : {s : Slots r // RicciRemaining r s} => w s.val) = v := by
    funext s
    dsimp only [w]
    exact dite_eq_left s.property
  have hL : (fun s : {s : Slots r // RicciRemaining r s} => vectorAction g (w s.val)) =
      (fun s => vectorAction g (v s)) := by
    funext s
    rw [congrFun hw s]
  rw [hw,hL] at he
  exact he

theorem ricciContraction_active (g : Spin) (r : ℕ) (f : Form r) :
    ricciContraction (active g r f) =
      (ricciContraction f).compLinearMap (fun _ => (vectorAction g⁻¹).toLinearMap) :=
  ricciContraction_changedFrame g⁻¹ r f

theorem ricciContraction_active_zero (g : Spin) (r : ℕ) (f : Form r)
    (h : ricciContraction f = 0) : ricciContraction (active g r f) = 0 := by
  rw [ricciContraction_active,h,MultilinearMap.zero_compLinearMap]

/-- Original positive-order Ricci target is zero,with the SAME arbitrary Lambda. -/
theorem positive_nativeRicci_active (g : Spin) (r : ℕ) (f : Form (r+1)) (Λ : ℂ)
    (h : ricciContraction f = ricciTarget (r+1) Λ) :
    ricciContraction (active g (r+1) f) = ricciTarget (r+1) Λ := by
  rw [ricciTarget_succ] at h ⊢
  exact ricciContraction_active_zero g (r+1) f h

end ProjectiveTwistorEinsteinGerms.SpinInverseMetricRicciNaturality
