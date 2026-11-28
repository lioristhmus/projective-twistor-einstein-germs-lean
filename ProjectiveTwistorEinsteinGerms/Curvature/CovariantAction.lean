module

public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteCompletion

/-!
# Actual curvature operators and the action on every covariant tensor slot

The operator raises the last output with the fixed inverse metric. Its
covariant action is a negative insertion in every derivative and curvature
argument, as in the source convention. All definitions act on full vectors.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.TensorCurvature

open FixedTangent OrderZeroCurvature OrderedCurvature
open scoped BigOperators

def familyTensor (F : RawFamily) (r : ℕ) : Form r :=
  tensor (fun v => F (List.ofFn v))

theorem components_familyTensor (F : RawFamily) (r : ℕ) :
    components (familyTensor F r) = (fun v => F (List.ofFn v)) :=
  components_tensor _

def curvatureOperator (F : RawFamily) (a b : Vector) : Vector →ₗ[ℂ] Vector :=
  LinearMap.pi (fun e => ∑ d, metricInverse e d •
    (familyTensor F 0).toLinearMap
      (Sum.elim Fin.elim0 ![a, b, 0, Pi.single d 1]) (Sum.inr 2))

theorem curvatureOperator_apply (F : RawFamily) (a b c : Vector) (e : Index) :
    curvatureOperator F a b c e = ∑ d, metricInverse e d *
      familyTensor F 0 (Sum.elim Fin.elim0 ![a, b, c, Pi.single d 1]) := by
  have he (d : Index) :
      Function.update (Sum.elim Fin.elim0 ![a, b, (0 : Vector), Pi.single d 1])
        (Sum.inr 2) c = Sum.elim Fin.elim0 ![a, b, c, Pi.single d 1] := by
    funext s
    rcases s with i | k
    · exact Fin.elim0 i
    · fin_cases k <;> simp [Function.update]
  simp only [curvatureOperator, LinearMap.pi_apply, LinearMap.coe_sum,
    Finset.sum_apply, LinearMap.smul_apply,
    MultilinearMap.toLinearMap_apply, smul_eq_mul, he]

theorem curvatureOperator_basis (F : RawFamily) (a b c e : Index) :
    curvatureOperator F (Pi.single a 1) (Pi.single b 1) (Pi.single c 1) e =
      ∑ d, metricInverse e d * F [] a b c d := by
  rw [curvatureOperator_apply]
  apply Finset.sum_congr rfl
  intro d _
  congr 1
  have he : Sum.elim (Fin.elim0 : Fin 0 → Vector)
      ![Pi.single a 1, Pi.single b 1, Pi.single c 1, Pi.single d 1] =
      (fun s => Pi.single (joint (Fin.elim0 : Fin 0 → Index) a b c d s) 1) := by
    funext s
    rcases s with i | k
    · exact Fin.elim0 i
    · fin_cases k <;> rfl
  rw [he]
  change tensor (fun v => F (List.ofFn v)) _ = _
  rw [tensor_basis]
  rfl

def covariantAction {r : ℕ} (B : Vector →ₗ[ℂ] Vector) (f : Form r) : Form r :=
  -∑ s : Slots r, f.compLinearMap (fun j => if j = s then B else LinearMap.id)

theorem covariantAction_apply {r : ℕ} (B : Vector →ₗ[ℂ] Vector)
    (f : Form r) (v : Slots r → Vector) :
    covariantAction B f v = -∑ s, f (Function.update v s (B (v s))) := by
  have he (s : Slots r) :
      (fun j => (if j = s then B else LinearMap.id) (v j)) =
      Function.update v s (B (v s)) := by
    funext j
    by_cases hj : j = s
    · subst j
      simp
    · simp [Function.update, hj]
  simp only [covariantAction, _root_.neg_apply, sum_apply,
    MultilinearMap.compLinearMap_apply, he]

theorem multilinear_update_expansion {r : ℕ} (f : Form r) (v : Slots r → Vector)
    (s : Slots r) (w : Vector) :
    f (Function.update v s w) = ∑ e, w e * f (Function.update v s (Pi.single e 1)) := by
  have hw : w = ∑ e, w e • (Pi.single e 1 : Vector) := by
    funext d
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = f (Function.update v s (∑ e, w e • (Pi.single e 1 : Vector))) := by rw [← hw]
    _ = ∑ e, f (Function.update v s (w e • (Pi.single e 1 : Vector))) := by
      simpa using f.map_update_sum Finset.univ s
        (fun e => w e • (Pi.single e 1 : Vector)) v
    _ = _ := by simp only [f.map_update_smul, smul_eq_mul]

theorem covariantAction_basis {r : ℕ} (B : Vector →ₗ[ℂ] Vector)
    (f : Form r) (q : Slots r → Index) :
    covariantAction B f (fun s => Pi.single (q s) 1) =
      -∑ s, ∑ e, B (Pi.single (q s) 1) e * components f
        (fun i => Function.update q s e (Sum.inl i))
        (Function.update q s e (Sum.inr 0)) (Function.update q s e (Sum.inr 1))
        (Function.update q s e (Sum.inr 2)) (Function.update q s e (Sum.inr 3)) := by
  rw [covariantAction_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro s _
  rw [multilinear_update_expansion]
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  have he : Function.update (fun j => (Pi.single (q j) 1 : Vector)) s (Pi.single e 1) =
      (fun j => Pi.single (Function.update q s e j) 1) := by
    funext j
    by_cases hj : j = s
    · subst j
      simp
    · simp [Function.update, hj]
  rw [he, basis_components]

end ProjectiveTwistorEinsteinGerms.TensorCurvature
