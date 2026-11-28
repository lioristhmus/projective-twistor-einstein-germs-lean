module

public import ProjectiveTwistorEinsteinGerms.Curvature.OrderedPerturbation

/-!
# Ordered curvature jets as actual covariant multilinear forms

The derivative slots and all four lowered curvature slots remain separate.
Both inverses are proved on every vector, including on an arbitrary tangent
space equipped with the source's fixed marking. No tensor identity or
geometric realization is assumed by the coordinate equivalence.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.TensorCurvature

open FixedTangent Spinor HighestCurvature

abbrev Slots (r : ℕ) := Fin r ⊕ Fin 4
abbrev Vector := Index → ℂ
abbrev Form (r : ℕ) := MultilinearMap ℂ (fun _ : Slots r => Vector) ℂ

def joint {r : ℕ} (v : Fin r → Index) (a b c d : Index) : Slots r → Index :=
  Sum.elim v ![a, b, c, d]

def components {r : ℕ} (f : Form r) : Jet r := fun v a b c d =>
  f (fun s => Pi.single (joint v a b c d s) 1)

def tensor {r : ℕ} (J : Jet r) : Form r :=
  coordinateForm ℂ (fun q => J (fun i => q (Sum.inl i))
    (q (Sum.inr 0)) (q (Sum.inr 1)) (q (Sum.inr 2)) (q (Sum.inr 3)))

theorem tensor_basis {r : ℕ} (J : Jet r) (q : Slots r → Index) :
    tensor J (fun s => Pi.single (q s) 1) =
      J (fun i => q (Sum.inl i))
        (q (Sum.inr 0)) (q (Sum.inr 1)) (q (Sum.inr 2)) (q (Sum.inr 3)) :=
  coordinateForm_basis ℂ _ q

theorem components_tensor {r : ℕ} (J : Jet r) : components (tensor J) = J := by
  funext v a b c d
  exact tensor_basis J (joint v a b c d)

private theorem joint_restrictions {r : ℕ} (q : Slots r → Index) :
    joint (fun i => q (Sum.inl i))
      (q (Sum.inr 0)) (q (Sum.inr 1)) (q (Sum.inr 2)) (q (Sum.inr 3)) = q := by
  funext s
  rcases s with i | k
  · rfl
  · fin_cases k <;> rfl

theorem tensor_components {r : ℕ} (f : Form r) : tensor (components f) = f := by
  unfold tensor
  have h : (fun q : Slots r → Index => components f (fun i => q (Sum.inl i))
      (q (Sum.inr 0)) (q (Sum.inr 1)) (q (Sum.inr 2)) (q (Sum.inr 3))) =
      (fun q => f (fun s => Pi.single (q s) 1)) := by
    funext q
    simp only [components, joint_restrictions]
  rw [h, coordinateForm_components]

theorem components_injective (r : ℕ) : Function.Injective (components (r := r)) := by
  intro f g h
  rw [← tensor_components f, ← tensor_components g, h]

theorem components_add {r : ℕ} (f g : Form r) :
    components (f + g) = components f + components g := rfl

theorem components_smul {r : ℕ} (c : ℂ) (f : Form r) :
    components (c • f) = c • components f := rfl

def coordinateLinearEquiv (r : ℕ) : Form r ≃ₗ[ℂ] Jet r where
  toFun := components
  invFun := tensor
  left_inv := tensor_components
  right_inv := components_tensor
  map_add' := components_add
  map_smul' := components_smul

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

abbrev MarkedForm (V : Type*) [AddCommGroup V] [Module ℂ V] (r : ℕ) :=
  MultilinearMap ℂ (fun _ : Slots r => V) ℂ

def markedTensor {r : ℕ} (e : V ≃ₗ[ℂ] Vector) (J : Jet r) : MarkedForm V r :=
  (tensor J).compLinearMap (fun _ => e.toLinearMap)

def markedComponents {r : ℕ} (e : V ≃ₗ[ℂ] Vector) (f : MarkedForm V r) : Jet r :=
  components (f.compLinearMap (fun _ => e.symm.toLinearMap))

theorem markedComponents_markedTensor {r : ℕ} (e : V ≃ₗ[ℂ] Vector) (J : Jet r) :
    markedComponents e (markedTensor e J) = J := by
  have h : (markedTensor e J).compLinearMap (fun _ => e.symm.toLinearMap) = tensor J := by
    ext v
    simp only [markedTensor, MultilinearMap.compLinearMap_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
  rw [markedComponents, h, components_tensor]

theorem markedTensor_markedComponents {r : ℕ} (e : V ≃ₗ[ℂ] Vector)
    (f : MarkedForm V r) : markedTensor e (markedComponents e f) = f := by
  unfold markedTensor markedComponents
  rw [tensor_components]
  ext v
  simp only [MultilinearMap.compLinearMap_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]

def markedCoordinateLinearEquiv (r : ℕ) (e : V ≃ₗ[ℂ] Vector) :
    MarkedForm V r ≃ₗ[ℂ] Jet r where
  toFun := markedComponents e
  invFun := markedTensor e
  left_inv := markedTensor_markedComponents e
  right_inv := markedComponents_markedTensor e
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end ProjectiveTwistorEinsteinGerms.TensorCurvature
