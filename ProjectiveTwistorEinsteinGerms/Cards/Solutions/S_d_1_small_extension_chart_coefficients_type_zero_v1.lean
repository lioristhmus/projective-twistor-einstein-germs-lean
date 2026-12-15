module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_small_extension_chart_coefficients_type_zero
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.TensorProduct.Basis

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped TensorProduct

variable {K A A' B : Type} [Field K] [CommRing A] [CommRing A'] [CommRing B]
  [Algebra K A] [Algebra K A'] [Algebra K B]

theorem S_d_1_small_extension_chart_coefficients_type_zero_v1.augmentation_tmul (residue : A' →ₐ[K] K) (a : A') (b : B) :
    d1_chart_augmentation residue (a ⊗ₜ[K] b) = residue a • b := rfl

theorem S_d_1_small_extension_chart_coefficients_type_zero_v1.reduction_toLinearMap (reduce : A' →ₐ[K] A) :
    (Algebra.TensorProduct.map reduce (AlgHom.id K B)).toLinearMap =
      reduce.toLinearMap.rTensor B :=
  TensorProduct.ext' fun _ _ => rfl

/-- Exactness identifies the chartwise reduction kernel with the tensor product of the
coefficient kernel and the chart ring. Surjectivity supplies local lifts of coefficients. -/
theorem S_d_1_small_extension_chart_coefficients_type_zero_v1.reduction_exact (reduce : A' →ₐ[K] A) (hsurj : Function.Surjective reduce) :
    Function.Injective ((LinearMap.ker reduce.toLinearMap).subtype.rTensor B) ∧
    Function.Exact ((LinearMap.ker reduce.toLinearMap).subtype.rTensor B)
      (Algebra.TensorProduct.map reduce (AlgHom.id K B)) ∧
    Function.Surjective (Algebra.TensorProduct.map reduce (AlgHom.id K B)) := by
  let inclusion := (LinearMap.ker reduce.toLinearMap).subtype
  have hmap := S_d_1_small_extension_chart_coefficients_type_zero_v1.reduction_toLinearMap (B := B) reduce
  change Function.Injective (inclusion.rTensor B) ∧
    Function.Exact (inclusion.rTensor B)
      (Algebra.TensorProduct.map reduce (AlgHom.id K B)).toLinearMap ∧
    Function.Surjective (Algebra.TensorProduct.map reduce (AlgHom.id K B)).toLinearMap
  rw [hmap]
  obtain ⟨retract, hretract⟩ := inclusion.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  obtain ⟨sectionMap, hsection⟩ := reduce.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hsurj)
  have hinj : Function.LeftInverse (retract.rTensor B) (inclusion.rTensor B) := by
    intro x
    rw [← LinearMap.rTensor_comp_apply, hretract, LinearMap.rTensor_id_apply]
  have hsurj' : Function.RightInverse (sectionMap.rTensor B) (reduce.toLinearMap.rTensor B) := by
    intro x
    rw [← LinearMap.rTensor_comp_apply, hsection, LinearMap.rTensor_id_apply]
  let project := LinearMap.codRestrict (LinearMap.ker reduce.toLinearMap)
    (LinearMap.id - sectionMap.comp reduce.toLinearMap) (by
      intro a
      change reduce (a - sectionMap (reduce a)) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr (DFunLike.congr_fun hsection (reduce a)).symm)
  have hsplit : inclusion.comp project + sectionMap.comp reduce.toLinearMap = LinearMap.id := by
    ext a
    exact sub_add_cancel _ _
  have hzero : reduce.toLinearMap.comp inclusion = 0 := by
    ext a
    exact a.property
  refine ⟨hinj.injective, ?_, hsurj'.surjective⟩
  intro x
  constructor
  · intro hx
    refine ⟨project.rTensor B x, ?_⟩
    have hadd := DFunLike.congr_fun
      (congrArg (fun f : A' →ₗ[K] A' => f.rTensor B) hsplit) x
    simpa [LinearMap.rTensor_comp, hx] using hadd
  · rintro ⟨y, rfl⟩
    rw [← LinearMap.rTensor_comp_apply, hzero, LinearMap.rTensor_zero, LinearMap.zero_apply]

/-- A lift of a chart function has the same central value as that function. -/
theorem S_d_1_small_extension_chart_coefficients_type_zero_v1.augmentation_reduce (residue : A →ₐ[K] K) (reduce : A' →ₐ[K] A)
    (x : A' ⊗[K] B) :
    d1_chart_augmentation residue (Algebra.TensorProduct.map reduce (AlgHom.id K B) x) =
      d1_chart_augmentation (residue.comp reduce) x := by
  refine x.inductionOn (fun a b => ?_) (fun x y hx hy => ?_)
  · rfl
  · simp only [map_add, hx, hy]

/-- Extension of the small-extension annihilation equation from coefficients to any chart
ring. The kernel elements on both factors are obtained from tensor-product exactness. -/
theorem S_d_1_small_extension_chart_coefficients_type_zero_v1.annihilation (residue : A' →ₐ[K] K) (reduce : A' →ₐ[K] A)
    (hsurj : Function.Surjective reduce)
    (hsmall : ∀ a b : A', residue a = 0 → reduce b = 0 → a * b = 0)
    (x y : A' ⊗[K] B) (hx : d1_chart_augmentation residue x = 0)
    (hy : Algebra.TensorProduct.map reduce (AlgHom.id K B) y = 0) : x * y = 0 := by
  have hresidue : Function.Surjective residue := fun k =>
    ⟨algebraMap K A' k, by simp⟩
  have hx' : Algebra.TensorProduct.map residue (AlgHom.id K B) x = 0 := by
    apply (Algebra.TensorProduct.lid K B).injective
    exact hx.trans (map_zero _).symm
  obtain ⟨u, rfl⟩ := ((S_d_1_small_extension_chart_coefficients_type_zero_v1.reduction_exact residue hresidue).2.1 x).mp hx'
  obtain ⟨v, rfl⟩ := ((S_d_1_small_extension_chart_coefficients_type_zero_v1.reduction_exact reduce hsurj).2.1 y).mp hy
  refine u.inductionOn (fun a p => ?_) (fun u w hu hw => ?_)
  · refine v.inductionOn (fun b q => ?_) (fun v w hv hw => ?_)
    · simp only [LinearMap.rTensor_tmul, Submodule.subtype_apply,
        Algebra.TensorProduct.tmul_mul_tmul]
      rw [hsmall a b a.property b.property, TensorProduct.zero_tmul]
    · simp only [map_add, mul_add, hv, hw, add_zero]
  · simp only [map_add, add_mul, hu, hw, add_zero]

/-- The section ring of a local graph is free over the thickened coefficient ring. -/
theorem S_d_1_small_extension_chart_coefficients_type_zero_v1.chart_free : Module.Free A' (A' ⊗[K] B) := inferInstance

theorem S_d_1_small_extension_chart_coefficients_type_zero_v1 : T_d_1_small_extension_chart_coefficients_type_zero := by
  intro K A A' B _ _ _ _ _ _ _ residue reduce hsurj
  exact ⟨S_d_1_small_extension_chart_coefficients_type_zero_v1.reduction_exact reduce hsurj,
    S_d_1_small_extension_chart_coefficients_type_zero_v1.augmentation_reduce residue reduce,
    S_d_1_small_extension_chart_coefficients_type_zero_v1.annihilation (residue.comp reduce) reduce hsurj,
    S_d_1_small_extension_chart_coefficients_type_zero_v1.chart_free⟩

end ProjectiveTwistorEinsteinGerms.Cards
