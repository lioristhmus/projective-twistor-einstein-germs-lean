module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_artin_chart_augmentation_kernel
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_small_extension_chart_coefficients_type_zero

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped TensorProduct

theorem S_d_1_artin_chart_augmentation_kernel_v1
    (hcoeff : T_d_1_small_extension_chart_coefficients_type_zero) :
    T_d_1_artin_chart_augmentation_kernel := by
  intro A B _ _ _ _ residue
  let m := RingHom.ker residue.toRingHom
  let R := A ⊗[ℂ] B
  let augment := d1_chart_augmentation (B := B) residue
  have hresidue : Function.Surjective residue := fun k => ⟨algebraMap ℂ A k, by simp⟩
  apply le_antisymm
  · intro x hx
    change augment x = 0 at hx
    have hreduce : Algebra.TensorProduct.map residue (AlgHom.id ℂ B) x = 0 := by
      apply (Algebra.TensorProduct.lid ℂ B).injective
      exact hx.trans (map_zero _).symm
    obtain ⟨y, rfl⟩ := ((hcoeff (B := B) (AlgHom.id ℂ ℂ) residue hresidue).1.2.1 x).mp hreduce
    change ((LinearMap.ker residue.toLinearMap).subtype.rTensor B) y ∈ (m.map (algebraMap A R))
    change ((LinearMap.ker residue.toLinearMap).subtype.rTensor B) y ∈
      (m.map (algebraMap A R)).restrictScalars A
    rw [← Ideal.smul_top_eq_map]
    refine y.inductionOn (fun a b => ?_) (fun y z hy hz => ?_)
    · rw [LinearMap.rTensor_tmul, Submodule.subtype_apply]
      have ha : (a : A) ∈ m := a.property
      have hb : (1 : A) ⊗ₜ[ℂ] b ∈ (⊤ : Submodule A R) := Submodule.mem_top
      simpa only [TensorProduct.smul_tmul', smul_eq_mul, mul_one] using Submodule.smul_mem_smul ha hb
    · rw [map_add]
      exact Submodule.add_mem _ hy hz
  · apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change augment (algebraMap A R a) = 0
    change residue a • (1 : B) = 0
    rw [show residue a = 0 from ha, zero_smul]

end ProjectiveTwistorEinsteinGerms.Cards
