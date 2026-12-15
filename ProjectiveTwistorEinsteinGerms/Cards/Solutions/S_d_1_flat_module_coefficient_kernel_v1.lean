module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_flat_module_coefficient_kernel

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open scoped TensorProduct

private def d1_coefficient_action {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (m : Ideal A) : m ⊗[A] M →ₗ[A] M :=
  (TensorProduct.lid A M).toLinearMap.comp (m.subtype.rTensor M)

private theorem d1_coefficient_action_tmul {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (m : Ideal A) (a : m) (x : M) : d1_coefficient_action m (a ⊗ₜ[A] x) = (a : A) • x := by
  rw [d1_coefficient_action, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    Submodule.subtype_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul]

private theorem d1_coefficient_action_range {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (m : Ideal A) : LinearMap.range (d1_coefficient_action (M := M) m) = m • ⊤ := by
  apply le_antisymm
  · rintro x ⟨t, rfl⟩
    refine t.inductionOn ?_ ?_
    · intro a x
      rw [d1_coefficient_action_tmul]
      exact Submodule.smul_mem_smul a.property Submodule.mem_top
    · intro u v hu hv
      rw [map_add]
      exact Submodule.add_mem _ hu hv
  · apply Submodule.smul_le.mpr
    intro a ha x _
    exact ⟨(⟨a, ha⟩ : m) ⊗ₜ[A] x, d1_coefficient_action_tmul m ⟨a, ha⟩ x⟩

theorem S_d_1_flat_module_coefficient_kernel_v1 : T_d_1_flat_module_coefficient_kernel := by
  intro A M N _ _ _ _ _ f hf hflat m
  let _ : Module.Flat A N := hflat
  apply le_antisymm
  · intro x hx
    have hxker : f x = 0 := hx.1
    obtain ⟨t, rfl⟩ := (d1_coefficient_action_range (M := M) m).ge hx.2
    have hcomm (y : m ⊗[A] M) : d1_coefficient_action m ((f.lTensor m) y) =
        f (d1_coefficient_action m y) := by
      refine y.inductionOn ?_ ?_
      · intro a x
        rw [LinearMap.lTensor_tmul, d1_coefficient_action_tmul, d1_coefficient_action_tmul, map_smul]
      · intro u v hu hv
        simp only [map_add, hu, hv]
    have hinj : Function.Injective (d1_coefficient_action (M := N) m) :=
      (TensorProduct.lid A N).injective.comp
        (Module.Flat.rTensor_preserves_injective_linearMap (M := N) m.subtype Subtype.val_injective)
    have ht : (f.lTensor m) t = 0 := hinj ((hcomm t).trans (hxker.trans (map_zero _).symm))
    obtain ⟨w, rfl⟩ := (lTensor_exact m (LinearMap.exact_subtype_ker_map f) hf _).mp ht
    refine w.inductionOn ?_ ?_
    · intro a y
      rw [LinearMap.lTensor_tmul, d1_coefficient_action_tmul]
      exact Submodule.smul_mem_smul a.property y.property
    · intro u v hu hv
      simp only [map_add]
      exact Submodule.add_mem _ hu hv
  · exact le_inf Submodule.smul_le_right (smul_mono_right m le_top)

end ProjectiveTwistorEinsteinGerms.Cards
