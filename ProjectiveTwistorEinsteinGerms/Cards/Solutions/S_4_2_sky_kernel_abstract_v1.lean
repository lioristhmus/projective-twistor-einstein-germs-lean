module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kernel_abstract
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open Module

/-- The kernel of a surjection `MPt × ℂ² → ℂ⁵` has dimension one. -/
theorem S_4_2_sky_kernel_abstract_v1.finrank_ker (L : (MPt × (ℂ × ℂ)) →L[ℂ] (Fin 5 → ℂ))
    (hL : Function.Surjective L) :
    finrank ℂ (LinearMap.ker (L : (MPt × (ℂ × ℂ)) →ₗ[ℂ] (Fin 5 → ℂ))) = 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (L : (MPt × (ℂ × ℂ)) →ₗ[ℂ] (Fin 5 → ℂ))
  have hr : LinearMap.range (L : (MPt × (ℂ × ℂ)) →ₗ[ℂ] (Fin 5 → ℂ)) = ⊤ :=
    LinearMap.range_eq_top.mpr hL
  rw [hr, finrank_top, Module.finrank_prod, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at h
  simp only [Fintype.card_fin, Fintype.card_prod] at h
  omega

theorem S_4_2_sky_kernel_abstract_v1 : T_4_2_sky_kernel_abstract := by
  unfold T_4_2_sky_kernel_abstract
  intro L k w₀ hL hk hk0
  set K := LinearMap.ker (L : (MPt × (ℂ × ℂ)) →ₗ[ℂ] (Fin 5 → ℂ)) with hK
  have hmem : ((k, w₀) : MPt × (ℂ × ℂ)) ∈ K := hk
  let p₀ : K := ⟨(k, w₀), hmem⟩
  have hp₀ : p₀ ≠ 0 := by
    intro h
    apply hk0
    have := congrArg (fun q : K => (q : MPt × (ℂ × ℂ)).1) h
    simpa [p₀] using this
  have hspan := (finrank_eq_one_iff_of_nonzero' p₀ hp₀).mp
    (S_4_2_sky_kernel_abstract_v1.finrank_ker L hL)
  have key : ∀ (v : MPt) (w : ℂ × ℂ), L (v, w) = 0 → ∃ a : ℂ, v = a • k ∧ w = a • w₀ := by
    intro v w hvw
    have hm : ((v, w) : MPt × (ℂ × ℂ)) ∈ K := hvw
    obtain ⟨a, ha⟩ := hspan ⟨(v, w), hm⟩
    have h1 := congrArg (fun q : K => (q : MPt × (ℂ × ℂ))) ha
    simp only [SetLike.val_smul, p₀, Prod.smul_mk, Prod.mk.injEq] at h1
    exact ⟨a, h1.1.symm, h1.2.symm⟩
  refine ⟨fun w hw => ?_, fun v w hvw => ?_⟩
  · obtain ⟨a, ha1, ha2⟩ := key 0 w hw
    have ha : a = 0 := by
      rcases smul_eq_zero.mp ha1.symm with h | h
      · exact h
      · exact absurd h hk0
    rw [ha2, ha, zero_smul]
  · obtain ⟨a, ha1, -⟩ := key v w hvw
    exact ⟨a, ha1⟩

end ProjectiveTwistorEinsteinGerms.Cards
