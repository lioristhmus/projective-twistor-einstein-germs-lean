module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_projective_tangent_hyperplane
public import Mathlib.Analysis.Calculus.FDeriv.Congr
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent Filter Module
open scoped Topology

theorem S_4_3_projective_tangent_hyperplane_v1 : T_4_3_projective_tangent_hyperplane := by
  intro V r z p A B dV dr hloc hA hB hAV hBV hab
  let L := fderiv ℂ V z
  let ℓ := ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) p
  have hid := (hasFDerivAt_id (𝕜 := ℂ) z).congr_of_eventuallyEq (hloc.mono fun _ h => h.1)
  have hRV := (dr.hasFDerivAt.comp z dV.hasFDerivAt).unique hid
  have hzero := (hasFDerivAt_const (𝕜 := ℂ) (1 : ℂ) z).congr_of_eventuallyEq
    (hloc.mono fun _ h => h.2)
  have hPL := (ℓ.hasFDerivAt.comp z dV.hasFDerivAt).unique hzero
  have hp (w : ℂ × ℂ) : L w p = 0 := congrArg (fun M : (ℂ × ℂ) →L[ℂ] ℂ => M w) hPL
  have hleft (w : ℂ × ℂ) : fderiv ℂ r (V z) (L w) = w :=
    congrArg (fun M : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => M w) hRV
  let D : (ℂ × (ℂ × ℂ)) →ₗ[ℂ] MPt := ((LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight (V z)).coprod L.toLinearMap
  have hi : Function.Injective D := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨a,w⟩ h0
    change a • V z + L w = 0 at h0
    have hz := congrFun h0 p
    change a * V z p + L w p = 0 at hz
    have ha : a = 0 := by simpa only [hloc.self_of_nhds.2,hp,mul_one,add_zero] using hz
    subst a
    simp only [zero_smul,zero_add] at h0
    have hw : w = 0 := by rw [← hleft w,h0,map_zero]
    simp [hw]
  have hrank := LinearMap.finrank_range_of_inj hi
  have hker (C : MPt →ₗ[ℂ] ℂ) (hn : C ≠ 0) (hv : C (V z) = 0) (hL : ∀ w, C (L w) = 0) :
      LinearMap.range D = LinearMap.ker C := by
    have hsub : LinearMap.range D ≤ LinearMap.ker C := by
      rintro _ ⟨⟨a,w⟩,rfl⟩
      change C (a • V z + L w) = 0
      simp [hv,hL]
    have hk := Module.Dual.finrank_ker_add_one_of_ne_zero hn
    have hr : finrank ℂ (LinearMap.range D) = 3 := by simpa [Module.finrank_prod] using hrank
    have h4 : finrank ℂ MPt = 4 := by simp [MPt,Index]
    exact Submodule.eq_of_le_of_finrank_eq hsub (by omega)
  have heq := (hker A hA hAV fun w => (hab w).1).symm.trans (hker B hB hBV fun w => (hab w).2)
  obtain ⟨u,hu⟩ := (LinearMap.surjective hA) 1
  have hnu : B u ≠ 0 := by
    intro hz
    have hb : u ∈ LinearMap.ker B := hz
    rw [← heq] at hb
    exact one_ne_zero (hu.symm.trans (LinearMap.mem_ker.mp hb))
  refine ⟨B u,hnu,?_⟩
  intro v
  have ha : v - A v • u ∈ LinearMap.ker A := by
    change A (v - A v • u) = 0
    simp [hu]
  rw [heq] at ha
  have hb := LinearMap.mem_ker.mp ha
  simp only [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hb
  exact hb.trans (mul_comm _ _)

end ProjectiveTwistorEinsteinGerms.Cards
