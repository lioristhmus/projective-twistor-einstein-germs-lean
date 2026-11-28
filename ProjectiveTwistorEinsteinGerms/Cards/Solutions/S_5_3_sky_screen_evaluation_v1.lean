module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_3_sky_screen_evaluation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_submersion
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kernel_abstract
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kodaira
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_legendre
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_twist
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields

theorem S_5_3_sky_screen_evaluation_v1 (subm : T_4_2_sky_submersion)
    (ker : T_4_2_sky_kernel_abstract) (kod : T_4_2_sky_kodaira)
    (leg : T_4_2_sky_legendre) (tw : T_4_2_sky_twist) : T_5_3_sky_screen_evaluation := by
  intro g F γ ρ R K T r Tm ι e φ hit hr hrR ht hT trans x hx a b z i hi q L D k α
  obtain ⟨sur,w₀,hw₀⟩ := subm g F γ ρ R K T r Tm ι e φ hit hr hrR ht hT trans x hx a b z i hi
  have hq : DifferentiableAt ℂ q (x,z) := by
    by_contra h
    change Function.Surjective (fderiv ℂ q (x,z)) at sur
    rw [fderiv_zero_of_not_differentiableAt h] at sur
    obtain ⟨y,hy⟩ := sur (fun _ => 1)
    have h := congrFun hy 0
    simp at h
  have vert (u : ℂ × ℂ) : D u = L (0,u) := by
    have h := HasFDerivAt.comp (x := z) hq.hasFDerivAt (hasFDerivAt_prodMk_right x z)
    exact congrArg (fun M : (ℂ × ℂ) →L[ℂ] (Fin 5 → ℂ) => M u) h.fderiv
  have horiz (v : MPt) : fderiv ℂ (fun y => q (y,z)) x v = L (v,0) := by
    have hl : HasFDerivAt (fun e : MPt => (e,z)) (ContinuousLinearMap.inl ℂ MPt (ℂ × ℂ)) x :=
      hasFDerivAt_prodMk_left x z
    have h := hq.hasFDerivAt.comp (f := fun e : MPt => (e,z)) x hl
    exact congrArg (fun M : MPt →L[ℂ] (Fin 5 → ℂ) => M v) h.fderiv
  have hf := (hit.2.2.2.2.2.1.2 x (mem_ball_zero_iff.mpr (by linarith : ‖x‖ < R))).2.1
  have hdet : (F x).det ≠ 0 := by
    intro h
    apply (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero
    rw [← hf, Matrix.det_mul, h, mul_zero]
  have hk : k ≠ 0 := by
    intro h
    have hh := congrFun (Matrix.eq_zero_of_mulVec_eq_zero hdet h) (p1Hat a,p1Hat b)
    simp [nullDir,p1Spinor] at hh
  obtain ⟨_,kernel⟩ := ker L k w₀ sur hw₀ hk
  have htwi := (tw g F γ ρ R K T r Tm ι e φ hit hr hrR ht hT trans x hx).2 a b z i hi
  refine ⟨sur,?_⟩
  intro v w
  have h₁ := kod g F γ ρ R K T r Tm ι e φ hit hr hrR ht hT trans x hx v a b z i hi
  change α (fderiv ℂ (fun y => q (y,z)) x v) = skyTwist F γ Tm r e φ x a b z i * metricPair (g x) k v at h₁
  rw [horiz] at h₁
  have h₂ := leg g F γ ρ R K T r Tm ι e φ hit hr hrR ht hT trans x hx a b z i hi w
  change α (D w) = 0 at h₂
  rw [vert] at h₂
  constructor
  · rw [show (v,w) = ((v,0) : MPt × (ℂ × ℂ)) + (0,w) by simp, map_add, map_add,h₁,h₂,add_zero]
    exact mul_eq_zero.trans (or_iff_right htwi)
  · constructor
    · rintro ⟨u,hu⟩
      rw [vert] at hu
      apply kernel v (w-u)
      rw [show (v,w-u) = (v,w) - (0,u) by simp, map_sub, hu, sub_self]
    · rintro ⟨c,rfl⟩
      refine ⟨w-c•w₀,?_⟩
      rw [vert]
      have he : ((c • k,w) : MPt × (ℂ × ℂ)) = (0,w-c•w₀) + c•(k,w₀) := by
        ext <;> simp
      rw [he,map_add,map_smul,hw₀,smul_zero,add_zero]

end ProjectiveTwistorEinsteinGerms.Cards
