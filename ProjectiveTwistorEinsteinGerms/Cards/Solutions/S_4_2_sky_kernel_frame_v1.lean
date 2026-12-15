module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_kernel_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_atlas_sky_normal
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_holo_map_smooth_germ
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

private noncomputable def dualSpinFrame (m : ℂ) (hm : m ≠ 0) :
    Module.Dual ℂ (ℂ × ℂ) ≃ₗ[ℂ] ℂ × ℂ where
  toFun l := (l (1,0) / m, l (0,1) / m)
  invFun v := (m * v.1) • LinearMap.fst ℂ ℂ ℂ + (m * v.2) • LinearMap.snd ℂ ℂ ℂ
  map_add' := by intro l k; ext <;> simp [add_div]
  map_smul' := by intro a l; ext <;> simp [mul_div_assoc]
  left_inv := by
    intro l
    apply LinearMap.ext
    intro p
    have eq : p.1 • ((1,0) : ℂ × ℂ) + p.2 • ((0,1) : ℂ × ℂ) = p := by ext <;> simp
    have E := congrArg l eq
    simp only [map_add,map_smul,smul_eq_mul] at E
    change m * (l (1,0) / m) * p.1 + m * (l (0,1) / m) * p.2 = l p
    rw [← E]
    field_simp
  right_inv := by intro p; ext <;> simp [hm]

theorem S_4_2_sky_kernel_frame_v1 (normal : T_4_2_atlas_sky_normal)
    (smooth : T_4_2_holo_map_smooth_germ) : T_4_2_sky_kernel_frame := by
  intro ι U O φ α c S x atlas contact sky hol a b z A vis μ nz dm
  let q (y : ℂ × ℂ) := atlasCoord φ (S x a b y) A
  have near := (hol a b z A vis).1
  have qa := smooth _ _ q z (near.mono fun y hy => (hol a b y A hy).2) 2
  have hU : q z ∈ U A := (atlas.2.1 A (S x a b z).1).2
    (atlas.2.2.2.2.1 (S x a b z).1 A vis)
  have nh : ∀ᶠ y in 𝓝 (q z), y ∈ U A := (atlas.1 A).mem_nhds hU
  have ha := smooth _ _ (α A) (q z) (nh.mono fun y hy =>
    (contact.2.1 A).differentiableAt ((atlas.1 A).mem_nhds hy)) 2
  constructor
  · intro V hV t
    have dq := qa.differentiableAt (by norm_num)
    have D := ((ha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).comp z dq
    have L := ((qa.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply (differentiableAt_const t)
    have numerator : DifferentiableAt ℂ (fun y => formDeriv (α A) (q y) (V y) (fderiv ℂ q y t)) z :=
      ((D.clm_apply hV).clm_apply L).sub ((D.clm_apply L).clm_apply hV)
    have invμ : DifferentiableAt ℂ (fun y => (μ y)⁻¹) z := (hasDerivAt_inv nz).differentiableAt.comp z dm
    simpa only [div_eq_mul_inv] using numerator.fun_mul invμ
  · obtain ⟨_,out,sur,val,E,eq⟩ := normal _ _ _ _ _ _ S x atlas contact sky hol a b z A vis
    refine ⟨out,sur,val,E.trans (dualSpinFrame (μ z) nz),?_⟩
    intro v h
    exact Prod.ext (congrArg (fun w => w / μ z) (eq v h (1,0)))
      (congrArg (fun w => w / μ z) (eq v h (0,1)))
end ProjectiveTwistorEinsteinGerms.Cards
