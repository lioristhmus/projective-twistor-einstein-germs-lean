module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_atlas_sky_normal
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_levi_chain
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_contact_normal_fiber
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_holo_map_smooth_germ
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

theorem S_4_2_atlas_sky_normal_v1 (chain : T_4_2_sky_levi_chain)
    (smooth : T_4_2_holo_map_smooth_germ)
    (fiber : T_4_2_contact_normal_fiber) : T_4_2_atlas_sky_normal := by
  intro ι U O φ α c S x atlas contact sky hol a b z A vis
  let q (y : ℂ × ℂ) := atlasCoord φ (S x a b y) A
  have near : ∀ᶠ y in 𝓝 z, AtlasInChart O (S x a b y) A := (hol a b z A vis).1
  have qa := smooth _ _ q z (near.mono fun y hy => (hol a b y A hy).2) 2
  have hU : q z ∈ U A := (atlas.2.1 A (S x a b z).1).2
    (atlas.2.2.2.2.1 (S x a b z).1 A vis)
  have nh : ∀ᶠ y in 𝓝 (q z), y ∈ U A := (atlas.1 A).mem_nhds hU
  have ha := smooth _ _ (α A) (q z) (nh.mono fun y hy => (contact.2.1 A).differentiableAt ((atlas.1 A).mem_nhds hy)) 2
  have dq := qa.differentiableAt (by norm_num)
  have da := ha.differentiableAt (by norm_num)
  have zero (v : ℂ × ℂ) : (fun y => α A (q y) (fderiv ℂ q y v)) =ᶠ[𝓝 z] fun _ => (0 : ℂ) :=
    near.mono fun y hy => sky.2.2.1 a b y A hy v
  have iso (u v : ℂ × ℂ) : formDeriv (α A) (q z) (fderiv ℂ q z u) (fderiv ℂ q z v) = 0 := by
    rw [chain _ _ _ _ qa da u v,(zero u).fderiv_eq,(zero v).fderiv_eq]
    simp
  constructor
  · intro v t
    have D := ((ha.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).comp z dq
    have L := ((qa.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply (differentiableAt_const t)
    exact ((D.clm_apply (differentiableAt_const v)).clm_apply L).sub
      ((D.clm_apply L).clm_apply (differentiableAt_const v))
  · exact fiber (α A) (q z) (fderiv ℂ q z).toLinearMap (sky.2.1.2 a b z A vis)
      (contact.2.2.1 A _ hU) (contact.2.2.2.1 A _ hU) (sky.2.2.1 a b z A vis) iso
end ProjectiveTwistorEinsteinGerms.Cards
