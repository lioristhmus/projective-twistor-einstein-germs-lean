module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_holo_map_smooth_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_contDiffOn
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology Module

theorem S_4_2_holo_map_smooth_germ_v1 (smooth : T_holo_contDiffOn) :
    T_4_2_holo_map_smooth_germ := by
  classical
  intro E F _ _ _ _ _ _ q z diff n
  obtain ⟨V,hV,op,hz⟩ := mem_nhds_iff.mp diff
  let e := (Basis.ofVectorSpace ℂ F).equivFun.toContinuousLinearEquiv
  have hd : ContDiffAt ℂ n (fun y => e (q y)) z := by
    refine contDiffAt_pi.2 fun i => ?_
    apply (smooth E V _ op ?_ n).contDiffAt (op.mem_nhds hz)
    intro y hy
    exact (differentiableAt_pi.1 (e.differentiableAt.comp y (hV hy)) i).differentiableWithinAt
  simpa only [Function.comp_def,ContinuousLinearEquiv.symm_apply_apply] using e.symm.contDiff.contDiffAt.comp z hd
end ProjectiveTwistorEinsteinGerms.Cards
