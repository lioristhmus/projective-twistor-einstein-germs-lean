module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_joint_flow_velocity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_contDiffOn
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_3_joint_flow_velocity_v1 (hC : T_holo_contDiffOn) : T_4_3_joint_flow_velocity := by
  intro g R K Tm γ hf u hu
  let Γ := fun v : Point × Point × ℂ => γ v.1 v.2.1 v.2.2
  have hdom : IsOpen (flowDom R K Tm) :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have h₂ : ContDiffAt ℂ 2 Γ u := by
    refine contDiffAt_pi.2 fun i => ?_
    have hrow : DifferentiableOn ℂ (fun v => Γ v i) (flowDom R K Tm) := by
      intro v hv
      exact (differentiableAt_pi.mp (hf.1.differentiableAt (hdom.mem_nhds hv)) i).differentiableWithinAt
    exact_mod_cast (hC _ _ _ hdom hrow 2).contDiffAt (hdom.mem_nhds hu)
  have hd : ContDiffAt ℂ 1 (fderiv ℂ Γ) u := h₂.fderiv_right (by decide)
  let w : Point × Point × ℂ := (0,0,1)
  have hV : DifferentiableAt ℂ (fun v => fderiv ℂ Γ v w) u :=
    (hd.differentiableAt (by decide)).clm_apply (differentiableAt_const _)
  apply hV.congr_of_eventuallyEq
  have near : ∀ᶠ v in 𝓝 u, v ∈ flowDom R K Tm := hdom.mem_nhds hu
  filter_upwards [near] with v hv
  have hΓ : DifferentiableAt ℂ Γ v := hf.1.differentiableAt (hdom.mem_nhds hv)
  have htail : HasDerivAt (fun t : ℂ => (v.2.1,t)) (0,1) v.2.2 :=
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) v.2.1 v.2.2).hasDerivAt
  have ht : HasDerivAt (fun t : ℂ => (v.1,v.2.1,t)) w v.2.2 :=
    (hasFDerivAt_prodMk_right (𝕜 := ℂ) v.1 v.2).comp_hasDerivAt v.2.2 htail
  exact (hΓ.hasFDerivAt.comp_hasDerivAt _ ht).deriv

end ProjectiveTwistorEinsteinGerms.Cards
