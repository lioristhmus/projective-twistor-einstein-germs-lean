module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_box_normalized_velocity
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards

open Filter FixedTangent
open scoped Topology

theorem S_4_3_box_normalized_velocity_v1 : T_4_3_box_normalized_velocity := by
  intro q p e y₀ t₀ htar hq he
  let b := fun u : (Fin 5 → ℂ) × ℂ => (e.symm u).1
  let V := fun u : (Fin 5 → ℂ) × ℂ => (fderiv ℂ b u) (0,1)
  have horig : ∀ᶠ u in 𝓝 (y₀,t₀), u ∈ e.target ∧ ContDiffAt ℂ 2 e.symm u :=
    (show ∀ᶠ u in 𝓝 (y₀,t₀), u ∈ e.target from e.open_target.mem_nhds htar).and (he.eventually (by decide))
  have hlocal (u : (Fin 5 → ℂ) × ℂ) (h : ContDiffAt ℂ 2 e.symm u) :
      deriv (fun t : ℂ => (e.symm (u.1,t)).1) u.2 = V u := by
    have hd : DifferentiableAt ℂ b u := h.fst.differentiableAt (by decide)
    have ht : HasDerivAt (fun t : ℂ => (u.1,t)) (0,1) u.2 :=
      (hasFDerivAt_prodMk_right (𝕜 := ℂ) u.1 u.2).hasDerivAt
    exact (hd.hasFDerivAt.comp_hasDerivAt u.2 ht).deriv
  filter_upwards [horig.eventually_nhds] with u hu
  have ht : Tendsto (fun t : ℂ => (u.1,t)) (𝓝 u.2) (𝓝 u) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have hline := ht.eventually hu
  have heq : ∀ᶠ t in 𝓝 u.2, q (e.symm (u.1,t)) = u.1 ∧ (e.symm (u.1,t)).1 p = t := by
    filter_upwards [hline] with t h
    have H := (hq (e.symm (u.1,t))).symm.trans (e.right_inv h.1)
    exact ⟨congrArg Prod.fst H,congrArg Prod.snd H⟩
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp hline
  have hX : AnalyticAt ℂ (fun t : ℂ => (e.symm (u.1,t)).1) u.2 := by
    apply DifferentiableOn.analyticAt (s := Metric.ball u.2 r) _ (Metric.ball_mem_nhds _ hr)
    intro t ht'
    exact (((hball ht').2.fst.differentiableAt (by decide)).comp t ((differentiableAt_const _).prodMk differentiableAt_id)).differentiableWithinAt
  have hZ : AnalyticAt ℂ (fun t : ℂ => (e.symm (u.1,t)).2) u.2 := by
    apply DifferentiableOn.analyticAt (s := Metric.ball u.2 r) _ (Metric.ball_mem_nhds _ hr)
    intro t ht'
    exact (((hball ht').2.snd.differentiableAt (by decide)).comp t ((differentiableAt_const _).prodMk differentiableAt_id)).differentiableWithinAt
  have h1 := hu.self_of_nhds.2
  have hreg : ContDiffAt ℂ 1 (fderiv ℂ b) u :=
    (show ContDiffAt ℂ 2 b u from h1.fst).fderiv_right (by decide)
  have hv : DifferentiableAt ℂ V u :=
    (hreg.differentiableAt (by decide)).clm_apply (differentiableAt_const _)
  have hrew : (fun z : (Fin 5 → ℂ) × ℂ => deriv (fun t : ℂ => (e.symm (z.1,t)).1) z.2) =ᶠ[𝓝 u] V :=
    hu.mono fun z h => hlocal z h.2
  have heval := (ContinuousLinearMap.proj p : MPt →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt u.2
    hX.differentiableAt.hasDerivAt
  have hid : (fun t : ℂ => (e.symm (u.1,t)).1 p) =ᶠ[𝓝 u.2] id :=
    heq.mono fun _ h => h.2
  refine ⟨hv.congr_of_eventuallyEq hrew, ?_, hX, hZ, heq⟩
  exact heval.deriv.symm.trans (hid.deriv_eq.trans (deriv_id u.2))

end ProjectiveTwistorEinsteinGerms.Cards
