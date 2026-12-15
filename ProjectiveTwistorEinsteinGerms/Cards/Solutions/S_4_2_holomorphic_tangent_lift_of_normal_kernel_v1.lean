module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_analytic_immersion_adapted_chart
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_holomorphic_tangent_lift_of_normal_kernel
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Filter Topology

theorem S_4_2_holomorphic_tangent_lift_of_normal_kernel_v1
    (adapt : T_d_1_analytic_immersion_adapted_chart) :
    T_4_2_holomorphic_tangent_lift_of_normal_kernel := by
  classical
  intro f v q hf hi hv
  constructor
  · intro hr
    obtain ⟨N,e,_,hq,he,_,hinv,_⟩ := adapt f q hf hi
    let U := {z : ℂ × ℂ | (z, (0 : N)) ∈ e.source}
    have hU : IsOpen U := e.open_source.preimage (continuous_id.prodMk continuous_const)
    let ρ := fun y : Fin 5 → ℂ => (e.symm y).1
    have ef (z : ℂ × ℂ) : e (z,(0 : N)) = f z := by simp [he]
    have htarget {z} (hz : z ∈ U) : f z ∈ e.target := ef z ▸ e.map_source hz
    have hρ {z} (hz : z ∈ U) : AnalyticAt ℂ ρ (f z) := analyticAt_fst.comp (hinv _ (htarget hz))
    have hinverse {z} (hz : z ∈ U) : ρ (f z) = z := by
      change (e.symm (f z)).1 = z
      rw [← ef z, e.left_inv hz]
    let t := fun z => fderiv ℂ ρ (f z) (v z)
    refine ⟨t, ?_⟩
    filter_upwards [hU.mem_nhds hq, hf.eventually_analyticAt, hv, hr] with z hz hfz hvz hrz
    refine ⟨(((hρ hz).fderiv.differentiableAt.comp z hfz.differentiableAt).clm_apply hvz), ?_⟩
    have hfg : (ρ ∘ f) =ᶠ[𝓝 z] id := by
      filter_upwards [hU.mem_nhds hz] with w hw
      exact hinverse hw
    have hid : (fderiv ℂ ρ (f z)).comp (fderiv ℂ f z) = ContinuousLinearMap.id ℂ (ℂ × ℂ) := by
      simpa only [fderiv_comp z (hρ hz).differentiableAt hfz.differentiableAt, fderiv_id] using (hfg.fderiv_eq (𝕜 := ℂ))
    obtain ⟨w,hw⟩ := hrz
    change fderiv ℂ f z w = v z at hw
    have left : fderiv ℂ ρ (f z) (fderiv ℂ f z w) = w :=
      congrArg (fun L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) => L w) hid
    change fderiv ℂ f z (fderiv ℂ ρ (f z) (v z)) = v z
    rw [← hw,left]
  · rintro ⟨t,ht⟩
    filter_upwards [ht] with z hz
    exact ⟨t z,hz.2⟩
end ProjectiveTwistorEinsteinGerms.Cards
