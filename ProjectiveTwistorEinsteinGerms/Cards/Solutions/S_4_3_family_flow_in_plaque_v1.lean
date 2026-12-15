module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_family_flow_in_plaque
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_plaque_analytic_continuation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_pregeodesic_prescribed_speed
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology

theorem S_4_3_family_flow_in_plaque_v1 (hext : T_4_3_plaque_analytic_continuation)
    (hparam : T_4_3_pregeodesic_prescribed_speed) : T_4_3_family_flow_in_plaque := by
  intro g γ ρ R K T hg hflow hT X k p y₀ hxcont hkcont hpl hlaunch
  let f := fun y => γ (X y 0) (k y)
  let Z := fun y t => X y (f y t p)
  let ev : Point →L[ℂ] ℂ := ContinuousLinearMap.proj p
  let L := fun u : (Fin 5 → ℂ) × ℂ => (X u.1 0,k u.1,u.2)
  let u₀ := (y₀,(0 : ℂ))
  have hdom : IsOpen (flowDom R K T) :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      ((isOpen_lt (continuous_norm.comp (continuous_fst.comp continuous_snd)) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const))
  have hfirst : ContinuousAt ((fun y => X y 0) ∘ (Prod.fst : ((Fin 5 → ℂ) × ℂ) → _)) (y₀,(0 : ℂ)) :=
    ContinuousAt.comp (g := fun y => X y 0) (f := Prod.fst) hxcont continuous_fst.continuousAt
  have hspeed : ContinuousAt (fun u : (Fin 5 → ℂ) × ℂ => k u.1) (y₀,(0 : ℂ)) :=
    hkcont.comp (f := Prod.fst) (continuous_fst.continuousAt (x := (y₀,(0 : ℂ))))
  have hl : ContinuousAt L u₀ := hfirst.prodMk (hspeed.prodMk (continuous_snd.continuousAt (x := u₀)))
  have hl₀ : L u₀ ∈ flowDom R K T :=
    ⟨hlaunch.self_of_nhds.2.1,hlaunch.self_of_nhds.2.2.1,by simpa only [L,u₀,norm_zero] using hT⟩
  have hfcont : ContinuousAt (fun u : (Fin 5 → ℂ) × ℂ => f u.1 u.2) u₀ :=
    ((hflow.1.differentiableAt (hdom.mem_nhds hl₀)).continuousAt).comp hl
  have hf₀ : f y₀ 0 p = 0 :=
    (congrFun (hflow.2 _ _ hlaunch.self_of_nhds.2.1 hlaunch.self_of_nhds.2.2.1).1 p).trans
      hpl.self_of_nhds.2.1
  have hpt : Tendsto (fun u : (Fin 5 → ℂ) × ℂ => (u.1,f u.1 u.2 p)) (𝓝 u₀) (𝓝 u₀) := by
    have hc := (continuous_fst.continuousAt (x := u₀)).prodMk (ev.continuous.continuousAt.comp hfcont)
    have h : Tendsto (fun u : (Fin 5 → ℂ) × ℂ => (u.1,f u.1 u.2 p))
        (𝓝 u₀) (𝓝 (y₀,f y₀ 0 p)) := hc.tendsto
    simpa only [hf₀] using h
  have hfa (y : Fin 5 → ℂ) (hy : ‖X y 0‖ < R ∧ ‖k y‖ < K) (t : ℂ) (ht : ‖t‖ < T) :
      AnalyticAt ℂ (f y) t := by
    apply DifferentiableOn.analyticAt (s := Metric.ball (0 : ℂ) T) _ (Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr ht))
    intro s hs
    have H : (X y 0,k y,s) ∈ flowDom R K T := ⟨hy.1,hy.2,mem_ball_zero_iff.mp hs⟩
    let q := fun t : ℂ => (X y 0,k y,t)
    have dq : DifferentiableAt ℂ q s := (differentiableAt_const (X y 0)).prodMk
      ((differentiableAt_const (k y)).prodMk differentiableAt_id)
    let flow := fun u : Point × Point × ℂ => γ u.1 u.2.1 u.2.2
    have dflow : DifferentiableAt ℂ flow (q s) := hflow.1.differentiableAt (hdom.mem_nhds H)
    exact (dflow.comp s dq).differentiableWithinAt
  have hkeep := hl.tendsto.eventually (hdom.mem_nhds hl₀)
  have hdata : ∀ᶠ u in 𝓝 u₀, AnalyticAt ℂ (f u.1) u.2 ∧
      AnalyticAt ℂ (X u.1) (f u.1 u.2 p) := by
    filter_upwards [hkeep,hpt.eventually hpl] with u hu hx
    exact ⟨hfa _ ⟨hu.1,hu.2.1⟩ _ hu.2.2,hx.1⟩
  have hana : ∀ᶠ u in 𝓝 u₀, AnalyticAt ℂ (f u.1) u.2 ∧ AnalyticAt ℂ (Z u.1) u.2 := by
    filter_upwards [hdata] with u h
    have he : AnalyticAt ℂ (fun t : ℂ => f u.1 t p) u.2 := by
      exact ((ev.analyticAt (f u.1 u.2)).comp (f := f u.1) h.1)
    exact ⟨h.1,AnalyticAt.comp (g := X u.1) (f := fun t : ℂ => f u.1 t p) h.2 he⟩
  have hys : Tendsto (fun y : Fin 5 → ℂ => (y,(0 : ℂ))) (𝓝 y₀) (𝓝 u₀) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto
  have hfib : ∀ᶠ y in 𝓝 y₀, f y =ᶠ[𝓝 (0 : ℂ)] Z y := by
    filter_upwards [hlaunch,hys.eventually hpl.eventually_nhds] with y hy hp
    obtain ⟨a,ha,hk⟩ := hy.2.2.2.2
    have ht : Tendsto (fun t : ℂ => (y,t)) (𝓝 (0 : ℂ)) (𝓝 (y,0)) :=
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
    have ht' := ht.eventually hp
    obtain ⟨τ,σ,_,hσ,_,_,hσ₀,_,hr⟩ := hparam g γ ρ R K T (X y) 0 hg hflow hy.1 hy.2.1
      hT hp.self_of_nhds.1 hy.2.2.2.1 (ht'.mono fun _ h => h.2.2) a ha (hk ▸ hy.2.2.1)
    rw [← hk] at hr
    have hσt : Tendsto σ (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by simpa only [hσ₀] using hσ.continuousAt.tendsto
    filter_upwards [hr,hσt.eventually ht'] with t htime hcoord
    have he : f y t = X y (σ t) := htime.2
    have heₚ : f y t p = σ t := (congrFun he p).trans hcoord.2.1
    simpa only [Z,heₚ] using he
  obtain ⟨δ,hδ,hall⟩ := hext y₀ f Z hana hfib
  obtain ⟨d,hd,hnear⟩ := Metric.eventually_nhds_iff.mp hdata
  refine ⟨min d δ,lt_min hd hδ,?_⟩
  intro y hy t ht
  have hh := hall y (Metric.ball_subset_ball (min_le_right d δ) hy) t
    (Metric.ball_subset_ball (min_le_right d δ) ht)
  change dist y y₀ < min d δ at hy
  change dist t 0 < min d δ at ht
  have ha := @hnear (y,t) (by
    rw [Prod.dist_eq]
    exact max_lt (hy.trans_le (min_le_left _ _)) (ht.trans_le (min_le_left _ _)))
  have he := ev.hasFDerivAt.comp_hasDerivAt t ha.1.differentiableAt.hasDerivAt
  have hdZ := ha.2.differentiableAt.hasDerivAt.scomp t he
  exact ⟨hh.1,hh.2.trans hdZ.deriv⟩

end ProjectiveTwistorEinsteinGerms.Cards

