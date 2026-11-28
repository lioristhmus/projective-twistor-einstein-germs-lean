module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_pregeodesic_clock
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_star_primitive
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology

private theorem clock_primitive (h : T_holo_star_primitive) (f : ℂ → ℂ) (s : ℂ)
    (ε : ℝ) (hf : DifferentiableOn ℂ f (ball s ε)) :
    ∃ u : ℂ → ℂ, u s = 0 ∧ ∀ r ∈ ball s ε, HasDerivAt u (f r) r := by
  let Ω : Set (ℂ × ℂ) := {p | ‖p.2‖ < ε}
  have ho : IsOpen Ω := isOpen_lt continuous_snd.norm continuous_const
  have hs : ∀ p ∈ Ω, ∀ a : ℝ, a ∈ Set.Icc (0 : ℝ) 1 → (p.1, (a : ℂ) * p.2) ∈ Ω := by
    intro p hp a ha
    change ‖(a : ℂ) * p.2‖ < ε
    rw [norm_mul, Complex.norm_of_nonneg ha.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans_lt hp
  have hmap (p : ℂ × ℂ) (hp : p ∈ Ω) : s + p.2 ∈ ball s ε := by
    simpa [Metric.mem_ball, dist_eq_norm] using (show ‖p.2‖ < ε from hp)
  have hdiff : DifferentiableOn ℂ (fun p : ℂ × ℂ => f (s + p.2)) Ω :=
    hf.comp (show DifferentiableOn ℂ (fun p : ℂ × ℂ => s + p.2) Ω by fun_prop) hmap
  obtain ⟨_, hder⟩ := h ℂ Ω (fun p => f (s + p.2)) ho hs hdiff
  let u := fun r : ℂ => ∫ a in (0 : ℝ)..1, (r - s) * f (s + (a : ℂ) * (r - s))
  refine ⟨u, by simp [u], ?_⟩
  intro r hr
  have hmem : ((0 : ℂ), r - s) ∈ Ω := by
    simpa [Ω, Metric.mem_ball, dist_eq_norm] using hr
  have H := hder _ hmem
  have hshift := (hasDerivAt_id r).sub_const s
  simpa [u, Function.comp_def] using H.comp r hshift

theorem S_4_3_pregeodesic_clock_v1 (hPrim : T_holo_star_primitive) : T_4_3_pregeodesic_clock := by
  intro g c s hg hd hc hv hp
  classical
  obtain ⟨i, hi⟩ : ∃ i : Index, deriv c s i ≠ 0 := by
    by_contra! h
    exact hv (funext h)
  let A := fun r => deriv (deriv c) r + christoffelAction g (c r) (deriv c r) (deriv c r)
  have hV := GenericAnalyticGeodesic.analyticAt_vectorField (fun _ : ℂ => g)
    ((0 : ℂ), (c s, deriv c s)) (fun a b => by
      exact AnalyticAt.comp (g := fun x => g x a b) (f := fun z : ℂ × Point => z.2)
        (x := ((0 : ℂ), c s)) (hg a b) analyticAt_snd) hd
  have hP : AnalyticAt ℂ (fun r => ((0 : ℂ), (c r, deriv c r))) s :=
    analyticAt_const.prod (hc.prod hc.deriv)
  have hvcomp := AnalyticAt.comp
    (g := GenericAnalyticGeodesic.vectorField (fun _ : ℂ => g))
    (f := fun r : ℂ => ((0 : ℂ), (c r, deriv c r))) (x := s) hV hP
  have hneg : AnalyticAt ℂ (fun r => -christoffelAction g (c r) (deriv c r) (deriv c r)) s :=
    AnalyticAt.comp (g := fun q : Point × Point => q.2)
      (f := fun r : ℂ => GenericAnalyticGeodesic.vectorField (fun _ : ℂ => g)
        ((0 : ℂ), (c r, deriv c r))) (x := s) analyticAt_snd hvcomp
  have hA : AnalyticAt ℂ A s := by
    simpa [A] using hc.deriv.deriv.fun_sub hneg
  let e : Point →L[ℂ] ℂ := ContinuousLinearMap.proj i
  have hn : AnalyticAt ℂ (fun r => A r i) s := (e.analyticAt _).comp hA
  have hden : AnalyticAt ℂ (fun r => deriv c r i) s := (e.analyticAt _).comp hc.deriv
  let k := fun r => A r i / deriv c r i
  have hk : AnalyticAt ℂ k s := hn.div hden hi
  have heq : ∀ᶠ r in 𝓝 s, A r = k r • deriv c r := by
    filter_upwards [hp, hden.continuousAt.eventually_ne hi] with r hr hri
    obtain ⟨a, ha⟩ := hr
    change A r = a • deriv c r at ha
    have hai := congrFun ha i
    change A r i = a * deriv c r i at hai
    have hka : k r = a := (div_eq_iff hri).mpr hai
    rwa [hka]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hk.eventually_analyticAt
  have hkd : DifferentiableOn ℂ k (ball s ε) :=
    fun r hr => (hball hr).differentiableAt.differentiableWithinAt
  obtain ⟨u, hus, hu⟩ := clock_primitive hPrim k s ε hkd
  let v := fun r => Complex.exp (u r)
  have hvd (r) (hr : r ∈ ball s ε) : HasDerivAt v (Complex.exp (u r) * k r) r :=
    (hu r hr).cexp
  have hvon : DifferentiableOn ℂ v (ball s ε) :=
    fun r hr => (hvd r hr).differentiableAt.differentiableWithinAt
  obtain ⟨τ, hτs, hτ⟩ := clock_primitive hPrim v s ε hvon
  have hτon : DifferentiableOn ℂ τ (ball s ε) :=
    fun r hr => (hτ r hr).differentiableAt.differentiableWithinAt
  have hτa : AnalyticAt ℂ τ s := hτon.analyticAt (ball_mem_nhds _ hε)
  have hone : deriv τ s = 1 := by simpa [v, hus] using (hτ s (mem_ball_self hε)).deriv
  have hnz : deriv τ s ≠ 0 := by simp [hone]
  let σ := hτa.hasStrictDerivAt.localInverse τ _ s hnz
  have hσa : AnalyticAt ℂ σ 0 := hτs ▸ hτa.analyticAt_localInverse hnz
  have hl : ∀ᶠ r in 𝓝 s, σ (τ r) = r := hτa.hasStrictDerivAt.eventually_left_inverse hnz
  have hr : ∀ᶠ t in 𝓝 (0 : ℂ), τ (σ t) = t :=
    hτs ▸ hτa.hasStrictDerivAt.eventually_right_inverse hnz
  have hσ0 : σ 0 = s := hτs ▸ hl.self_of_nhds
  refine ⟨k, τ, σ, hk, hτa, hσa, hτs, hone, hσ0, ?_, hr⟩
  filter_upwards [hl, heq, ball_mem_nhds s hε] with r hlr her hbr
  have hvloc : deriv τ =ᶠ[𝓝 r] v := by
    filter_upwards [isOpen_ball.mem_nhds hbr] with x hx
    exact (hτ x hx).deriv
  have htval := hvloc.self_of_nhds
  refine ⟨hlr, ?_, ?_, her⟩
  · rw [htval]
    exact Complex.exp_ne_zero _
  · rw [htval, mul_comm]
    exact (hvd r hbr).congr_of_eventuallyEq hvloc

end ProjectiveTwistorEinsteinGerms.Cards
