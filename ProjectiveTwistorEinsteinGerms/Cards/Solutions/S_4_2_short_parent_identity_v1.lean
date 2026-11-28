module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_parent_identity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Tactic.Linarith

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Metric Set Filter Topology WithLp

theorem S_4_2_short_parent_identity_v1 : T_4_2_short_parent_identity := by
  intro g F γ ρ₀ R K T hf δ r p x k y l θ η hx hk hy hl
  dsimp only
  intro hdθ hdη hθ hη hne hsub
  let U := ball (0 : ℂ) δ
  let f := γ x k
  let h := γ y l
  have hT : 0 < T := by linarith [hf.1,hf.2.1]
  obtain ⟨_,_,_,_,_,_,flow,_,_,analytic,_,vel,_⟩ := hf
  have analyticGraph (a b : Point) (ζ : ℂ → ℂ) (ha : ‖a‖ < R) (hb : ‖b‖ < K)
      (hd : DifferentiableOn ℂ ζ U) (ht : ∀ u ∈ U, ‖ζ u‖ < T/2) :
      AnalyticOnNhd ℂ (fun u => γ a b (ζ u)) U := by
    apply DifferentiableOn.analyticOnNhd _ isOpen_ball
    intro u hu
    have dz := (hd u hu).differentiableAt (isOpen_ball.mem_nhds hu)
    have hq : (a,b,ζ u) ∈ flowDom R K T := ⟨ha,hb,by linarith [ht u hu]⟩
    have args : DifferentiableAt ℂ (fun t => (a,b,ζ t)) u :=
      (differentiableAt_const a).prodMk ((differentiableAt_const b).prodMk dz)
    exact ((analytic _ hq).differentiableAt.comp u args).differentiableWithinAt
  have a₁ := analyticGraph x k θ hx hk hdθ (fun u hu => (hθ u hu).1)
  have a₂ := analyticGraph y l η hy hl hdη (fun u hu => (hη u hu).1)
  obtain ⟨P,u₀,hu₀,hrep⟩ := hne
  apply a₁.eqOn_of_preconnected_of_eventuallyEq a₂ (convex_ball (0:ℂ) δ).isPreconnected hu₀
  obtain ⟨q,_,hpos,hspeed⟩ := hrep
  have hb := q.property.1
  have hn := q.property.2.1
  have hnull := q.property.2.2
  rw [hpos] at hb
  rw [hspeed] at hn
  rw [hpos,hspeed] at hnull
  have ht₀ : ‖θ u₀‖ < T := by linarith [(hθ _ hu₀).1]
  have hg₀ : metricPair (g x) k k = 0 := (vel _ _ _ hx hk ht₀).2.symm.trans hnull
  have hc : ContinuousAt (fun u => (toLp 2 (f (θ u)) : EuclideanSpace ℂ Index)) u₀ :=
    (PiLp.continuous_toLp 2 _).continuousAt.comp (a₁ u₀ hu₀).continuousAt
  have hv : ContinuousAt (fun u => deriv f (θ u)) u₀ :=
    ((flow.2 x k hx hk).2.2 _ ht₀).continuousAt.comp
      ((hdθ u₀ hu₀).differentiableAt (isOpen_ball.mem_nhds hu₀)).continuousAt
  filter_upwards [isOpen_ball.mem_nhds hu₀,hc.norm.eventually_lt continuousAt_const hb,
    hv.eventually_ne hn] with u hu hb' hn'
  have hnull' := ((vel x k (θ u) hx hk (by linarith [(hθ u hu).1])).2).trans hg₀
  let q' : ShortNullCone g r := ⟨(f (θ u),deriv f (θ u)),hb',hn',hnull'⟩
  have hP : Quotient.mk (shortLineSetoid g r) q' ∈ shortGraphPlaque g r δ f θ :=
    ⟨u,hu,q',rfl,rfl,rfl⟩
  obtain ⟨v,hvU,v',he,hx',_⟩ := hsub hP
  have hbase : f (θ u) = h (η v) := (Quotient.exact he).1.symm.trans hx'
  have huv : u = v := (hθ u hu).2.symm.trans ((congrArg (fun a : Point => a p) hbase).trans (hη v hvU).2)
  simpa only [←huv] using hbase
end ProjectiveTwistorEinsteinGerms.Cards
