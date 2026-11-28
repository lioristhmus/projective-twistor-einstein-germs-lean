module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_launch_germ
import Mathlib.Tactic.Linarith

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Topology WithLp Metric

theorem S_4_2_short_launch_germ_v1 : T_4_2_short_launch_germ := by
  intro g F γ ρ₀ R K T r hf hr x k hx hk hn hnull
  let f := γ x k
  have hxR := ((pi_norm_le_iff_of_nonneg (norm_nonneg
    (toLp 2 x : EuclideanSpace ℂ Index))).2 (PiLp.norm_apply_le (toLp 2 x :
    EuclideanSpace ℂ Index))).trans_lt (hx.trans_le hr)
  obtain ⟨hR,hRT,_,_,_,_,flow,_,_,analytic,_,conserve,_⟩ := hf
  have hT : 0 < T := by linarith
  have zero : ‖(0 : ℂ)‖ < T := by simpa using hT
  obtain ⟨f0,v0,ode⟩ := flow.2 x k hxR hk
  change f 0 = x at f0
  change deriv f 0 = k at v0
  have args : DifferentiableAt ℂ (fun u : ℂ => (x,k,u)) 0 :=
    (differentiableAt_const _).prodMk ((differentiableAt_const _).prodMk differentiableAt_id)
  have af := (analytic _ (show (x,k,(0:ℂ)) ∈ flowDom R K T from ⟨hxR,hk,zero⟩)).differentiableAt.comp 0 args
  have cf : ContinuousAt f 0 := af.continuousAt
  have cv : ContinuousAt (deriv f) 0 := (ode 0 zero).continuousAt
  have spatial := ((PiLp.continuous_toLp 2 _).continuousAt.comp cf).norm.eventually_lt
    continuousAt_const (show ‖(toLp 2 (f 0) : EuclideanSpace ℂ Index)‖ < r by rwa [f0])
  have speed := cv.norm.eventually_lt continuousAt_const (show ‖deriv f 0‖ < K by rwa [v0])
  have nonzero := cv.eventually_ne (show deriv f 0 ≠ 0 by rwa [v0])
  obtain ⟨ε,hε,hkeep⟩ := Metric.mem_nhds_iff.mp ((spatial.and speed).and nonzero)
  let b := min ε (T/3)
  have hb : 0 < b := lt_min hε (by linarith)
  filter_upwards [ball_mem_nhds (0:ℂ) hb] with t ht
  intro P Q hp hq
  refine ⟨x,k,ball 0 b,0,t,hxR,hk,(convex_ball (0:ℂ) b).isPreconnected,mem_ball_self hb,ht,?_,?_,hq⟩
  · intro u hu
    have bound := mem_ball_zero_iff.mp hu
    have hbu : ‖u‖ < T/3 := bound.trans_le (min_le_right ..)
    have h := hkeep (ball_subset_ball (min_le_left ε (T/3)) hu)
    refine ⟨by linarith,h.1.1,h.2,((conserve x k u hxR hk (by linarith)).2).trans hnull,1,?_,?_⟩
    · simpa using h.1.2
    · intro v hv
      have hbv := (mem_ball_zero_iff.mp hv).trans_le (min_le_right ε (T/3))
      simpa using (show ‖v-u‖ < T by linarith [norm_sub_le v u])
  · change shortRep P (f 0) (deriv f 0)
    rwa [f0,v0]
end ProjectiveTwistorEinsteinGerms.Cards
