module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_plaque_analytic_continuation
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

theorem S_4_3_plaque_analytic_continuation_v1 : T_4_3_plaque_analytic_continuation := by
  intro y₀ f h ha hg
  obtain ⟨d,hd,hall⟩ := Metric.eventually_nhds_iff.mp
    (ha.and ((continuous_fst.continuousAt (x := (y₀,(0 : ℂ)))).tendsto.eventually hg))
  refine ⟨d,hd,?_⟩
  intro y hy
  let D := Metric.ball (0 : ℂ) d
  have near (t : ℂ) (ht : t ∈ D) := @hall (y,t) (by
    rw [Prod.dist_eq]
    exact max_lt hy ht)
  have hzero : (0 : ℂ) ∈ D := Metric.mem_ball_self hd
  have hf : AnalyticOnNhd ℂ (f y) D := fun t ht => (near t ht).1.1
  have hh : AnalyticOnNhd ℂ (h y) D := fun t ht => (near t ht).1.2
  have eq := hf.eqOn_of_preconnected_of_eventuallyEq hh
    (convex_ball (0 : ℂ) d).isPreconnected hzero (near 0 hzero).2
  intro t ht
  have he : f y =ᶠ[𝓝 t] h y :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds ht) (fun _ hv => eq hv)
  exact ⟨eq ht,he.deriv_eq⟩

end ProjectiveTwistorEinsteinGerms.Cards

