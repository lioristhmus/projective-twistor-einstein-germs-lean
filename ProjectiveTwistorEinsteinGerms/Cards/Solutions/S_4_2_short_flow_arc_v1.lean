module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_short_flow_arc
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Tactic.Linarith

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields WithLp Metric Topology Filter Set

theorem S_4_2_short_flow_arc_v1 : T_4_2_short_flow_arc := by
  intro g F γ ρ₀ R K T r hf P Q step
  obtain ⟨x,k,D,s,t,hx,hk,hconn,hs,ht,shape,hP,hQ⟩ := step
  obtain ⟨_,_,_,_,_,_,flow,_,_,aj,_,conserve,_⟩ := hf
  let f := γ x k
  let E : Set ℂ := {u | ‖u‖ < T ∧ ‖(toLp 2 (f u) : EuclideanSpace ℂ Index)‖ < r ∧ deriv f u ≠ 0}
  have ode := (flow.2 x k hx hk).2.2
  have hol (u : ℂ) (hu : ‖u‖ < T) : AnalyticAt ℂ f u := by
    have args : AnalyticAt ℂ (fun z : ℂ => (x,k,z)) u := analyticAt_const.prod
      (analyticAt_const.prod analyticAt_id)
    exact (aj _ (show (x,k,u) ∈ flowDom R K T from ⟨hx,hk,hu⟩)).comp (f := fun z : ℂ => (x,k,z)) args
  have openE : IsOpen E := by
    apply isOpen_iff_mem_nhds.mpr
    intro u hu
    exact (continuous_norm.continuousAt.eventually_lt continuousAt_const hu.1).and
      ((((PiLp.continuous_toLp 2 _).continuousAt.comp (hol u hu.1).continuousAt).norm.eventually_lt
        continuousAt_const hu.2.1).and ((ode u hu.1).continuousAt.eventually_ne hu.2.2))
  have incl : D ⊆ E := fun u hu => ⟨(shape u hu).1,(shape u hu).2.1,(shape u hu).2.2.1⟩
  let V := connectedComponentIn E s
  have sub : D ⊆ V := hconn.subset_connectedComponentIn hs incl
  have ortho := (conserve x k s hx hk (shape s hs).1).2.symm.trans (shape s hs).2.2.2.1
  refine ⟨V,f,s,t,openE.connectedComponentIn,isPreconnected_connectedComponentIn,sub hs,sub ht,?_,hP,hQ⟩
  intro u hu
  have he := connectedComponentIn_subset E s hu
  refine ⟨hol u he.1,he.2.1,he.2.2,((conserve x k u hx hk he.1).2).trans ortho,0,?_⟩
  rw [(ode u he.1).deriv]
  simp [f]
end ProjectiveTwistorEinsteinGerms.Cards
