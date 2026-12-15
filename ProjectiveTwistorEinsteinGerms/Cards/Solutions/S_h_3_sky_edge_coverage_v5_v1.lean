module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_sky_edge_coverage_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_incident_quantized_edge_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set Metric Filter
open scoped Matrix Topology BigOperators

theorem S_h_3_sky_edge_coverage_v5_v1
    (incident : T_h_3_incident_quantized_edge_v5) : T_h_3_sky_edge_coverage_v5 := by
  classical
  intro D ι β _ _ _ O back D₀ P N ref U M index angle core move edge lift lower send rev
    old loc geom sites fixed pair
  let I := Σ a b, ↥(pair a b)
  let i : I → β := fun e => index e.1
  let k : I → β := fun e => index e.2.1
  let pt : I → (D × MPt) × H3ModQ := fun e => e.2.2.val
  have here (e : I) : pt e ∈ core e.1 := e.2.2.property.1
  have second (e : I) : ∃ q : H3ModQ, ((pt e).1,q) ∈ core e.2.1 ∧
      P1P1Same (angle e.1).1 (angle e.1).2 ((pt e).2 0,(pt e).2 1)
        (angle e.2.1).1 (angle e.2.1).2 (q 0,q 1) := e.2.2.property.2
  choose q m using second
  have fst (e : I) := fixed _ _ (here e)
  have snd (e : I) := fixed _ _ (m e).1
  have point (e : I) : P1P1Same ((O (pt e).1.1).modPatch (ref (i e))).1
      ((O (pt e).1.1).modPatch (ref (i e))).2 ((pt e).2 0,(pt e).2 1)
      ((O (pt e).1.1).modPatch (ref (k e))).1 ((O (pt e).1.1).modPatch (ref (k e))).2
      (q e 0,q e 1) := by
    have h₁ : (O (pt e).1.1).modPatch (ref (i e)) = angle e.1 := (fst e).2
    have h₂ : (O (pt e).1.1).modPatch (ref (k e)) = angle e.2.1 := (snd e).2
    rw [h₁,h₂]
    exact (m e).2
  let one (e : I) := incident O back D₀ P (ref (i e)) (ref (k e)) (N (i e)) (N (k e))
    (U (i e)) (U (k e)) (pt e).1 (pt e).2 (q e)
    old loc (geom _ _) (sites _) (sites _) (fst e).1 (snd e).1 (point e)
  choose W V Z zs ts zt tt good using one
  refine ⟨I,i,k,W,V,Z,zs,ts,zt,tt,?_,fun e => (good e).2.1,
    fun e => (good e).2.2.1,fun e => (good e).2.2.2⟩
  intro a b x hx
  let e : I := ⟨a,b,x,hx⟩
  exact ⟨e,rfl,rfl,(good e).1⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
