module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_traced_optical_fan_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_actual_ray_components_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_marked_optical_coupling_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

set_option maxHeartbeats 6200000
set_option maxRecDepth 7000

theorem S_8_1_traced_optical_fan_v6_v1
    (ray : T_2_4_actual_ray_components_v5)
    (read : T_8_1_marked_optical_coupling_v6) :
    T_8_1_traced_optical_fan_v6 := by
  intro P src evaluated finiteRead reads root lift focused k ι _ Ω L S hS K hK hne hsub
  obtain ⟨a,g,r,C,R,ha,h⟩ := ray P src S hS K hK hne hsub
  have hcl := h.2.2.2.1
  refine ⟨a,g,r,C,R,ha,h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1,h.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.1,h.2.2.2.2.2.2.2.2.2.2.2.2.2.1,?_⟩
  intro req B T
  have ans := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2 req
  have sub : B.nearby ⊆ a.base := ans.2.1
  have hT := ans.2.2.1
  have form := ans.2.2.2.1
  have mat := ans.2.2.2.2.1
  refine ⟨ans.1,sub,hT,form,mat,ans.2.2.2.2.2.1,ans.2.2.2.2.2.2.1,?_⟩
  intro A _ κ _ U E ho hu hE same hα hβ idx targets fam
  refine ⟨?_,ans.2.2.2.2.2.2.2 U E ho hu hE same hα hβ⟩
  have subΩ : U ⊆ Ω := hu.trans (sub.trans (subset_closure.trans hcl))
  refine @read K5Chart (Option A) _ _ idx fam k U L T targets
    ⟨ho,hT.2.1.mono hu,fun q hq => hT.2.2.1 q (hu hq),fun q hq => hT.2.2.2 q (hu hq)⟩
    ?_ (fun p hp => form p (hu hp)) ?_ ?_
  · rintro (_|e)
    · exact ⟨ho,hS.2.1.mono subΩ,fun q hq => hS.2.2.1 q (subΩ hq),fun q hq => hS.2.2.2 q (subΩ hq)⟩
    · exact hE e
  · rintro (_|e)
    · exact hα
    · exact hβ e
  · rintro w q hq
    obtain ⟨t,hs,ht,ep,em⟩ := (mat q (hu hq)).2
    cases w with
    | none => exact Or.inr ⟨t,g q,ht,hs,ep.symm,em.symm⟩
    | some e =>
      obtain ⟨d,hd,dp,dm⟩ := same e q hq
      exact Or.inr ⟨t,d,ht,hd,ep.symm.trans dp.symm,em.symm.trans dm.symm⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
