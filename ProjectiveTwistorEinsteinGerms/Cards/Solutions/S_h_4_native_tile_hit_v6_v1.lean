module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_native_tile_hit_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4_native_module_hit_v6

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators Matrix Classical

theorem S_h_4_native_tile_hit_v6_v1
    (hit : T_h_4_native_module_hit_v6) :
    T_h_4_native_tile_hit_v6 := by
  intro D ι κ β E _ _ _ O Z f h p H R G μ Y W ha hc he hd h₂ hj std sh
    l m a b e q A B Δ P M N S U χ J Q K hl hm ml mm li mi la ma el er edge live mem xq ql qm sq bΔ mp fa fb ya yb
  unfold H3OriginAtlasV6.edge at edge
  unfold H3OriginAtlasV6.liveEdge at live
  dsimp only at edge live
  rw [el,er,← li,← mi,← la,← ma] at edge live
  obtain ⟨_,_,oT,oV,_,sp,pz,pt,pu,pv,_,_,_,_,_,_,step,_⟩ := edge
  obtain ⟨_,_,symbol,prin,maps,_,_,_,law⟩ := step μ mem
  obtain ⟨sa,sb,ax⟩ := live
  obtain ⟨go,axis⟩ := ax _ mem
  let t := H.tile e
  refine hit O Z f h p l m Δ P M N S U hl hm sq μ t.T t.S t.z t.t t.u t.v
    (t.send μ) J bΔ ml mm oT oV pz pt pu pv sa sb prin (fun _ y => (symbol _ y).1)
    (fun _ y => (go _ y).2) axis ?_ ha hc he hd h₂ (hj _ _) std (sh _ _) q A B
    ql (sp xq) (maps xq) qm mp fa fb ya yb
  intro X V r s ox xt ov vs hr rz rt hs su sv c d
  exact (law X V r r s s ox xt ov vs hr rz hr rt hs su hs sv c d).1

end ProjectiveTwistorEinsteinGerms.Cards
end
