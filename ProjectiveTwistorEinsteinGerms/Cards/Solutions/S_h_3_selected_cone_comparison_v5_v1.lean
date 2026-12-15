module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_selected_cone_comparison_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_fixed_algebroid_descent_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_cone_framing_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 8000
namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Filter Metric
open scoped Topology Matrix

theorem S_h_3_selected_cone_comparison_v5_v1
    (descent : T_h_3_fixed_algebroid_descent_v5)
    (frame : T_h_3_relative_cone_framing_v5) :
    T_h_3_selected_cone_comparison_v5 := by
  classical
  intro D ι α I _ _ _ _ O ref lift lower back g i k Ω Vs Vt zs ts zt tt Φ ΦInv χInv scale K
    send rev move value regular Old Tile Good hK hOld h left right
  obtain ⟨δ,pos,cov⟩ := descent D ι α I O ref lift lower back g i k Ω Vs Vt zs ts zt tt
    Φ ΦInv χInv scale K hK hOld h
  choose keep atlas hsel using cov
  refine ⟨δ,keep,atlas,pos,hsel,?_⟩
  intro β _ S lab Z V r t anchor g₁ g₂ u v ψ F G υ P X Y σ m x y edge patch
    τ U W p read a T semi inv glue localHom carries J hpatch hg hh hcover hc hσ hm hJ hx hy hj hf hp
  have hprincipal : ∀ s ∈ S, ∀ i j, ∀ z ∈ U i ∩ U j,
      read i z (τ s i j opModGen0) = J s i j z := by
    intro s hs i j z hz
    obtain ⟨⟨q,hq,eq⟩,hw,hp'⟩ := hpatch i j z hz
    have hgood : Good (edge i j) q.1 (patch i j) := eq.symm ▸ (hsel (edge i j)).1 q hq
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hmap,_⟩ := hgood
    obtain ⟨_,_,_,_,_,_,pr,_⟩ := hmap s (hw hs)
    exact pr _ hp'
  refine ⟨hprincipal,?_⟩
  apply frame S lab Z V r t anchor g₁ g₂ u v ψ F G τ υ P X Y σ m x y
    hg hh hcover hc hσ hm hJ hx hy hj hf
  intro s hs i j z hz
  obtain ⟨oA,cA,aV,pA,oB,bV,pB,d,e,f,l,φ,R,hd,he,hf',hl,sl,sr,rl,
    van,vun,aF,aυ,hυ,sm,transition,mul,trans'⟩ := hp s hs i j z hz
  refine ⟨oA,cA,aV,pA,oB,bV,pB,d,e,f,l,φ,R,hd,he,hf',hl,sl,sr,rl,
    van,vun,aF,aυ,hυ,sm,?_,mul,trans'⟩
  exact (congrArg (· * u s i z) (hprincipal s hs i j z hz)).trans transition

end ProjectiveTwistorEinsteinGerms.Cards
end
