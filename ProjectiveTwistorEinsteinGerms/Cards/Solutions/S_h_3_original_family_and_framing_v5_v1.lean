module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_original_family_and_framing_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_complete_relative_module_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_relative_root_symbol_v5
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_selected_cone_comparison_v5

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8000

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology BigOperators Matrix

theorem S_h_3_original_family_and_framing_v5_v1
    (original : T_h_3_complete_relative_module_v5)
    (symbols : T_h_3_relative_root_symbol_v5)
    (selected : T_h_3_selected_cone_comparison_v5) :
    T_h_3_original_family_and_framing_v5 := by
  classical
  intro P src pick unit ret Extension Descent
  have old := @original P src (@unit) ret
  refine ⟨old.1, @old.2.1, ?_, @old.2.2.2⟩
  intro D ι _ _ _ seed init admissible
  obtain ⟨Q,geom,cl,orig⟩ := old.2.2.1 seed init admissible
  refine ⟨Q,geom,cl,?_,orig⟩
  intro α _ H raw O R ref X K same hH square move root edge parents fields
  obtain ⟨δ,pos,S,Ω,V,g,local₀,cover,hg,hs,change⟩ :=
    symbols D ι α O R ref X K parents fields
  let β := Σ a, ↥(S a)
  refine ⟨δ,pos,S,Ω,V,g,local₀,cover,hg,hs,change,?_,?_⟩
  · intro i p hp
    have hmem := hH i.1 p ((local₀ i).2.2.2.2 hp)
    dsimp only [same,O]
    rw [Set.indicator_of_mem hmem]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro I _ lift lower back i k E Vs Vt zs ts zt tt Φ ΦInv χInv scale K' ref'
    send rev move' value regular Old Tile Good hK hOld h
  refine selected D ι β I O ref' lift lower back g i k E Vs Vt zs ts zt tt Φ
    ΦInv χInv scale K' hK hOld ?_
  intro e
  obtain ⟨o,c,V',A,B,p₁,p₂,p₃,p₄,hΦ,hI,hχ,hχi,hlam,hsub,hmap,hedge,
    hp,hop,op,opi,pair,fwd,inv⟩ := h e
  obtain ⟨j,rule⟩ := hs (i e) (k e) ((E e) ×ˢ (Vt e)) hsub hmap hedge hχ
  refine ⟨o,c,V',A,B,p₁,p₂,p₃,p₄,hΦ,hI,hχ,hχi,hlam,j,?_,hop,op,opi,pair,fwd,inv⟩
  intro μ hμ q hq
  obtain ⟨dom,bck,nz⟩ := hp μ hμ q hq
  obtain ⟨nn,sq,_⟩ := rule (μ,q) ⟨hμ,hq⟩
  exact ⟨dom,bck,nz,nn,sq⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
