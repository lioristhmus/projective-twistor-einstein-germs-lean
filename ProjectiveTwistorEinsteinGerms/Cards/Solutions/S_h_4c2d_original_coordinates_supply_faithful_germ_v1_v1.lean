module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_original_coordinates_supply_faithful_germ_v1

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Topology

theorem S_h_4c2d_original_coordinates_supply_faithful_germ_v1_v1 :
    T_h_4c2d_original_coordinates_supply_faithful_germ_v1 := by
  intro ι Z A _ _ _ r K chart cap coord hChart hCap hEq hKeep
  let e (i : ι) : ↥(cap i) → Z := Subtype.val ∘ (coord i).symm
  refine ⟨⟨cap,hCap,e,fun i => (hChart i).isOpenEmbedding_subtypeVal.comp
    (coord i).symm.isOpenEmbedding,?_,?_⟩⟩
  · intro i j x y
    simpa only [e,Function.comp_apply,Homeomorph.apply_symm_apply] using
      hEq i j ((coord i).symm x) ((coord j).symm y)
  · intro w hw
    obtain ⟨i,y,hy⟩ := hKeep w hw
    exact ⟨i,coord i y,hy⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
