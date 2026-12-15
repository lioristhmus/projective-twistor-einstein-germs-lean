module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_compact_pairwise_separated_open_germ_v1

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Topology

theorem S_h_4c2d_compact_pairwise_separated_open_germ_v1_v1 :
    T_h_4c2d_compact_pairwise_separated_open_germ_v1 := by
  classical
  intro X _ K hK hLoc hSep
  let sep (x y : X) : Prop :=
    ∃ U V : Set X, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ Disjoint U V
  let Good : Set (X × X) := {p | ∃ U V : Set X,
    IsOpen U ∧ IsOpen V ∧ p.1 ∈ U ∧ p.2 ∈ V ∧
      ∀ x ∈ U, ∀ y ∈ V, x ≠ y → sep x y}
  have hGood : IsOpen Good := by
    apply isOpen_iff_mem_nhds.mpr
    rintro p ⟨U,V,hu,hv,hp,hq,hAll⟩
    exact Filter.mem_of_superset ((hu.prod hv).mem_nhds ⟨hp,hq⟩)
      (fun _ h => ⟨U,V,hu,hv,h.1,h.2,hAll⟩)
  have hKGood : K ×ˢ K ⊆ Good := by
    rintro ⟨x,y⟩ h
    by_cases hxy : x = y
    · subst y
      obtain ⟨U,hU,hx,hT₂⟩ := hLoc x h.1
      refine ⟨U,U,hU,hU,hx,hx,?_⟩
      intro a ha b hb hab
      let : T2Space ↥U := hT₂
      have hab' : (⟨a,ha⟩ : ↥U) ≠ ⟨b,hb⟩ := fun e => hab (congrArg Subtype.val e)
      obtain ⟨A,B,hoA,hoB,haA,hbB,hAB⟩ := t2_separation hab'
      have ho := hU.isOpenEmbedding_subtypeVal.isOpenMap
      exact ⟨Subtype.val '' A,Subtype.val '' B,ho A hoA,ho B hoB,
        ⟨⟨a,ha⟩,haA,rfl⟩,⟨⟨b,hb⟩,hbB,rfl⟩,
        Set.disjoint_image_of_injective Subtype.val_injective hAB⟩
    · obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := hSep x h.1 y h.2 hxy
      exact ⟨U,V,hu,hv,hx,hy,fun _ ha _ hb _ => ⟨U,V,hu,hv,ha,hb,hd⟩⟩
  obtain ⟨U,V,hU,hV,hKU,hKV,hRect⟩ := generalized_tube_lemma hK hK hGood hKGood
  refine ⟨U ∩ V,hU.inter hV,fun _ hx => ⟨hKU hx,hKV hx⟩,?_⟩
  constructor
  intro a b hab
  have hneq : a.val ≠ b.val := fun e => hab (Subtype.ext e)
  obtain ⟨A,B,hoA,hoB,ha,hb,hAB⟩ := hRect
    (show (a.val,b.val) ∈ U ×ˢ V from ⟨a.property.1,b.property.2⟩)
  obtain ⟨L,M,hL,hM,haL,hbM,hLM⟩ := hAB a.val ha b.val hb hneq
  exact ⟨Subtype.val ⁻¹' L,Subtype.val ⁻¹' M,
    hL.preimage continuous_subtype_val,hM.preimage continuous_subtype_val,
    haL,hbM,hLM.preimage Subtype.val⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
