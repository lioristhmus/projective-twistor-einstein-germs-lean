module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_compact_exact_quotient_pairwise_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_compact_pairwise_separated_open_germ_v1

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open Set Topology

theorem S_h_4c2d_compact_exact_quotient_pairwise_v1_v1
    (hShrink : T_h_4c2d_compact_pairwise_separated_open_germ_v1) :
    T_h_4c2d_compact_exact_quotient_pairwise_v1 := by
  intro ι A _ _ P _ _ r K π hK hπ hq hInj hSep
  have hChart (i : ι) : IsOpenEmbedding (h4c2dGermQuotientChartV1 r i) := by
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap
      (continuous_quotient_mk'.comp continuous_sigmaMk) ?_ (hq.comp isOpenMap_sigmaMk)
    intro x y e
    exact hInj i x y (Quotient.exact e)
  apply hShrink K hK
  · intro w _
    obtain ⟨⟨i,x⟩,rfl⟩ := Quotient.mk_surjective w
    let e := (hChart i).isEmbedding.toHomeomorph
    exact ⟨range (h4c2dGermQuotientChartV1 r i), (hChart i).isOpenMap.isOpen_range,
      ⟨x,rfl⟩, e.symm.isEmbedding.t2Space⟩
  · intro x hx y hy hxy
    by_cases h : π x = π y
    · exact hSep x hx y hy hxy h
    · obtain ⟨U,V,hU,hV,hx',hy',hUV⟩ := t2_separation h
      exact ⟨π ⁻¹' U,π ⁻¹' V,hU.preimage hπ,hV.preimage hπ,hx',hy',hUV.preimage π⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
