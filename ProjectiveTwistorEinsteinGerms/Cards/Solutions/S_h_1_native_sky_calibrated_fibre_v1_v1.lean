module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_6_calibrated_affine_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_native_sky_calibrated_fibre_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_native_sky_incidence_from_local_agreement_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_calibrated_incidence_germ_extension_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set Metric
open scoped Topology BigOperators Matrix Classical

private lemma h4c1_atlas_in_overlap {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p : ι × P9Pt} {i j : ι} (hi : AtlasInChart O p i) (hj : AtlasInChart O p j) :
    atlasCoord phi p i ∈ O i j ∧ phi i j (atlasCoord phi p i) = atlasCoord phi p j := by
  have h1 := hAt.2.2.2.2.1 p.1 i hi
  have h2 := hAt.2.2.2.2.2.1 p.1 i p.2 hi
  have hc := hAt.2.2.2.2.2.2.1 i p.1 j (atlasCoord phi p i) h1 (by dsimp only [atlasCoord]; rw [h2]; exact hj)
  exact ⟨hc.1, by dsimp only [atlasCoord] at hc ⊢; rw [h2] at hc; exact hc.2.symm⟩

private lemma h4c1_atlas_same_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {phi : ι → ι → P9Pt → P9Pt} (hAt : IsHoloAtlas 5 U O phi)
    {p q r : ι × P9Pt} (h1 : AtlasSame O phi p q) (h2 : AtlasSame O phi q r) :
    AtlasSame O phi p r := by
  have hc := hAt.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (by rw [h1.2]; exact h2.1)
  exact ⟨hc.1, by rw [← hc.2, h1.2, h2.2]⟩
set_option maxHeartbeats 1000000 in
theorem S_h_1_native_sky_calibrated_fibre_v1_v1
    (hSky : T_h_1_native_sky_incidence_from_local_agreement_v1)
    (hGerm : T_h_1_calibrated_incidence_germ_extension_v1) :
    T_h_1_native_sky_calibrated_fibre_v1 := by
  intro Λ C D R Q₀ V O Q A W r Y K hC hR hQ₀ hO hU hOrig hA hV hCo hTor hW hhol hY hdata
  have hK : IsCompact K := isCompact_closedBall _ _
  have hYmem : ∀ᶠ x in 𝓝 (0 : MPt), ∀ i q, q ∈ K → Y i x q ∈ C.U i := by
    let G := ⋂ i, interior {t : MPt × (ℂ × ℂ) | Y i t.1 t.2 ∈ C.U i}
    have ho : IsOpen G := isOpen_iInter_of_finite fun _ => isOpen_interior
    have hin : ({0} : Set MPt) ×ˢ K ⊆ G := by
      rintro ⟨x,q⟩ ⟨hx,hq⟩
      obtain rfl : x = 0 := hx
      refine mem_iInter.mpr fun i => ?_
      rw [mem_interior_iff_mem_nhds]
      have he := (hdata 0 (mem_of_mem_nhds hW)).2.1 i q hq
      have hm := hU i.2 i.1 q i he.1
      have hEq : atlasCoord C.phi (Q₀ 0 i.2 i.1 q) i = Y i 0 q := he.2
      rw [hEq] at hm
      exact (hY i q hq).preimage_mem_nhds ((hC.1.1.1 i).mem_nhds hm)
    obtain ⟨B,Z,hBo,_,hB,hZ,hsub⟩ := generalized_tube_lemma isCompact_singleton hK ho hin
    filter_upwards [hBo.mem_nhds (hB (mem_singleton 0))] with x hx
    intro i q hq
    have hg : (x,q) ∈ G := hsub ⟨hx,hZ hq⟩
    exact (interior_subset (mem_iInter.mp hg i) :
      (x,q) ∈ {t : MPt × (ℂ × ℂ) | Y i t.1 t.2 ∈ C.U i})
  have hcoord : ∀ᶠ x in 𝓝 (0 : MPt), ∀ a b q i, AtlasInChart O (Q x a b q) i →
      AtlasInChart C.O (C.Q x a b q) i ∧
        atlasCoord C.phi (Q x a b q) i = atlasCoord C.phi (C.Q x a b q) i := by
    filter_upwards [hW,hQ₀,hOrig,hYmem,hC.1.2.2.2] with x hx hQx hox hy hxsky
    intro a b q i hi
    obtain ⟨w,hw,he,hw'⟩ := (hdata x hx).2.2 a b q i hi
    have hEq := h4c1_atlas_same_trans hR (hox a b q) (h4c1_atlas_same_trans hR
      (hQx a b q i.2 i.1 w he) ((hdata x hx).2.1 i w hw))
    have heq : atlasCoord C.phi (C.Q x a b q) i = Y i x w := hEq.2
    refine ⟨?_,hw'.trans heq.symm⟩
    have hin : (C.Q x a b q).2 ∈ C.U (C.Q x a b q).1 :=
      (hC.1.1.2.1 _ _).2 (hxsky.1 a b q a b q ⟨.inl ⟨rfl,rfl⟩,.inl ⟨rfl,rfl⟩⟩).1
    rw [hO]
    exact ⟨⟨hEq.1,hin⟩,show atlasCoord C.phi (C.Q x a b q) i ∈ C.U i from by rw [heq]; exact hy i w hw⟩
  have hInc : IsSkyIncidence (fun _ => V) O C.phi C.alpha C.c Q := by
    apply hSky C (fun _ => V) O Q hC.1 hV hCo ⟨W,hW,hhol⟩
    filter_upwards [hW,hcoord] with x hx hc
    exact ⟨(hdata x hx).1,hc⟩
  refine ⟨hGerm C _ O Q A hC hInc hTor ?_,hcoord⟩
  filter_upwards [hcoord] with x hc
  intro a b q i hi
  exact ⟨(hc a b q i hi).1,(hc a b q i hi).2,fun j hj => hA i j _
    (h4c1_atlas_in_overlap hC.1.1 (hc a b q i hi).1 (hc a b q j hj).1).1⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
