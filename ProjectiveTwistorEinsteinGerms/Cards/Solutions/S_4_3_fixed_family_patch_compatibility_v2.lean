module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_fixed_family_patch_compatibility
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_cut_overlap
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_incidence_patch_center
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_distinct_plaque_centers

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

private theorem patch_match_symm {ι : Type} {n : ℕ} {U O φ} (h : @IsHoloAtlas ι n U O φ) {p q}
    (h₁ : AtlasSame O φ p q) : AtlasSame O φ q p := by
  obtain ⟨hp,he⟩ := h₁
  refine ⟨?_,?_⟩
  · rw [← he]
    exact h.2.2.2.2.1 p.1 q.1 hp
  · rw [← he]
    exact h.2.2.2.2.2.1 p.1 q.1 p.2 hp

private theorem patch_match_trans {ι : Type} {n : ℕ} {U O φ} (h : @IsHoloAtlas ι n U O φ) {p q r}
    (h₁ : AtlasSame O φ p q) (h₂ : AtlasSame O φ q r) : AtlasSame O φ p r := by
  obtain ⟨hp,he⟩ := h₁
  obtain ⟨hq,hf⟩ := h₂
  obtain ⟨hm,hcomp⟩ := h.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 hp (by rwa [he])
  exact ⟨hm,hcomp.symm.trans (by rwa [he])⟩

theorem S_4_3_fixed_family_patch_compatibility_v2 (hcut : T_4_3_incidence_cut_overlap)
    (hread : T_4_3_incidence_patch_center)
    (hapart : T_4_3_distinct_plaque_centers) : T_4_3_fixed_family_patch_compatibility := by
  intro Λ ι U O φ α c Q G H I Y T hobj g hrec κ U' O' φ' α' c' Q' G' H' I' Y' T' hobj'
    lab F γ ρ r K Tm hR hrρ hT hF hflow hg hbound hU hover B Rel hB hrel P P' z z' H₁ H₂ q q' y y'
  have first := hread ι κ g U O φ α Q U' O' φ' α' Q' F lab P z hF.1 H₁
  have second := hread ι κ g U O φ α Q U' O' φ' α' Q' F lab P' z' hF.1 H₂
  obtain ⟨sq,tq,v,pv,sv⟩ := first
  obtain ⟨sq',tq',v',pv',sv'⟩ := second
  obtain ⟨he,heq,_,hI,hin,hf,_⟩ := H₁
  obtain ⟨he',heq',_,hI',hin',hfb,_⟩ := H₂
  have ha := hobj.1.1.1
  have ha' := hobj'.1.1.1
  by_cases hsame : AtlasSame O φ q' q
  · apply hcut Λ ι U O φ α c Q G H I Y T hobj g hrec κ U' O' φ' lab F γ ρ r K Tm
      hR hrρ hT hF hflow hg
      hbound hU (fun k l u w hu hw => (hover k l u w hu hw).2)
      P.sourceSpin.1 P.sourceSpin.2 P'.sourceSpin.1 P'.sourceSpin.2 z z' P.sourceChart P'.sourceChart
      P.targetChart P'.targetChart P.box P'.box P.forward P'.forward P'.backward
      hsame hin hin' he he' heq heq' hI hI'
    · filter_upwards [hf] with t h
      obtain ⟨_,_,hd,_,hm,hp,_,hv,_⟩ := h
      exact ⟨hd,hm,hp,hv⟩
    · filter_upwards [hfb] with t h
      obtain ⟨_,_,_,hi,hm,hp,_,hv,_⟩ := h
      exact ⟨hi,hm,hp,hv⟩
  · have hs : ¬ AtlasSame O φ (P.sourceChart,y) (P'.sourceChart,y') := by
      intro h
      exact hsame (patch_match_symm ha (patch_match_trans ha sq (patch_match_trans ha h (patch_match_symm ha sq'))))
    have ht : ¬ AtlasSame O' φ' (P.targetChart,P.forward y) (P'.targetChart,P'.forward y') := by
      intro h
      have hQ := patch_match_trans ha' (patch_match_symm ha' tq) (patch_match_trans ha' h tq')
      have htarget := hobj'.1.1.2.2.2.self_of_nhds.2.1.1 _ _ _ _ _ _ hQ
      have e₁ := hB _ _ _ _ sq.1 _ _ v pv sv
      have e₂ := hB _ _ _ _ sq'.1 _ _ v' pv' sv'
      have hsource := (hrel _ _ _ _ _ _ _ _ e₁ e₂).2 htarget
      have Qsame := hobj.1.1.2.2.2.self_of_nhds.1 _ _ _ _ _ _ hsource
      exact hsame (patch_match_symm ha Qsame)
    obtain ⟨um,_,df,_,wm,_⟩ := hf.self_of_nhds
    obtain ⟨um',_,df',_,wm',_⟩ := hfb.self_of_nhds
    have Hsep := hapart ι κ U O φ U' O' φ' P.sourceChart P'.sourceChart P.targetChart P'.targetChart
      y y' P.forward P'.forward ha ha' um um' wm wm' df df' hs ht
    exact Hsep.mono fun _ h => ⟨fun h₁ => (h.1 h₁).elim,fun h₂ => (h.2 h₂).elim⟩

end ProjectiveTwistorEinsteinGerms.Cards
