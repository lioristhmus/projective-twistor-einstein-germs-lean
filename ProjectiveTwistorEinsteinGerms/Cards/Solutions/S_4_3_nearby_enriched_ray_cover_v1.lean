module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_nearby_enriched_ray_cover
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_nearby_sky_contact_transport_comparison
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_enriched_patch_cover
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_frame_metric_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_3_whole_sky_atlas_neighbourhood

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

theorem S_4_3_nearby_enriched_ray_cover_v1
    (hContact : T_4_3_nearby_sky_contact_transport_comparison)
    (hCover : T_4_3_enriched_patch_cover)
    (hMetric : T_4_3_frame_metric_unique) (hNear : T_4_3_whole_sky_atlas_neighbourhood) :
    T_4_3_nearby_enriched_ray_cover := by
  intro Λ ι U O φ α c Q G H I Y T hObj g hg κ U' O' φ' α' c' Q' G' H' I' Y' T' hObj' hCan
  obtain ⟨lab,F,γ,transport,ρ,r,r₁,K,Tm,hr₁,hr₅,hTm,hρ,_,hF,hFlow,hG,hk,hU,ho,hTractor,
    hCuts,_,V,W,f,bk,hV,hW,hf,hbk,hinv,hcontact,hRead,hSkies⟩ :=
    hContact Λ ι U O φ α c Q G H I Y T hObj g hg κ U' O' φ' α' c' Q' G' H' I' Y' T' hObj' hCan
  obtain ⟨E,A,ιI,ξ,Hm,hNormal,_⟩ := hObj.2.1
  have hf₀ := hNormal.mono fun _ h => h.1
  have hn₀ := hNormal.mono fun _ h => h.2
  obtain ⟨E',A',ιI',ξ',Hm',hf₁,hg'⟩ := hg
  have hg'' : g =ᶠ[𝓝 (0 : MPt)] rayMetric A ξ Hm :=
    hg'.trans (hMetric Λ ι U O φ α c Q G H I Y T hObj.1 E' E A' A ιI' ξ' ιI ξ Hm' Hm hf₁ hf₀)
  have hr : 0 < r := by linarith
  have hT : 0 < Tm := by linarith
  obtain ⟨A₀,inst,P,D,hLocal,hOverlap,hSky⟩ :=
    hCover Λ ι U O φ α c Q G H I Y T hObj E A ιI ξ Hm hf₀ hn₀ g hg'' F γ transport ρ r K Tm
      hr hρ hT hF hFlow (fun y hy => ⟨(hG y hy).1,(hG y hy).2.2⟩) hk
      κ U' O' φ' α' c' Q' G' H' I' Y' T' lab hU
      (fun i j y y' hy hy' => (ho i j y y' hy hy').mpr)
      hTractor V f hRead hCuts
  let V₀ := fun i => ⋃ a : {a : A₀ // (P a).sourceChart = i}, D a.val
  have hV₀ : IsAtlasNbhd U O φ V₀ {p | ∃ a b z, p = Q 0 a b z} := by
    refine ⟨fun i => ⟨isOpen_iUnion (fun a => (hLocal a.val).1),?_⟩,?_⟩
    · intro y hy
      obtain ⟨⟨a,hi⟩,hm⟩ := Set.mem_iUnion.mp hy
      exact hi ▸ (hLocal a).2.1 hm
    · rintro _ ⟨a,b,z,rfl⟩
      obtain ⟨k,y,hy,hs⟩ := hSky a b z
      exact ⟨((P k).sourceChart,y),hs,Set.mem_iUnion.mpr ⟨⟨k,rfl⟩,hy⟩⟩
  have hWhole := hNear ι U O φ α c Q V₀ hObj.1.1 hV₀
  refine ⟨V,W,f,bk,hV,hW,hf,hbk,hinv,hcontact,hSkies,
    A₀,inst,P,D,(fun a => rayIncidenceTractorMap Λ E A ιI ξ F (P a)),hLocal,hOverlap,?_⟩
  filter_upwards [hWhole] with x hx
  intro a b z
  obtain ⟨⟨i,y⟩,hs,hm⟩ := hx a b z
  obtain ⟨⟨k,hi⟩,hy⟩ := Set.mem_iUnion.mp hm
  exact ⟨k,y,hy,by simpa only [hi] using hs⟩

end ProjectiveTwistorEinsteinGerms.Cards
