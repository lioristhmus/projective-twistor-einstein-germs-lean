module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_stored_vertical_transport_through_refinements_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_symm
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_holo_atlas_same_trans
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_vertical_physical_naturality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_an49_vertical_density_readout_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_refined_vertical_incidence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Metric Set
open scoped Topology

theorem S_h_5_stored_vertical_transport_through_refinements_v1_v1
    (hSymm : T_holo_atlas_same_symm) (hTrans : T_holo_atlas_same_trans)
    (hNat : T_h_5_vertical_physical_naturality_v1)
    (hReadVertical : T_h_5_an49_vertical_density_readout_v1)
    (hFineVertical : T_h_5_refined_vertical_incidence_v1)
    :
    T_h_5_stored_vertical_transport_through_refinements_v1 := by
  intro k P a W B hW hB p hp ε hε n m ι C₀ C₁ C D r₁ r₂ gS gD h
    hC₀ hC₁ hC hD hRec₀ hRayRec hRec hRecD hOverlap hStored hR₁ hR₂ hCmp
  have hRead := hReadVertical P a W B hW hB p hp ε hε C₀ gS hC₀ hRec₀ hRayRec
  have hAt := hB.2.2.2.2.2.2.2.2 p hp ε hε
  have hObj := hAt.2.2.2.2.2.2.2.2.1
  rcases hRay : B.ray p ε with ⟨U₀,O,φ,α,c,Q,G₀,H₀,I₀,Y₀,T₀⟩
  rw [hRay] at hStored hRead hOverlap hObj
  have hAtlas : IsHoloAtlas 5 U₀ O φ := hObj.1.1.1
  obtain ⟨hPhi,hAlpha,hQ⟩ := hStored
  obtain ⟨V₀,hV₀,hV₀0,_,hOpt⟩ := hRead hOverlap hPhi hAlpha hQ
  have hFine₁ := hFineVertical C₀ C₁ r₁ gS hC₀.1 hC₁.1 hR₁
  have hFine₂ := hFineVertical C₁ C r₂ gS hC₁.1 hC.1 hR₂
  have hNatur := hNat.1 (ε * a.label p) C D gS gD h hC hD hRec hRecD hCmp
  have hComparisonSky := hCmp.2.2.2.2.2.2.2.2.2.2.2.2
  have hMap := hCmp.2.2.2.2.2.1
  have hAll := hQ.and (hFine₁.and (hFine₂.and (hNatur.and hComparisonSky)))
  obtain ⟨V,hVData,hV,hV0⟩ := _root_.mem_nhds_iff.mp hAll
  refine ⟨V ∩ V₀,hV.inter hV₀,⟨hV0,hV₀0⟩,?_⟩
  intro i j z hz
  let I := r₁ (r₂ i)
  let J := r₁ (r₂ j)
  have hz₀ : z ∈ C₀.O I J := hR₁.2.1 (r₂ i) (r₂ j) (hR₂.2.1 i j hz)
  obtain ⟨a',b',X,w,e,f,U,G,F,unit,si,sj,hHit,hGraph,hFund,hStart,hEnd,hUnit,hLabel,
    hMatrix,hState,hStateL,hStateR,hDensity⟩ := hOpt I J z hz₀
  refine ⟨a',b',X,w,e,f,U,G,F,unit,si,sj,hHit,hGraph,hFund,hStart,hEnd,hUnit,hLabel,
    hMatrix,hState,hStateL,hStateR,?_⟩
  intro s hs hx hCIn
  obtain ⟨hSky,hRef₁,hRef₂,hNaturX,hComparisonX⟩ := hVData hx.1
  obtain ⟨hC₁In,hP₂,_,hV₂⟩ := hRef₂ a' b' (w s) i hCIn
  obtain ⟨hC₀In,hP₁,_,hV₁⟩ := hRef₁ a' b' (w s) (r₂ i) hC₁In
  have hParentV := hDensity s hs hx.2 hC₀In
  have hVector := hV₂.trans (hV₁.trans hParentV)
  have hRayAt := hGraph.2.2.2.2.2.2 s hs
  have hQat : AtlasSame O φ (Q (X s) a' b' (w s)) (I,z) := ⟨hRayAt.1,hRayAt.2.1⟩
  have hC₀at := (hTrans hAtlas (hSky a' b' (w s)) hQat).2
  have hP₀ : h5IncidencePoint C₀ a' b' I (X s,w s) = z := by
    change atlasCoord C₀.phi (C₀.Q (X s) a' b' (w s)) I = z
    rw [hPhi]
    exact hC₀at
  have hy : h5IncidencePoint C a' b' i (X s,w s) = z :=
    hP₂.eq_of_nhds.trans (hP₁.eq_of_nhds.trans hP₀)
  refine ⟨hy,?_⟩
  intro hzV
  refine ⟨?_,?_⟩
  · obtain ⟨ra,rb,hSkyImage⟩ := hComparisonX
    obtain ⟨p',hp',hpV,hImg⟩ := (hSkyImage a' b' (w s)).1
    have hRep : AtlasSame C.O C.phi (C.Q (X s) a' b' (w s)) (i,z) := ⟨hCIn,hy⟩
    have hToP := hTrans hC.1.1 (hSymm hC.1.1 hRep) hp'
    have hToImg := hTrans hD.1.1 (hMap.1 (i,z) p' hzV hpV hToP) hImg
    exact ⟨(ra a' (w s).1).1,(rb b' (w s).2).1,((ra a' (w s).1).2,(rb b' (w s).2).2),
      hSymm hD.1.1 hToImg⟩
  · intro A B' q l hAng hChart
    have hN := hNaturX a' b' (w s) i hCIn
    dsimp only at hN
    rw [hy] at hN
    obtain ⟨hU,η,v,v',hη,_,hReal,_,_,_,_,_,_,_,hPush,_⟩ :=
      hN hzV A B' q l hAng hChart
    have hTime := hReal.self_of_nhds.2
    change D.tau (h.base (X s)) A B' (η (X s,w s)) l =
      (h.unit i l (h5IncidencePoint C a' b' i (X s,w s)))⁻¹ * C.tau (X s) a' b' (w s) i +
        h.shift i l (h5IncidencePoint C a' b' i (X s,w s)) at hTime
    rw [hη,hy] at hTime
    exact ⟨hU,hTime,by simpa only [hVector] using hPush⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
