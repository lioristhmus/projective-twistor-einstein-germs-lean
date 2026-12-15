module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_selections_at_v2_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_s4_source_inputs_on_same_pick_v2_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4b_pick_and_counit_wiring_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_original_endpoint_root_same_keeper_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_retained_counit_and_alpha_on_same_regenerated_output_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_generated_ray_at_one_bridge_v1

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/-- Keep each original request, and apply the common assignment at each
old endpoint. The record identity at that fibre also supplies alpha to G,
without assuming that G is recovered by the regenerated operator. -/
theorem S_9_12_original_selections_at_v2_projective_v1_v1
    (hSource : T_9_12_s4_source_inputs_on_same_pick_v2_projective_v1)
    (hWire : T_j_6e_h4b_pick_and_counit_wiring_v1)
    (hRoot : T_9_12_original_endpoint_root_same_keeper_atlas_v1)
    (hRet : T_9_12_retained_counit_and_alpha_on_same_regenerated_output_v1_projective_v1)
    (hBridge : T_2_4_generated_ray_at_one_bridge_v1) :
    T_9_12_original_selections_at_v2_projective_v1 := by
  intro P pick Can β hOld hCan hGerm hValid
  obtain ⟨hP, hRound, hUnit, hCounit⟩ := hSource P pick hOld
  have h4 := hWire Can β hCan hGerm hValid P pick hP hRound hUnit hCounit
  have h5 := hOld.2.2.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro Λ h hh
    obtain ⟨δ, ρ, ha, u, v, h0, hInd, hSky, g, g_read, hRec, hg, hΛ, hp, hm,
      hIso, hIso', hRead, hAlpha, _⟩ := h5.1.1 Λ h hh
    refine ⟨δ, ρ, ha, u, v, h0, hInd, hSky, g, g_read, hRec, hg, hΛ, hp, hm,
      hIso, hIso', hRead, hAlpha, ?_⟩
    let a := germInput Λ h δ ρ
    obtain ⟨hPlus, hMinus⟩ := hBridge.2 Λ h hh δ ρ ha
    obtain ⟨hOut, root, hPin, hA⟩ := h4.1 (singleGenerationInput Λ a)
      (sameRootedSingleInput Λ a ha) u v 0 h0 h hh hPlus.symm hMinus.symm
    exact ⟨hOut, root, hPin, hRead.symm.trans ((hValid Λ _ root hOut).2.1 g hRec), hA⟩
  · intro Λ a ha
    obtain ⟨u, v, h0, hInd, hCal, hSky, g, g_read, hRec, hg, hΛ, hp, hm, hRead,
      hAlpha, hEquiv⟩ := h5.1.2.1 Λ a ha
    refine ⟨u, v, h0, hInd, hCal, hSky, g, g_read, hRec, hg, hΛ, hp, hm, hRead,
      hAlpha, ?_, hEquiv⟩
    obtain ⟨hOut, root, hPin, hA⟩ := h4.1 (singleGenerationInput Λ a)
      (sameRootedSingleInput Λ a ha) u v 0 h0 g hg hp hm
    exact ⟨hOut, root, hPin, hRead.symm.trans ((hValid Λ _ root hOut).2.1 g hRec), hA⟩
  · intro k ι V E U C α γ₀ _ _ _ _ _ _ _ a Tin Rrad D L O sites F
    obtain ⟨P_open, hOpen, hCoreSub, hSkySub, hCoord, Ω, r, G, Cbd, R₀,
      hΩ, hK, hCompact, hr, hSub, hAn, hDet, hL, hDecode, hCbd, hR₀, hBd, hCompAn,
      hCech, hFib⟩ := h5.2.2.1 a Tin Rrad D L O sites F
    refine ⟨P_open, hOpen, hCoreSub, hSkySub, hCoord, Ω, r, G, Cbd, R₀,
      hΩ, hK, hCompact, hr, hSub, hAn, hDet, hL, hDecode, hCbd, hR₀, hBd, hCompAn,
      hCech, fun u hu => ?_⟩
    obtain ⟨hCore, hO, hΛ, hDiag, K_ep, hKeep, hOldCounit, hAll⟩ := hFib u hu
    obtain ⟨_, hRec, hG, _⟩ := hDecode u (hK hu)
    let Q := O u.1 u.2
    let Λ := L u.1 u.2
    let g : MetricField := fun x => G (u, x)
    -- The retained root need not coincide with the root of a real lift.
    have attach : ∀ root : H4OriginalRootAtEndpointV1 (α := α) Q 0,
        h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (u, 0) root →
        thm912RetainedAtV2 P pick Can β Λ Q root hO g hG := by
      intro root hPin
      let B := β Λ Q root hO
      have hB := hValid Λ Q root hO
      have hEq := hB.2.1 g hRec
      refine ⟨hB, hEq, hGerm Λ g B.gE hG B.hgE hEq, ?_⟩
      obtain ⟨δ, ρ, ha, ua, va, hDom, hNew, rootNew, hNewPin, c, ci, leg, toCan,
        fromCan, canLeg, h0New, h0Q, hc, hci, hIso, hIsoI, hLeg, hTo, hFrom, hb, hbi,
        hG1, hG2, hCanLeg, hSqG1, hSqG2, hSq1, hSq2, hA⟩ :=
        hRet Can β hCan hGerm hValid P pick hP hRound hUnit hCounit
          F.base u hu root hPin Λ hO g hG hRec
      refine ⟨δ, ρ, ha, ua, va, hDom, hNew, rootNew, hNewPin, c, ci, leg, toCan,
        fromCan, canLeg, h0New, h0Q, hc, hci, hIso, hIsoI, hLeg, hTo, hFrom, hb, hbi,
        hG1, hG2, hCanLeg, hSqG1, hSqG2, hSq1, hSq2, ?_, hA⟩
      let input := germInput Λ B.gE δ ρ
      let gen := singleGenerationInput Λ input
      let hgen := sameRootedSingleInput Λ input ha
      -- Compare records on Q, then pin the output root on the regenerated side.
      obtain ⟨_, hp, hm, _⟩ := hAll B.gE hB.1
      obtain ⟨hPlus, hMinus⟩ := hBridge.2 Λ B.gE B.hgE δ ρ ha
      obtain ⟨_, root', hPin', hAlpha⟩ := h4.1 gen hgen ua va 0 hDom g hG
        (hp.symm.trans hPlus.symm) (hm.symm.trans hMinus.symm)
      have he := hRoot root' rootNew (pick.operator gen hgen ua va 0 hDom).root hPin' hNewPin
      subst root'
      exact hAlpha
    refine ⟨hCore, hO, hG, hΛ, hDiag, ⟨K_ep, hKeep, hOldCounit, attach K_ep hKeep, hAll⟩,
      ?_⟩
    intro Λr hReal J hJ
    obtain ⟨root, hLift⟩ := (h5.2.1.2.2.2.1.2.2.2 F u Λr hu hReal).1 J hJ
    refine ⟨root, attach root ?_, hLift⟩
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPin, _⟩ := hLift
    exact hPin

end ProjectiveTwistorEinsteinGerms.Cards
end
