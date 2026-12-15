module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_12_every_retained_root_v2_projective_v1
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

/-- Use clause 5c twice at one fibre to compare both chiral records.
Pin the regenerated endpoint by its actual keeper and atlas. Apply the
result at each of the two parameters of the given paired lift. -/
theorem S_9_12_every_retained_root_v2_projective_v1_v1
    (hSource : T_9_12_s4_source_inputs_on_same_pick_v2_projective_v1)
    (hWire : T_j_6e_h4b_pick_and_counit_wiring_v1)
    (hRoot : T_9_12_original_endpoint_root_same_keeper_atlas_v1)
    (hRet : T_9_12_retained_counit_and_alpha_on_same_regenerated_output_v1_projective_v1)
    (hBridge : T_2_4_generated_ray_at_one_bridge_v1) :
    T_9_12_every_retained_root_v2_projective_v1 := by
  intro P pick Can β hOld hShared
  obtain ⟨hCan, hGerm, hValid⟩ := hShared.1
  obtain ⟨hP, hRound, hUnit, hCounit⟩ := hSource P pick hOld
  have h4 := hWire Can β hCan hGerm hValid P pick hP hRound hUnit hCounit
  intro k ι V E U C α γ₀ _ _ _ _ _ _ _ a Tin Rrad D L O sites F
  have hEvery : Thm912EveryRetainedFibreAtV2Projective P pick Can β F := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, hFib⟩ :=
      hOld.2.2.2.2.2.2.2.1 a Tin Rrad D L O sites F
    intro u hu
    obtain ⟨_, hO, _, _, K_ep, hKeep, _, hAll⟩ := hFib u hu
    refine ⟨⟨K_ep, hKeep⟩, ?_⟩
    intro g hRec hg root hPin
    let Q := O u.1 u.2
    let Λ := L u.1 u.2
    let B := β Λ Q root hO
    have hB := hValid Λ Q root hO
    have hEq := hB.2.1 g hRec
    refine ⟨hB, hEq, hGerm Λ g B.gE hg B.hgE hEq, ?_⟩
    obtain ⟨δ, ρ, ha, ua, va, hDom, hNew, rootNew, hNewPin, c, ci, leg, toCan,
      fromCan, canLeg, h0New, h0Q, hc, hci, hIso, hIsoI, hLeg, hTo, hFrom, hb, hbi,
      hG1, hG2, hCanLeg, hSqG1, hSqG2, hSq1, hSq2, hA⟩ :=
      hRet Can β hCan hGerm hValid P pick hP hRound hUnit hCounit
        F.base u hu root hPin Λ hO g hg hRec
    refine ⟨δ, ρ, ha, ua, va, hDom, hNew, rootNew, hNewPin, c, ci, leg, toCan,
      fromCan, canLeg, h0New, h0Q, hc, hci, hIso, hIsoI, hLeg, hTo, hFrom, hb, hbi,
      hG1, hG2, hCanLeg, hSqG1, hSqG2, hSq1, hSq2, ?_, hA⟩
    let input := germInput Λ B.gE δ ρ
    let gen := singleGenerationInput Λ input
    let hgen := sameRootedSingleInput Λ input ha
    obtain ⟨_, hp, hm, _⟩ := hAll B.gE hB.1
    obtain ⟨_, gp, gm, _⟩ := hAll g hRec
    obtain ⟨hPlus, hMinus⟩ := hBridge.2 Λ B.gE B.hgE δ ρ ha
    obtain ⟨_, root', hPin', hAlpha⟩ := h4.1 gen hgen ua va 0 hDom g hg
      (gp.trans (hp.symm.trans hPlus.symm)) (gm.trans (hm.symm.trans hMinus.symm))
    have he := hRoot root' rootNew (pick.operator gen hgen ua va 0 hDom).root hPin' hNewPin
    subst root'
    exact hAlpha
  refine ⟨hEvery, ?_⟩
  intro K_sym Ω₀ f₁ M paramSwap Ω ρ_base n ref chartSwap R h_to h_from J_aff_orig J_aff
    U_tgt U_sq U_ov JOp TOp ZOp jMod comp V_mod V_mid V_sq q0 rZ rTh phi_st straight iso
    isoInv τ_J W_gl P_gl r_G ρ_N r_N K_N Tm_N G gN F_N φ_exp ψ_exp γ_N P_LT
    hCompat hLift p hp
  refine fun K_ep K_epBar hKeep hKeepBar => ?_
  obtain ⟨_, _, hRetained, hConj, _, hParent, _, _, hReality⟩ := hCompat
  obtain ⟨_, _, _, _, _, hCov, _, _, _, hMetric, _⟩ := hLift
  have hpbar := hConj p hp
  obtain ⟨_, hRec, hg, _⟩ := hMetric p (hCov hp)
  obtain ⟨_, hRecBar, hgbar, _⟩ := hMetric (h4ConjParamV1 p) (hCov hpbar)
  have hSide := (hEvery p (hRetained hp)).2 _ hRec hg K_ep hKeep
  have hSideBar := (hEvery (h4ConjParamV1 p) (hRetained hpbar)).2 _ hRecBar hgbar K_epBar hKeepBar
  obtain ⟨hLabel, hRecords⟩ := hReality p (hParent hp)
  exact ⟨F.base.fibre p (F.param_subset (F.param_retained (hRetained hp))),
    F.base.fibre (h4ConjParamV1 p) (F.param_subset (F.param_retained (hRetained hpbar))),
    hg, hgbar, hRec, hRecBar, hSide, hSideBar, hLabel, hRecords _ _ hSide.1.1 hSideBar.1.1⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
