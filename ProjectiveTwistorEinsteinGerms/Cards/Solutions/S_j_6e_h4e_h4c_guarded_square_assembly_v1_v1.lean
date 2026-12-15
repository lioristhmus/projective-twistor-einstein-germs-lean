module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_spin_transport_and_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3_moving_guarded_common_ref_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_h4c_guarded_square_assembly_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3b_anc_rt {ι κ α₀ γ : Type} [Fintype κ] [Fintype α₀] [Fintype γ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    {x y : MPt} (h1 h2 : y = x)
    {old : H4OriginalRootAtEndpointV1 (α := α₀) O x}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => x)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x b)}
    (hA : j6eRefRootSliceAnchoredTo ref old C) :
    j6eRefRootSliceAnchoredTo ref old (h1 ▸ (h2.symm ▸ C)) := by
  cases h1; exact hA

private lemma h3b_anc_fix {ι κ α₀ γ : Type} [Fintype κ] [Fintype α₀] [Fintype γ]
    {O : IndependentOperatorTuple ι} {O' : IndependentOperatorTuple κ} {ref : κ → ι}
    {x y : MPt} (h1 h2 : y = x)
    {old : H4OriginalRootAtEndpointV1 (α := α₀) O x}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => x)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom x b)}
    (hA : j6eRefRootSliceAnchoredTo ref old C) :
    j6eRefRootSliceAnchoredTo ref old
      (@Eq.rec MPt y (fun z _ => H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => z)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom y b))
        (h2.symm ▸ C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ => O') (fun _ => y)
          (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ O'.modDom y b)) x h1) := by
  cases h1; exact hA

theorem S_j_6e_h4e_h4c_guarded_square_assembly_v1_v1
    (hSpin : T_8_3_spin_transport_and_lift_v1)
    (hh3m3 : T_j_6e_h3m3_moving_guarded_common_ref_v1) :
    T_j_6e_h4e_h4c_guarded_square_assembly_v1 := by
  intro Λ ι₁ ι₂ κ₁ κ₂ α₁ α₂ β₁ β₂ _ _ _ _ O₁ O₂ Q₁ Q₂ f root₁ oldO₂_x2 oldQ₁
    ρ₂ E₂ φ₂ ψ₂ h_leg₁ h_leg₂ oldQ₂_y2 L₁ L₂ h_can x₂ y₂ C_O₁ C_O₂ C_Q₁ C_Q₂
    hO₁ hQ₂ hSkyQ₂ hClockQ₂ hhCan hhTopO hhBotO hGermSq hTopData hBotData
  let hTopO := h4CompAffHom C_O₂ f.affHom h_leg₂
  rcases hTopData with
    ⟨k_pb, k_y2, C₂_x2, C₂_pb, C_Q₂_y2, M₂, m_top, n_top, O₁_top, Q₂_top, p1_top, p2_top, mid_top,
      c_top, k_top1, k_top2, Cs_top, Ct_top, h_from_topO, h_to_topQ, hTop0, hTopProps,
      hFtopOb, hFtopOs, hFtopOf, hFtopOc, hTtopQb, hTtopQt, hTtopQi, hTtopQc, hTtopQcov, hAncTopTfix, hTop_germ_O⟩
  have hTopProps_copy := hTopProps
  rcases hTopProps_copy with ⟨_, _, _, hO1top, hQ2top, hR1_O1top, _, hR2_Q2top, _, _, _, _, hSkyQ2top_y2,
    hNear_Q2top, _, hTop_spin, _, _, _, _, hAncTopS, _, hctopRoot_fin, _⟩
  rcases hBotData with
    ⟨m_c, n_c, Q₁_c, Q₂_c, r1_c, r2_c, c_can, m_bot, n_bot, O₁_bot, Q₂_bot, p1_bot, p2_bot, mid_bot,
      h_from_botO, h_to_botQ, c_bot, k_bot1, k_bot2, Cs_bot, Ct_bot_y2, hBot0,
      hQ1c, hQ2c, hR1_L1c, hR1_Q1c, hR2_Q2c, hCcanLift,
      hO1bot, hQ2bot, hR1_L1bot, hR1_O1bot, hR2_cbot, hR2_Q2bot, hSkyQ2bot, hNear_Q2bot,
      hFbotOb, hFbotOs, hFbotOf, hFbotOc, hTbotQb, hTbotQt, hTbotQi, hTbotQc, hTbotQcov,
      hBot_base, hBot_spin, hBotGuard_raw, hBotK_raw, hBotT_raw, hBotF_raw,
      hBot_germ_O, hAncBotS, hAncBotT, hcbotRoot_fin, hcbotSlitAll⟩
  let Ct_bot := hBot0.symm ▸ Ct_bot_y2
  let hBotO := h4CompAffHom C_Q₁ h_leg₁ h_can
  -- ==================== PART 3: COMMON REFINEMENT (hh3m3) & CENTRAL SPIN SEP ====================
  have hTop_eq_Bot : CalibratedAffinePhysicalArrowGermEq C_O₁ C_Q₂ (hTopO, c_top.spin) (hBotO, c_bot.spin) := by
    rw [hTop_spin, hBot_spin]; exact hGermSq
  rcases hh3m3 Λ O₁ Q₂ O₁_top Q₂_top O₁_bot Q₂_bot p1_top (L₂.tgtRef ∘ p2_top) (L₁.srcRef ∘ p1_bot) (r2_c ∘ p2_bot)
      h_from_topO h_to_topQ h_from_botO h_to_botQ ρ₂ E₂ φ₂ ψ₂ hTopO hBotO c_top c_bot root₁
      oldQ₂_y2 Cs_top Ct_top Cs_bot Ct_bot hTop0 hBot0
      hO₁ hQ₂ hO1top hQ2top hO1bot hQ2bot hSkyQ₂ hClockQ₂
      hR1_O1top hR2_Q2top hR1_O1bot hR2_Q2bot hSkyQ2top_y2 hSkyQ2bot hNear_Q2top hNear_Q2bot
      hFtopOb hFtopOs hFtopOf hFtopOc hTtopQb hTtopQt hTtopQi hTtopQc hTtopQcov
      hFbotOb hFbotOs hFbotOf hFbotOc hTbotQb hTbotQt hTbotQi hTbotQc hTbotQcov
      (hTop_spin.symm ▸ hhTopO) (hBot_spin.symm ▸ hhBotO)
      ⟨hTop_germ_O.1, rfl⟩ ⟨hBot_germ_O.1, rfl⟩ hTop_eq_Bot
      hAncTopS hAncTopTfix hAncBotS (h3b_anc_fix hBot0 hBot0 hAncBotT)
      hctopRoot_fin hcbotRoot_fin with
    ⟨mC, nC, O₁_C, Q₂_C, q1_top, q2_top, q1_bot, q2_bot, _, _, c_top_C, c_bot_C, kC1, kC2, Cs_C, Ct_C,
      hTopC0, hBotC0, hO1C, hQ2C, hR1_O1C, hR2_Q2C, hR1_topC, hR2_topC, hSkyQ2C, hNearQ2C, _,
      _, _, _, _, _, _, _, _, _, hTopCspin, hBotCspin, hTopCbase, hBotCbase,
      hTopCDtgt, hTopCk, hTopCT, hTopCF, hBotGuard, hBotCk, hBotCT, hBotCF, _, _,
      hAncCsC, hAncCtC, hcTopC, hcBotC, hUniqueIso⟩
  have hCenSep : ∀ (c_cen : OpPhysicalComparison (Fin mC) (Fin nC)),
      c_cen.spin = FullSpinGroup.central * f.spin →
      ¬ OpPhysicalHomEquivV2 O₁_C Q₂_C c_top_C c_cen ∧ ¬ OpPhysicalHomEquivV2 O₁_C Q₂_C c_bot_C c_cen := by
    intro c_cen hCen
    have hNe : FullSpinGroup.central ≠ (1 : FullSpinGroup.Spin) :=
      hSpin.2.2.2.2.2.2.1
    refine ⟨fun hEq => hNe ?_, fun hEq => hNe ?_⟩
    · have hS : f.spin = FullSpinGroup.central * f.spin := (hTopCspin.trans hTop_spin).symm.trans ((by obtain ⟨_, hP⟩ := hEq; exact hP.1.2 : c_top_C.spin = c_cen.spin).trans hCen)
      exact mul_right_cancel (hS.symm.trans (one_mul f.spin).symm)
    · have hS : f.spin = FullSpinGroup.central * f.spin := (hBotCspin.trans hBot_spin).symm.trans ((by obtain ⟨_, hP⟩ := hEq; exact hP.1.2 : c_bot_C.spin = c_cen.spin).trans hCen)
      exact mul_right_cancel (hS.symm.trans (one_mul f.spin).symm)
  refine ⟨hhCan, hhTopO, hhBotO, hGermSq,
    k_pb, k_y2, C₂_x2, C₂_pb, C_Q₂_y2, M₂, m_top, n_top, O₁_top, Q₂_top, p1_top, p2_top, mid_top,
    c_top, k_top1, k_top2, Cs_top, Ct_top,
    m_c, n_c, Q₁_c, Q₂_c, r1_c, r2_c, c_can, m_bot, n_bot, O₁_bot, Q₂_bot, p1_bot, p2_bot, mid_bot,
    c_bot, k_bot1, k_bot2, Cs_bot, Ct_bot,
    mC, nC, O₁_C, Q₂_C, q1_top, q2_top, q1_bot, q2_bot, c_top_C, c_bot_C, kC1, kC2, Cs_C, Ct_C,
    hTopC0, hBotC0, ?_, ?_, ?_⟩
  · exact hTopProps
  · -- Bottom path conjuncts
    refine ⟨hQ1c, hQ2c, hR1_L1c, hR1_Q1c, hR2_Q2c, hCcanLift,
      hO1bot, hQ2bot, hR1_L1bot, hR1_O1bot, hR2_cbot, hR2_Q2bot, hSkyQ2bot, hNear_Q2bot,
      hBot_base, hBot_spin,
      hBotGuard_raw, hBotK_raw, hBotT_raw, hBotF_raw,
      hAncBotS, ⟨hBot0, h3b_anc_rt hBot0 hBot0 hAncBotT⟩, hcbotRoot_fin, hcbotSlitAll⟩
  · -- Common refinement conjuncts
    refine ⟨hO1C, hQ2C, hR1_topC, hR2_topC, hR1_O1C, hR2_Q2C,
      hSkyQ2C, hNearQ2C,
      hTopCspin.trans hTop_spin, hBotCspin.trans hBot_spin, hTopCbase, hBotCbase,
      hTopCDtgt, hTopCk, hTopCT, hTopCF, hBotGuard, hBotCk, hBotCT, hBotCF,
      hAncCsC, hAncCtC, hcTopC, hcBotC,
      hUniqueIso, hCenSep⟩


end ProjectiveTwistorEinsteinGerms.Cards

end
