module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_spin_transport_and_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3_moving_guarded_common_ref_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c3_transport_square_from_paths_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

-- The path statement transports both the point and the keep predicate.
-- H3m3 transports the point with the incoming keep predicate held fixed.
-- In either presentation the atlas and its anchor are literally the same at refl.
private lemma h3c3_paths_anchor_fixed_keep {ι κ α γ : Type} [Fintype κ] [Fintype α] [Fintype γ]
    {O : IndependentOperatorTuple ι} {B : IndependentOperatorTuple κ} {r : κ → ι}
    {x y : MPt} (e : x = y)
    {old : H4OriginalRootAtEndpointV1 (α := α) O y}
    {C : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => B) (fun _ => x)
      (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ B.modDom x b)}
    (h : j6eRefRootSliceAnchoredTo r old
      (Eq.ndrec (motive := fun u => H1SlitProjectiveCalibrationAtlasV1 (α := γ)
        (fun _ : MPt => B) (fun _ => u)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ B.modDom u b)) C e)) :
    j6eRefRootSliceAnchoredTo r old
      (Eq.ndrec (motive := fun u => H1SlitProjectiveCalibrationAtlasV1 (α := γ)
        (fun _ : MPt => B) (fun _ => u)
        (fun _ b q => ((q 0, q 1), (1 : ℂ)) ∈ B.modDom x b)) C e) := by
  cases e
  exact h

theorem S_j_6e_h3c3_transport_square_from_paths_v1_v1
    (hSpin : T_8_3_spin_transport_and_lift_v1)
    (hCommon : T_j_6e_h3m3_moving_guarded_common_ref_v1) :
    T_j_6e_h3c3_transport_square_from_paths_v1 := by
  intro Λ α₁ α₂ β₁ β₂ _ _ _ _ n₁₁ n₁₂ n₂₁ n₂₂
    Q₁₁ Q₁₂ Q₂₁ Q₂₂ old₁₁ old₂₁ x₂ old₁₂ old₂₂ ρ₁ ρ_tr E φ ψ s
    tauLeg₁ tauLeg₂ h_CanRf₁ h_CanRf₂ h_tau₁ h_tau₂
  dsimp only
  intro hx₂ hQ₁₁ hQ₂₂ hSky hClock hTopArrow hBotArrow hAmbientGerm
    m₁ n₁ Q₁₁' Q₁₂' r1₁ r2₁ c_CanRf₁ h_tau2_r k_tr_pb k_tr_x2 C_tr_x2 C_tr_pb C_tr_tgt M_tr
    m_tr1 n_tr1 Q₁₁_top Q₂₂_top p1_tr p2_tr mid_tr c_tr_top k_tr_t1 k_tr_t2 Cs_tr_top Ct_tr_top
    hTop
    m₂ n₂ Q₂₁' Q₂₂' r1₂ r2₂ c_CanRf₂ m_tr2 n_tr2 Q₁₁_bot Q₂₂_bot p1_tb p2_tb mid_tb c_tr_bot
    k_tr_b1 k_tr_b2 Cs_tr_bot Ct_tr_bot h_from_top h_to_top h_from_bot h_to_bot hBot
    hFromTopBase hFromTopV hFromTopCoord hFromTopCmp hToTopBase hToTopV hToTopCoord hToTopCmp hToTopCover hTopGerm
    hFromBotBase hFromBotV hFromBotCoord hFromBotCmp hToBotBase hToBotV hToBotCoord hToBotCmp hToBotCover hBotGerm
  let C₁₁ := opToCalibratedAffine Q₁₁
  let C₁₂ := opToCalibratedAffine Q₁₂
  let C₂₁ := opToCalibratedAffine Q₂₁
  let C₂₂ := opToCalibratedAffine Q₂₂
  let h_top := h4CompAffHom C₁₂ h_CanRf₁ h_tau₂
  let h_bot := h4CompAffHom C₂₁ h_tau₁ h_CanRf₂
  change h_top.base 0 = x₂ at hx₂
  subst x₂
  have ht := hTop.2
  have hb := hBot
  have ht4 := ht.2.2.2.2
  have ht8 := ht4.2.2.2.2
  have ht14 := ht8.2.2.2.2.2.2
  have hb6 := hb.2.2.2.2.2.2
  have hb10 := hb6.2.2.2.2
  have hb14 := hb10.2.2.2.2
  have hb20 := hb14.2.2.2.2.2.2
  have hTopS : c_tr_top.spin = s := ht8.1
  have hBotS : c_tr_bot.spin = s := hb14.1
  obtain ⟨hTop0, hAncT2⟩ := ht14.2.1
  obtain ⟨hBot0, hAncB2⟩ := hb20.2.1
  have hPinned : CalibratedAffinePhysicalArrowGermEq C₁₁ C₂₂
      (h_top, c_tr_top.spin) (h_bot, c_tr_bot.spin) := by
    rw [hTopS, hBotS]
    exact hAmbientGerm
  have hAncT2Fixed := h3c3_paths_anchor_fixed_keep hTop0 (C := Ct_tr_top) hAncT2
  have hAncB2Fixed := h3c3_paths_anchor_fixed_keep hBot0 (C := Ct_tr_bot) hAncB2
  rcases hCommon Λ Q₁₁ Q₂₂ Q₁₁_top Q₂₂_top Q₁₁_bot Q₂₂_bot
      (r1₁ ∘ p1_tr) (tauLeg₂.tgtRef ∘ p2_tr) (tauLeg₁.srcRef ∘ p1_tb) (r2₂ ∘ p2_tb)
      h_from_top h_to_top h_from_bot h_to_bot ρ_tr E φ ψ h_top h_bot c_tr_top c_tr_bot old₁₁ old₂₂
      Cs_tr_top Ct_tr_top Cs_tr_bot Ct_tr_bot hTop0 hBot0
      hQ₁₁ hQ₂₂ ht.1 ht.2.1 hb6.1 hb6.2.1 hSky hClock
      ht4.1 ht4.2.1 hb10.1 hb10.2.1 ht4.2.2.1 hb10.2.2.1 ht4.2.2.2.1 hb10.2.2.2.1
      hFromTopBase hFromTopV hFromTopCoord hFromTopCmp hToTopBase hToTopV hToTopCoord hToTopCmp hToTopCover
      hFromBotBase hFromBotV hFromBotCoord hFromBotCmp hToBotBase hToBotV hToBotCoord hToBotCmp hToBotCover
      (hTopS.symm ▸ hTopArrow) (hBotS.symm ▸ hBotArrow)
      ⟨hTopGerm.1, rfl⟩ ⟨hBotGerm.1, rfl⟩ hPinned
      ht14.1 hAncT2Fixed hb20.1 hAncB2Fixed ht14.2.2 hb20.2.2 with
    ⟨mC, nC, Q₁₁_C, Q₂₂_C, q1_t, q2_t, q1_b, q2_b, _, _, c_tr_top_C, c_tr_bot_C, kC1, kC2,
      Cs_C, Ct_C, hTrT0, hTrB0, hc⟩
  have hc8 := hc.2.2.2.2.2.2.2.2
  have hc18 := hc8.2.2.2.2.2.2.2.2.2.2
  have hc28 := hc18.2.2.2.2.2.2.2.2.2.2
  have hTopCS : c_tr_top_C.spin = s := hc18.1.trans hTopS
  have hBotCS : c_tr_bot_C.spin = s := hc18.2.1.trans hBotS
  have hCenSep : ∀ (c_cen : OpPhysicalComparison (Fin mC) (Fin nC)),
      c_cen.spin = FullSpinGroup.central * s →
      ¬ OpPhysicalHomEquivV2 Q₁₁_C Q₂₂_C c_tr_top_C c_cen ∧
      ¬ OpPhysicalHomEquivV2 Q₁₁_C Q₂₂_C c_tr_bot_C c_cen := by
    intro c_cen hCen
    have hNe : FullSpinGroup.central ≠ (1 : FullSpinGroup.Spin) :=
      hSpin.2.2.2.2.2.2.1
    refine ⟨fun hEq => hNe ?_, fun hEq => hNe ?_⟩
    · obtain ⟨_, he⟩ := hEq
      have hS : s = FullSpinGroup.central * s := hTopCS.symm.trans (he.1.2.trans hCen)
      exact mul_right_cancel (hS.symm.trans (one_mul s).symm)
    · obtain ⟨_, he⟩ := hEq
      have hS : s = FullSpinGroup.central * s := hBotCS.symm.trans (he.1.2.trans hCen)
      exact mul_right_cancel (hS.symm.trans (one_mul s).symm)
  refine ⟨m₁, n₁, Q₁₁', Q₁₂', r1₁, r2₁, c_CanRf₁, h_tau2_r, k_tr_pb, k_tr_x2,
    C_tr_x2, C_tr_pb, C_tr_tgt, M_tr, m_tr1, n_tr1, Q₁₁_top, Q₂₂_top, p1_tr, p2_tr, mid_tr,
    c_tr_top, k_tr_t1, k_tr_t2, Cs_tr_top, Ct_tr_top, hTop.1, hTop.2,
    m₂, n₂, Q₂₁', Q₂₂', r1₂, r2₂, c_CanRf₂, m_tr2, n_tr2, Q₁₁_bot, Q₂₂_bot, p1_tb, p2_tb, mid_tb,
    c_tr_bot, k_tr_b1, k_tr_b2, Cs_tr_bot, Ct_tr_bot, mC, nC, Q₁₁_C, Q₂₂_C,
    q1_t, q2_t, q1_b, q2_b, c_tr_top_C, c_tr_bot_C, kC1, kC2, Cs_C, Ct_C, hTrT0, hTrB0, hBot, ?_⟩
  exact ⟨hc.1, hc.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.1, hc.2.2.2.1,
    hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hTopCS, hBotCS, hc18.2.2.1, hc18.2.2.2.1,
    hc18.2.2.2.2.1, hc18.2.2.2.2.2.1, hc18.2.2.2.2.2.2.1, hc18.2.2.2.2.2.2.2.1,
    hc18.2.2.2.2.2.2.2.2.1, hc18.2.2.2.2.2.2.2.2.2.1, hc28.1, hc28.2.1,
    hc28.2.2.2.2.1, hc28.2.2.2.2.2.1, hc28.2.2.2.2.2.2.1, hc28.2.2.2.2.2.2.2.1,
    hc28.2.2.2.2.2.2.2.2, hCenSep⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
