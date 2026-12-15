module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3m3_moving_guarded_common_ref_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_spin_transport_and_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_exact_final_common_refinement_v1

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private theorem h3d_final_central_sep {ι κ : Type}
    {O : IndependentOperatorTuple ι} {Q : IndependentOperatorTuple κ}
    {K : FullSpinGroup.Spin} {c c_cen : OpPhysicalComparison ι κ}
    (hNe : FullSpinGroup.central ≠ (1 : FullSpinGroup.Spin))
    (hc : c.spin = K) (hCen : c_cen.spin = FullSpinGroup.central * K) :
    ¬ OpPhysicalHomEquivV2 O Q c c_cen := by
  rintro ⟨_, hP⟩
  have hS : K = FullSpinGroup.central * K := hc.symm.trans (hP.1.2.trans hCen)
  exact hNe (mul_right_cancel (hS.symm.trans (one_mul K).symm))

theorem S_j_6e_h3d_exact_final_common_refinement_v1_v1
    (hCommon : T_j_6e_h3m3_moving_guarded_common_ref_v1)
    (hSpin : T_8_3_spin_transport_and_lift_v1) :
    T_j_6e_h3d_exact_final_common_refinement_v1 := by
  intro Λ ι κ α₀ β₀ αt βt αb βb _ _ _ _ _ _ mt nt mb nb
    O₁ Q₃ O₁t Q₃t O₁b Q₃b r1t r3t r1b r3b fromTop toTop fromBot toBot ρ E φ ψ K
    hTop hBot cTop cBot x₃ hTopBase0 oldS oldT _rST _rTT _rSB _rTB ST TT SB TB ht0 hb0
    C₁ C₃ hO₁ hQ₃ hO₁t hQ₃t hO₁b hQ₃b hLoc hClk hR1t hR3t hR1b hR3b
    hLoct hLocb hNeart hNearb hFTb hFTs hFTf hFTc hTTb hTTt hTTi hTTc hTTcov
    hFBb hFBs hFBf hFBc hTBb hTBt hTBi hTBc hTBcov hSpinTop hSpinBot hPhysTop hPhysBot
    hGerm hTopPin hBotPin hST hTT hSB hTB hRootTop hRootBot
  subst hTopBase0
  have hTopA : IsCalibratedAffinePhysicalArrow C₁ C₃ ρ E φ ψ hTop cTop.spin := by
    rw [hSpinTop]
    exact hPhysTop
  have hBotA : IsCalibratedAffinePhysicalArrow C₁ C₃ ρ E φ ψ hBot cBot.spin := by
    rw [hSpinBot]
    exact hPhysBot
  have hBoth : CalibratedAffinePhysicalArrowGermEq C₁ C₃ (hTop, cTop.spin) (hBot, cBot.spin) := by
    rw [hSpinTop, hSpinBot]
    exact hGerm
  rcases hCommon Λ O₁ Q₃ O₁t Q₃t O₁b Q₃b r1t r3t r1b r3b fromTop toTop fromBot toBot
      ρ E φ ψ hTop hBot cTop cBot oldS oldT ST TT SB TB ht0 hb0
      hO₁ hQ₃ hO₁t hQ₃t hO₁b hQ₃b hLoc hClk hR1t hR3t hR1b hR3b
      hLoct hLocb hNeart hNearb hFTb hFTs hFTf hFTc hTTb hTTt hTTi hTTc hTTcov
      hFBb hFBs hFBf hFBc hTBb hTBt hTBi hTBc hTBcov hTopA hBotA
      ⟨hTopPin, rfl⟩ ⟨hBotPin, rfl⟩ hBoth hST hTT hSB hTB hRootTop hRootBot with
    ⟨mC, nC, O₁_C, Q₃_C, q1_top, q3_top, q1_bot, q3_bot, _, _, c_top_C, c_bot_C,
      kC1, kC3, Cs_C, Ct_C, hTopC0, hBotC0,
      hO₁C, hQ₃C, hR1C, hR3C, hR1tC, hR3tC, hLocC, hNearC, _,
      _, _, _, _, _, _, _, _, _,
      hTCspin, hBCspin, hTCbase, hBCbase, hTCDtgt, hTCk, hTCT, hTCF,
      hBCguard, hBCk, hBCT, hBCF, _, _, hCsC, hCtC, hRTC, hRBC, hIso⟩
  have hTC : c_top_C.spin = K := hTCspin.trans hSpinTop
  have hBC : c_bot_C.spin = K := hBCspin.trans hSpinBot
  have hNe : FullSpinGroup.central ≠ (1 : FullSpinGroup.Spin) := hSpin.2.2.2.2.2.2.1
  exact ⟨mC, nC, O₁_C, Q₃_C, q1_top, q3_top, q1_bot, q3_bot, c_top_C, c_bot_C,
    kC1, kC3, Cs_C, Ct_C, hTopC0, hBotC0, hO₁C, hQ₃C, hR1tC, hR3tC, hR1C, hR3C,
    hLocC, hNearC, hTC, hBC, hTCbase, hBCbase, hTCDtgt, hTCk, hTCT, hTCF,
    hBCguard, hBCk, hBCT, hBCF, hCsC, hCtC, hRTC, hRBC, hIso,
    fun c_cen hc => ⟨h3d_final_central_sep hNe hTC hc, h3d_final_central_sep hNe hBC hc⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
