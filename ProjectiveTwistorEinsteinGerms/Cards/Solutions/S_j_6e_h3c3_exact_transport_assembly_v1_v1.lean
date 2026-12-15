module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_cal_pullback_adm_radius_restrict_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c3_top_half_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c3_bottom_half_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c3_literal_tau_square_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c3_transport_square_from_paths_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c3_exact_transport_assembly_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3c3_exact_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3c3_exact_radius {ι κ : Type}
    {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    {ρ δ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hBall : ψ (h.base 0) ∈ Metric.ball (0 : Point) δ)
    (hPhysical : IsCalibratedAffinePhysicalArrow C D ρ E φ ψ h s) :
    IsCalibratedAffinePhysicalArrow C D δ E φ ψ h s :=
  ⟨hPhysical.1, hBall, hPhysical.2.2⟩

private lemma h3c3_exact_widen_first {ι κ α β : Type} [Fintype α] [Fintype β]
    {m n : ℕ}
    {Q : IndependentOperatorTuple ι} {P : IndependentOperatorTuple κ}
    {A : IndependentOperatorTuple (Fin m)} {B : IndependentOperatorTuple (Fin n)}
    {r1 : Fin m → ι} {r2 : Fin n → κ}
    {ρview ρ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin} {x : MPt}
    {oldS : H4OriginalRootAtEndpointV1 (α := α) Q 0}
    {oldT : H4OriginalRootAtEndpointV1 (α := β) P x}
    {c : OpPhysicalComparison (Fin m) (Fin n)}
    (hLe : ρview ≤ ρ)
    (hLift : j6eIsAnchoredRefLift Q P A B r1 r2 ρview E φ ψ h s x oldS oldT c) :
    j6eIsAnchoredRefLift Q P A B r1 r2 ρ E φ ψ h s x oldS oldT c := by
  rcases hLift with ⟨hBase, hSpin, hSky, hNear, hc0, hAffine, kS, kT, Cs, Ct, hAncS, hAncT, hRoot⟩
  have hRootW : IsRootedOpPhysicalComparisonV1 A B ρ E φ ψ c Cs Ct :=
    ⟨h3c3_exact_radius (Metric.ball_subset_ball hLe hRoot.1.2.1) hRoot.1, hRoot.2⟩
  exact ⟨hBase, hSpin, hSky, hNear, hc0, hAffine, kS, kT, Cs, Ct, hAncS, hAncT, hRootW⟩

theorem S_j_6e_h3c3_exact_transport_assembly_v1_v1
    (hRes : T_j_6e_h4e_cal_pullback_adm_radius_restrict_v1)
    (hTop : T_j_6e_h3c3_top_half_v1)
    (hBottom : T_j_6e_h3c3_bottom_half_v1)
    (hLiteral : T_j_6e_h3c3_literal_tau_square_v1)
    (hCommon : T_j_6e_h3c3_transport_square_from_paths_v1) :
    T_j_6e_h3c3_exact_transport_assembly_v1 := by
  intro Λ n12 n22 α₀ β₀ κT _ _ _ Q12 Q22 old120 old220 hTau2 hTauInv2 L2
    ST gT hN ρ₁ ρview ρtr ρRay E φ ψ W12 W22 f22
    hQ12 hQ22 hTau2C hTau2B hL2 hρtr htrView hview1 hAdm12 hAdmLS hAdm22 hAdmLT
    hRayT hRecRayT hRayAdm hW12 h012 hW22 h022 hData12 hData22 hFan22
  have hAdm12tr := hRes hAdm12 hρtr htrView
  obtain ⟨WTop, δTop, hWTop, h0Top, hδTop, hδTopρ, hDoTop⟩ :=
    hTop Q12 Q22 old120 old220 hTau2 hTauInv2 L2 ST gT hN ρview ρtr ρRay E φ ψ W12
      hQ12 hQ22 hTau2B hL2 hρtr hAdm12 hAdmLS hAdm22 hAdmLT hRayT hRecRayT hRayAdm
      hW12 h012 (fun x hx => (hData12 x hx).2)
  obtain ⟨δBot, hδBot, _, hDoBot⟩ :=
    hBottom Q22 ST gT hN ρtr ρRay E φ ψ W22 f22 hQ22 hρtr hAdm22 hRayT hRecRayT
      hRayAdm hW22 h022 hData22 hFan22
  obtain ⟨δLit, hδLit, _, hDoLit⟩ :=
    hLiteral (opToCalibratedAffine Q12) (opToCalibratedAffine Q22) hTau2 ST gT hN ρtr ρRay E φ ψ
      (h3c3_exact_cal hQ12) (h3c3_exact_cal hQ22) hTau2C hTau2B hρtr hAdm12tr hAdm22
      hRayT hRecRayT hRayAdm
  have hPre : φ ⁻¹' (WTop ∩ W12 ∩ W22) ∈ 𝓝 (0 : Point) :=
    hAdm22.1.2.2.1.continuousAt.preimage_mem_nhds
      (by rw [hAdm22.1.2.2.2.1]; exact ((hWTop.inter hW12).inter hW22).mem_nhds ⟨⟨h0Top, h012⟩, h022⟩)
  obtain ⟨δW, hδW, hBallW⟩ := Metric.mem_nhds_iff.mp hPre
  let δ₀ := min δBot (min δLit δW)
  let δ := min δTop δ₀
  have hδTopLe : δ ≤ δTop := min_le_left _ _
  have hδ₀Le : δ ≤ δ₀ := min_le_right _ _
  have hδBotLe : δ ≤ δBot := hδ₀Le.trans (min_le_left _ _)
  have hδLitLe : δ ≤ δLit := hδ₀Le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδWLe : δ ≤ δW := hδ₀Le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ : 0 < δ := lt_min hδTop (lt_min hδBot (lt_min hδLit hδW))
  have hδρ : δ ≤ ρtr := hδTopLe.trans hδTopρ
  refine ⟨δ, hδ, hδρ, ?_⟩
  intro n11 n21 α₁ β₁ α₂ β₂ κS _ _ _ _ _ Q11 Q21 old11 old21 hTau1 hTauInv1 L1
    hQ11 hQ21 hTau1C hTau1B hTauInv1C hTauInv1B hL1 SS gS hRec11 hRayS hRecRayS
    hCan1 hCan2 F s
  dsimp only
  intro old12 old22 hCan1B hCan2B hBall hCan1A hCan2A
  let x2 := F 0
  have hCan10 : hCan1.base 0 = x2 := congrFun hCan1B 0
  have hCan20 : hCan2.base 0 = x2 := congrFun hCan2B 0
  have hxW : x2 ∈ WTop ∩ W12 ∩ W22 := by
    have hRightInv : φ (ψ x2) = x2 := hCan10 ▸ hCan1A.2.2.1
    rw [← hRightInv]
    exact hBallW (Metric.ball_subset_ball hδWLe hBall)
  have hSky12 := (hData12 x2 hxW.1.2).1
  have hSky22 := (hData22 x2 hxW.2).1
  have hClock22 := (hData22 x2 hxW.2).2.1
  have hCan1View := h3c3_exact_radius
    (show ψ (hCan1.base 0) ∈ Metric.ball (0 : Point) ρview from by
      rw [hCan10]
      exact Metric.ball_subset_ball (hδρ.trans htrView) hBall)
    hCan1A
  have hAffPBCan : IsCalibratedAffineObject Λ
      (calibratedAffineBasePullback hCan1.base (opToCalibratedAffine L2.srcObj)) :=
    (hAdmLS.2 hCan1.base s hCan1View.1 hCan1View.2.1 hCan1View.2.2.1 hCan1View.2.2.2.1).1
  obtain ⟨hTopB, _, hTopA, hBotA, hGerm⟩ :=
    hDoLit (opToCalibratedAffine Q11) (opToCalibratedAffine Q21) hTau1 SS gS
      (h3c3_exact_cal hQ11) (h3c3_exact_cal hQ21) hTau1C hTau1B hRec11 hRayS hRecRayS
      hCan1 hCan2 F s ρ₁ hCan1B hCan2B (Metric.ball_subset_ball hδLitLe hBall) hCan1A hCan2A
  have hTop0 : (h4CompAffHom (opToCalibratedAffine Q12) hCan1 hTau2).base 0 = x2 := congrFun hTopB 0
  have hTopHere := hDoTop (α₂ := α₂) (β₂ := β₂) (κS := κS) Q11 old11 hCan1
  dsimp only at hTopHere
  rw [hCan10] at hTopHere
  rcases hTopHere old12 old22 SS gS s hQ11 hRec11 hRayS hRecRayS hxW.1.1
      (Metric.ball_subset_ball hδTopLe hBall) hSky12 hSky22 hAffPBCan hCan1View hTopA with
    ⟨m1, n1, A11, A12, r11, r12, cCan1, hTauR, kPb, kTgt, CtrX, CtrPb, CtrT, Mtr,
      mT, nT, AT11, AT22, p1T, p2T, midT, cTop, kT1, kT2, CT1, CT2, hFromTop, hToTop,
      hTopPrefix, hTopBlock, hFromTopB, hFromTopV, hFromTopF, hFromTopC,
      hToTopB, hToTopV, hToTopI, hToTopC, hToTopCov, hTopGerm⟩
  rcases hTopPrefix with
    ⟨hA11, hA12, hR11, hR12L, hR12, hSkyLS, hNearLS, hSkyLT, hNearLT, hNearA12,
      hLift, hTauRC, hTauRB, hTauRestr, hCtrX, hCtrPb, hCtrT⟩
  have hLiftWide := h3c3_exact_widen_first hview1 hLift
  have hBotHere := hDoBot (β₂ := β₂) Q11 Q21 old11 old21 hTau1 hTauInv1 L1
    hQ11 hQ21 hTau1C hTau1B hTauInv1C hTauInv1B hL1 hCan2 SS gS s
  dsimp only at hBotHere
  rw [hCan20] at hBotHere
  rcases hBotHere old22 hRec11 hRayS hRecRayS (Metric.ball_subset_ball hδBotLe hBall) hCan2A with
    ⟨_, _, m2, n2, A21, A22, r21, r22, cCan2, mB, nB, AB11, AB22,
      p1B, p2B, midB, cBot, kB1, kB2, CB1, CB2, hFromBot, hToBot, hBotBlock,
      hFromBotB, hFromBotV, hFromBotF, hFromBotC, hToBotB, hToBotV, hToBotI, hToBotC,
      hToBotCov, hBotGerm⟩
  exact hCommon Λ Q11 Q12 Q21 Q22 old11 old21 x2 old12 old22 ρ₁ ρtr E φ ψ s
    L1 L2 hCan1 hCan2 hTau1 hTau2 hTop0 hQ11 hQ22 hSky22 hClock22 hTopA hBotA hGerm
    m1 n1 A11 A12 r11 r12 cCan1 hTauR kPb kTgt CtrX CtrPb CtrT Mtr
    mT nT AT11 AT22 p1T p2T midT cTop kT1 kT2 CT1 CT2
    ⟨⟨hA11, hA12, hR11, hR12L, hR12, hSkyLS, hNearLS, hSkyLT, hNearLT, hNearA12,
        hLiftWide, hTauRC, hTauRB, hTauRestr, hCtrX, hCtrPb, hCtrT⟩, hTopBlock⟩
    m2 n2 A21 A22 r21 r22 cCan2 mB nB AB11 AB22 p1B p2B midB cBot kB1 kB2 CB1 CB2
    hFromTop hToTop hFromBot hToBot hBotBlock
    hFromTopB hFromTopV hFromTopF hFromTopC hToTopB hToTopV hToTopI hToTopC hToTopCov hTopGerm
    hFromBotB hFromBotV hFromBotF hFromBotC hToBotB hToBotV hToBotI hToBotC hToBotCov hBotGerm

end ProjectiveTwistorEinsteinGerms.Cards
end
