module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b2_moving_ref_germ_helpers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b4_moving_bottom_path_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c3_bottom_half_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3c3_bot_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3c3_bot_radius {ι κ : Type}
    {C : CalibratedAffineTuple ι} {D : CalibratedAffineTuple κ}
    {ρ δ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hBall : ψ (h.base 0) ∈ Metric.ball (0 : Point) δ)
    (hPhysical : IsCalibratedAffinePhysicalArrow C D ρ E φ ψ h s) :
    IsCalibratedAffinePhysicalArrow C D δ E φ ψ h s :=
  ⟨hPhysical.1, hBall, hPhysical.2.2⟩

private abbrev H3c3BotAtlas {ι γ : Type} [Fintype γ]
    (O : IndependentOperatorTuple ι) (x : MPt) :=
  H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ => x)
    (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x i)

private lemma h3c3_bot_anchor_cast {ι κ α γ : Type} [Fintype κ] [Fintype α] [Fintype γ]
    {O : IndependentOperatorTuple ι} {B : IndependentOperatorTuple κ}
    {x y : MPt} (e : y = x) (r : κ → ι)
    (old : H4OriginalRootAtEndpointV1 (α := α) O x) (Ct : H3c3BotAtlas (γ := γ) B x)
    (h : j6eRefRootSliceAnchoredTo r old Ct) :
    j6eRefRootSliceAnchoredTo r old (e ▸ (e.symm ▸ Ct)) := by
  cases e
  exact h

theorem S_j_6e_h3c3_bottom_half_v1_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (h3a1 : T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1)
    (h3b2 : T_j_6e_h3b2_moving_ref_germ_helpers_v1)
    (h3b4 : T_j_6e_h3b4_moving_bottom_path_v1) :
    T_j_6e_h3c3_bottom_half_v1 := by
  intro Λ n22 κT _ Q22 ST gT hN ρtr ρRay E φ ψ W22 f22
    hQ22 hρtr hAdm22 hRayT hRecRayT hRayAdm hW22 h022 hData hFan
  have hCal22 := h3c3_bot_cal hQ22
  have hRec22 := h3b2.2.2.1 hρtr hAdm22
  obtain ⟨ρT, hρT, _, _, hEquiv22, _⟩ :=
    h57.2.1.2 Λ (Fin n22) κT (inferInstance : Fintype κT)
      (opToCalibratedAffine Q22) ST gT hCal22 hRec22 hRayT hRecRayT
      hN ρRay E φ ψ hRayAdm
  have hPre : φ ⁻¹' W22 ∈ 𝓝 (0 : Point) :=
    hAdm22.1.2.2.1.continuousAt.preimage_mem_nhds
      (by rw [hAdm22.1.2.2.2.1]; exact hW22.mem_nhds h022)
  obtain ⟨ρW, hρW, hBallW⟩ := Metric.mem_nhds_iff.mp hPre
  let δ := min ρtr (min ρT ρW)
  have hδ : 0 < δ := lt_min hρtr (lt_min hρT hρW)
  have hδT : δ ≤ ρT := (min_le_right _ _).trans (min_le_left _ _)
  have hδW : δ ≤ ρW := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, min_le_left _ _, ?_⟩
  intro n11 n21 α₁ β₁ β₂ κS _ _ _ _ Q11 Q21 old11 old21 hTau hTauInv L
    hQ11 hQ21 hTauC hTauB hTauInvC hTauInvB hL hCan SS gS s
  dsimp only
  intro old22 hRec11 hRayS hRecRayS hBall hCanA
  let x2 := hCan.base 0
  have hx22 : x2 ∈ W22 := by
    have hφψ : φ (ψ x2) = x2 := hCanA.2.2.1
    rw [← hφψ]
    exact hBallW (Metric.ball_subset_ball hδW hBall)
  have hCal11 := h3c3_bot_cal hQ11
  have hCal21 := h3c3_bot_cal hQ21
  have hBotA := h3a1.1.2 hCal11 hCal21 hTauC hTauB hAdm22 le_rfl hCanA
  obtain ⟨hSky22, hClock22, _, _, _⟩ := hData x2 hx22
  rcases h3b4 Λ Q11 Q21 Q22 old11 old21 hTau hTauInv L gT hN ρtr E φ ψ hCan s x2 old22 W22 f22
    hQ11 hQ21 hQ22 hTauC hTauB hTauInvC hTauInvB hL
    hρtr hAdm22 hW22 hx22 hSky22 hClock22
    (fun x hx => (hData x hx).2.2) hFan rfl hCanA hBotA.2
    (fun Ob hFrom h1 h2 hOb hFromC hFromB hA1 hA2 hB1 hB2 => by
      have hCalOb := h3c3_bot_cal hOb
      have hRecOb := h3b2.2.1 hCalOb hCal11 hRec11 hFromC hFromB
      exact ((hEquiv22 _ κS (inferInstance : Fintype κS) (opToCalibratedAffine Ob) SS gS
          hCalOb hRecOb hRayS hRecRayS δ hδ hδT).2.1 h1 h2 s s
        (h3c3_bot_radius (by rw [hB1]; exact hBall) hA1)
        (h3c3_bot_radius (by rw [hB2]; exact hBall) hA2)
        (Filter.EventuallyEq.of_eq (hB1.trans hB2.symm)) rfl).1)
    with ⟨mC, nC, QC21, QC22, r1, r2, cCan,
      mB, nB, QB11, QB22, p1, p2, pMid, hFrom, hTo, cBot, kS, kT, Cs, Ct0, hBot0,
      hQC21, hQC22, hRefLC, hRefC21, hRefC22, hAnchCan,
      hQB11, hQB22, hRefLB, hRefB11, hRefCB, hRefB22, hSkyB, hNearB,
      hFromB, hFromV, hFromF, hFromC, hToB, hToV, hToI, hToC, hCovB,
      hBotBase, hBotSpin, hGuard, hK, hT, hMod, hBotGerm, hAncS, hAncT, hRootB, _⟩
  let Ct : H3c3BotAtlas (γ := Fin kT) QB22 (cBot.affHom.base 0) := hBot0.symm ▸ Ct0
  exact ⟨hBotA.1, hBotA.2,
    mC, nC, QC21, QC22, r1, r2, cCan, mB, nB, QB11, QB22, p1, p2, pMid, cBot, kS, kT, Cs, Ct, hFrom, hTo,
    ⟨hQC21, hQC22, hRefLC, hRefC21, hRefC22, hAnchCan, hQB11, hQB22, hRefLB, hRefCB,
      hRefB11, hRefB22, hSkyB, hNearB, hBotSpin, hBotBase, hGuard, hK, hT, hMod, hAncS,
      ⟨hBot0, h3c3_bot_anchor_cast hBot0 (r2 ∘ p2) old22 Ct0 hAncT⟩, hRootB⟩,
    hFromB, hFromV, hFromF, hFromC, hToB, hToV, hToI, hToC, hCovB, hBotGerm⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
