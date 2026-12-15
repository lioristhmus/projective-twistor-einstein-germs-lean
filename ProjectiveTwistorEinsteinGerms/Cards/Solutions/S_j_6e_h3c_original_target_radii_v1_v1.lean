module
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_refined_normal_chart_admissibility_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h4e_cal_pullback_adm_radius_restrict_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c_original_target_radii_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3c_target_recovery_congr {ι : Type} {C : CalibratedAffineTuple ι} {g₁ g₂ : MetricField}
    (hRec : CalibratedAffineRecovers C g₁) (hEq : g₂ =ᶠ[𝓝 (0 : Point)] g₁) :
    CalibratedAffineRecovers C g₂ := by
  refine ⟨fun p q => (hRec.1 p q).congr (hEq.mono fun x hx => by simp [hx]), ?_⟩
  filter_upwards [hEq, hRec.2] with x hx hR
  simpa [hx] using hR

private lemma h3c_target_leg_fields {Λ : ℂ} {ι κ α β : Type} [Fintype α] [Fintype β]
    {O : IndependentOperatorTuple ι} {Q : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {g : CalibratedAffineHom κ ι}
    {oldO : H4OriginalRootAtEndpointV1 (α := α) O 0}
    {oldQ : H4OriginalRootAtEndpointV1 (α := β) Q 0}
    {L : J6eFixedMarkLegData Λ O Q} (hL : IsValidJ6eFixedMarkLegData Λ O Q h g oldO oldQ L) :
    IsIndependentOperatorObjectV2 Λ L.srcObj ∧ IsIndependentOperatorObjectV2 Λ L.tgtObj ∧
    IsCalibratedAffineComparison (opToCalibratedAffine L.srcObj) (opToCalibratedAffine O) L.h_from_src ∧
    L.h_from_src.base = id ∧
    IsCalibratedAffineComparison (opToCalibratedAffine L.tgtObj) (opToCalibratedAffine Q) L.h_from_tgt ∧
    L.h_from_tgt.base = id := by
  have hs := hL.2.2.2.2.2.2.2.2.2.2
  rcases hs with ⟨hFromSBase, _, _, hFromS, _, _, _, _, _, hFromTBase, _, _, hFromT, _⟩
  exact ⟨hL.1, hL.2.1, hFromS, hFromSBase, hFromT, hFromTBase⟩

theorem S_j_6e_h3c_original_target_radii_v1_v1
    (hAdm : T_j_6e_h4e_refined_normal_chart_admissibility_v1)
    (hResize : T_j_6e_h4e_cal_pullback_adm_radius_restrict_v1) :
    T_j_6e_h3c_original_target_radii_v1 := by
  intro Can1 Can2 β1 β2 Λ ι₂ α₂ _ O₂ root₂ hO₂ B12 B22 M12 M22 hM12 hM22 hB12 hB22
    hTau2 hTauInv2 L hTauValid
  obtain ⟨_, _, hL⟩ := hTauValid
  have hG : B22.gE =ᶠ[𝓝 (0 : Point)] B12.gE := hB12.2.1 B22.gE hB22.1
  have hRecO := h3c_target_recovery_congr hB12.1 hM12.1
  have hRec12 := h3c_target_recovery_congr hM12.2.2.2.2.1 hM12.1
  have hRec22 := h3c_target_recovery_congr hM22.2.2.2.2.1 (hM12.1.trans hG.symm)
  have hQ12 : IsIndependentOperatorObjectV2 Λ M12.Q_can := hM12.2.2.1.2.2.2.2.2.2.1
  have hQ22 : IsIndependentOperatorObjectV2 Λ M22.Q_can := hM22.2.2.1.2.2.2.2.2.2.1
  obtain ⟨hLsrc, hLtgt, hLfromS, hLfromSB, hLfromT, hLfromTB⟩ := h3c_target_leg_fields hL
  obtain ⟨_, _, hBL, _⟩ :=
    hB22.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hBsrc, hBtgt, hBfromS, hBfromSB, hBfromT, hBfromTB⟩ := h3c_target_leg_fields hBL
  have hB12tail :=
    hB12.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hρ₁ : 0 < B12.data.ρ_O := hB12tail.2.2.2.2.2.1
  obtain ⟨rLS, hrLS, _, _, hAdm12, hAdmLS⟩ :=
    hAdm M12 M12.Q_can L.srcObj L.h_from_src hM12 hQ12 hLsrc hRec12 hLfromS hLfromSB
  obtain ⟨rLT, hrLT, _, _, hAdm22, hAdmLT⟩ :=
    hAdm M12 M22.Q_can L.tgtObj L.h_from_tgt hM12 hQ22 hLtgt hRec22 hLfromT hLfromTB
  obtain ⟨rBS, hrBS, _, _, hAdmO, hAdmBS⟩ :=
    hAdm M12 O₂ B22.data.betaLeg.srcObj B22.data.betaLeg.h_from_src hM12 hO₂ hBsrc hRecO hBfromS hBfromSB
  obtain ⟨rBT, hrBT, _, _, _, hAdmBT⟩ :=
    hAdm M12 M22.Q_can B22.data.betaLeg.tgtObj B22.data.betaLeg.h_from_tgt hM12 hQ22 hBtgt hRec22 hBfromT hBfromTB
  let rView := min rLS B12.data.ρ_O
  let rB := min rBS rBT
  let rTr := min rView (min rLT rB)
  have hView : 0 < rView := lt_min hrLS hρ₁
  have hTr : 0 < rTr := lt_min hView (lt_min hrLT (lt_min hrBS hrBT))
  have hTrView : rTr ≤ rView := min_le_left _ _
  have hViewLS : rView ≤ rLS := min_le_left _ _
  have hTrLT : rTr ≤ rLT := (min_le_right _ _).trans (min_le_left _ _)
  have hTrB : rTr ≤ rB := (min_le_right _ _).trans (min_le_right _ _)
  have hTrBS : rTr ≤ rBS := hTrB.trans (min_le_left _ _)
  have hTrBT : rTr ≤ rBT := hTrB.trans (min_le_right _ _)
  exact ⟨rView, rTr, hTr, hTrView, min_le_right _ _,
    hResize hAdm12 hView hViewLS, hResize hAdmLS hView hViewLS,
    hResize hAdm22 hTr hTrLT, hResize hAdmLT hTr hTrLT,
    hResize hAdmO hTr hTrBS, hResize hAdmBS hTr hTrBS, hResize hAdmBT hTr hTrBT⟩

end ProjectiveTwistorEinsteinGerms.Cards
end
