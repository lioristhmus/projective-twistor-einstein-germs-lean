module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_calibrated_affine_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b2_moving_ref_germ_helpers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b3_moving_comp_props_and_root_swap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c3_upper_affine_germ_transport_v1

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma h3c3_germ_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private lemma h3c3_germ_radius {ι κ : Type}
    {C1 : CalibratedAffineTuple ι} {C2 : CalibratedAffineTuple κ}
    {ρ δ : ℝ} {E : Point → Matrix Index Index ℂ} {φ ψ : Point → Point}
    {h : CalibratedAffineHom ι κ} {s : FullSpinGroup.Spin}
    (hBall : ψ (h.base 0) ∈ Metric.ball (0 : Point) δ)
    (hPhysical : IsCalibratedAffinePhysicalArrow C1 C2 ρ E φ ψ h s) :
    IsCalibratedAffinePhysicalArrow C1 C2 δ E φ ψ h s :=
  ⟨hPhysical.1, hBall, hPhysical.2.2⟩

theorem S_j_6e_h3c3_upper_affine_germ_transport_v1_v1
    (h57 : T_5_7_calibrated_affine_equivalence_v1)
    (hAff : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (h3a1 : T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1)
    (h3b1 : T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1)
    (h3b2 : T_j_6e_h3b2_moving_ref_germ_helpers_v1)
    (h3b3 : T_j_6e_h3b3_moving_comp_props_and_root_swap_v1) :
    T_j_6e_h3c3_upper_affine_germ_transport_v1 := by
  intro Λ n12 n22 nM κT _ Q12 Q22 M rM hToM hFromM ST gT hN ρ ρRay E φ ψ
    hQ22 hM hrM hToMB hToMV hToMI hToMC hFromMB hFromMV hFromMC hρ hAdm22 hAdmM
    hRayObjT hRayRecT hRayAdm
  have hCal22 := h3c3_germ_cal hQ22
  have hCalM := h3c3_germ_cal hM
  have hRecM := h3b2.2.2.1 hρ hAdmM
  rcases h3a1.1.1 hToMC hToMB hFromMC hFromMB (hFromMV.trans hToMV.symm)
      hAdm22 hAdmM with ⟨W, hWo, h0W, hPostM⟩
  rcases h57.2.1.2 Λ (Fin nM) κT (inferInstance : Fintype κT) _ ST gT
      hCalM hRecM hRayObjT hRayRecT hN ρRay E φ ψ hRayAdm with
    ⟨ρM, hρM, _, _, hEquivM, _⟩
  let δ := min ρ ρM
  have hδ : 0 < δ := lt_min hρ hρM
  refine ⟨W, δ, hWo, h0W, hδ, min_le_left _ _, ?_⟩
  intro n11 m1 n1 mF nF κS _ Q11 A B AF BF rA pA pB
    hFromA hFromFA hToFB hCan hTau hTauR c1 cTop SS gS s
  dsimp only
  intro hQ11 hA hAF hBF hrA hpA hpB hrF hSky22 hSkyM hSkyBF hNearM hNearFB hNearBF
    hCovM hCovFB hFromAB hFromAV hFromAF hFromAC hFromFAB hFromFAV hFromFAF hFromFAC
    hToFBB hToFBV hToFBI hToFBC hRec11 hRayObjS hRayRecS hc1B hTauRB hc1S
    hxW hBall hMidPhysical hTopPhysical hLocalGerm
  let hMid := h4CompAffHom (opToCalibratedAffine B) c1.affHom hTauR
  let hTop := h4CompAffHom (opToCalibratedAffine Q12) hCan hTau
  let x2 := hTop.base 0
  have hMidB : hMid.base = hTop.base := by
    change (fun u => hTauR.base (c1.affHom.base u)) = (fun u => hTau.base (hCan.base u))
    rw [hTauRB, hc1B]
  have hCal11 := h3c3_germ_cal hQ11
  have hCalA := h3c3_germ_cal hA
  have hCalAF := h3c3_germ_cal hAF
  have hCalBF := h3c3_germ_cal hBF
  rcases h3b1.2.2.1.1 Q11 A AF rA pA hFromA hFromFA hQ11 hA hAF hrA hpA
      hFromAB hFromAV hFromAF hFromAC hFromFAB hFromFAV hFromFAF hFromFAC with
    ⟨hFromF, hFromFB, hFromFV, hFromFF, hFromFC⟩
  rcases h3b1.2.2.1.2.1 Q22 M BF rM pB x2 hToM hToFB hQ22 hM hBF hrM hpB hNearM
      hToMB hToMV hToMI hToMC hCovM hToFBB hToFBV hToFBI hToFBC hCovFB with
    ⟨hToF, hToFBasis, hToFV, hToFI, hToFC, hCovF⟩
  have hMidS : IsCalibratedAffinePhysicalArrow (opToCalibratedAffine A)
      (opToCalibratedAffine M) ρ E φ ψ hMid s := hc1S ▸ hMidPhysical
  let hLocal := h4CompAffHom (opToCalibratedAffine A) hFromFA hMid
  let hOrig := h4CompAffHom (opToCalibratedAffine Q11) hFromF hTop
  let hOrigM := h4CompAffHom (opToCalibratedAffine Q22) hOrig hToM
  have hLocalA := h3a1.1.2 hCalAF hCalA hFromFAC hFromFAB hAdmM le_rfl hMidS
  have hOrigA := h3a1.1.2 hCalAF hCal11 hFromFC hFromFB hAdm22 le_rfl hTopPhysical
  have hOrigMA := hPostM hCalAF le_rfl hOrigA.2 (by rw [hOrigA.1]; exact hxW)
  have hLocalB : hLocal.base = hTop.base := hLocalA.1.trans hMidB
  have hOrigMB : hOrigM.base = hTop.base := hOrigMA.1.trans hOrigA.1
  have hRecAF := h3b2.2.1 hCalAF hCal11 hRec11 hFromFC hFromFB
  have hLocalShort := h3c3_germ_radius
    (show ψ (hLocal.base 0) ∈ Metric.ball (0 : Point) δ from by rw [hLocalB]; exact hBall)
    hLocalA.2
  have hOrigMShort := h3c3_germ_radius
    (show ψ (hOrigM.base 0) ∈ Metric.ball (0 : Point) δ from by rw [hOrigMB]; exact hBall)
    hOrigMA.2
  have hAgree := ((hEquivM (Fin mF) κS (inferInstance : Fintype κS)
      (opToCalibratedAffine AF) SS gS hCalAF hRecAF hRayObjS hRayRecS δ hδ
      (min_le_right ρ ρM)).2.1 hLocal hOrigM s s hLocalShort hOrigMShort
      (Filter.EventuallyEq.of_eq (hLocalB.trans hOrigMB.symm)) rfl).1
  have hMoved := h3b3.2.2.2.1 hCalAF hCalM hCalBF hLocalA.2 hOrigMA.2 hToFBC hToFBB
    (by rw [hLocalB]; exact hCovFB) hAgree
  have hCollapsed := h3b2.2.2.2.2.1 hAF hQ22 hM hBF hrM hpB hrF
    (by rw [hOrigA.1]; exact hSky22)
    (by rw [hOrigA.1]; exact hSkyM)
    (by rw [hOrigA.1]; exact hSkyBF)
    (by rw [hOrigA.1]; exact hNearM)
    (by rw [hOrigA.1]; exact hNearFB)
    (by rw [hOrigA.1]; exact hNearBF)
    hToMB hToMV hToMI hToMC (by rw [hOrigA.1]; exact hCovM)
    hToFBB hToFBV hToFBI hToFBC (by rw [hOrigA.1]; exact hCovFB)
    hToFBasis hToFV hToFI hToFC (by rw [hOrigA.1]; exact hCovF) hOrigA.2
  have hMU_local := h3b3.1 (C₁ := opToCalibratedAffine AF)
      (C₃ := opToCalibratedAffine BF) (h₁₂ := hLocal) (h₂₃ := hToFB)
    hCalM hLocalA.2.2.2.2.2.2.2.1.1 hToFBC.2.2.2.2.2.1.1
    (fun i y j hy hIn => (hLocalA.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
    (fun j w k hw hIn => (hToFBC.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
  have hMU_mid := h3b3.1 (C₁ := opToCalibratedAffine AF)
      (C₃ := opToCalibratedAffine BF) (h₁₂ := hOrigM) (h₂₃ := hToFB)
    hCalM hOrigMA.2.2.2.2.2.2.2.1.1 hToFBC.2.2.2.2.2.1.1
    (fun i y j hy hIn => (hOrigMA.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
    (fun j w k hw hIn => (hToFBC.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
  have hMU_final := h3b3.1 (C₁ := opToCalibratedAffine AF)
      (C₃ := opToCalibratedAffine BF) (h₁₂ := hOrig) (h₂₃ := hToF)
    hCal22 hOrigA.2.2.2.2.2.2.2.1.1 hToFC.2.2.2.2.2.1.1
    (fun i y j hy hIn => (hOrigA.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
    (fun j w k hw hIn => (hToFC.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
  refine ⟨hFromF, hToF, hFromFB, hFromFV, hFromFF, hFromFC, hToFBasis, hToFV, hToFI, hToFC,
    hCovF, ?_, hLocalGerm.2.trans hc1S⟩
  exact hAff.2.1.2.2 hCalAF hCalBF hMU_local.1 hMU_final.2 hLocalGerm.1
    (hAff.2.1.2.2 hCalAF hCalBF hMU_mid.1 hMU_final.2 hMoved hCollapsed)

end ProjectiveTwistorEinsteinGerms.Cards
end
