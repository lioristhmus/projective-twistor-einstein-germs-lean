module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_aff_germ_cancellation_and_restriction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b2_moving_ref_germ_helpers_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3b3_moving_comp_props_and_root_swap_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c1a_ref_pullback_and_leg_nbhd_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c3_prescribed_nested_top_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3c3_saturated_refinement_inclusion_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_upper_s2_and_germ_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_6e_h3d_normalized_upper_path_v2


@[expose] public section

noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix Classical

/- Lift into the prescribed source of the fixed leg. Postcompose using that
very leg, then return the affine pin on the original objects. This is the
arbitrary-index form of the H3c3 upper path. -/
private lemma h3c3_top_cal {Λ : ℂ} {ι : Type} {O : IndependentOperatorTuple ι}
    (hO : IsIndependentOperatorObjectV2 Λ O) :
    IsCalibratedAffineObject Λ (opToCalibratedAffine O) :=
  hO.2.2.2.2.2.2.2.2.2.2.2.2.1

private abbrev H3c3TopAtlas {ι γ : Type} [Fintype γ]
    (O : IndependentOperatorTuple ι) (x : MPt) :=
  H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => O) (fun _ => x)
    (fun _ i q => ((q 0, q 1), (1 : ℂ)) ∈ O.modDom x i)

private def h3c3_top_retag_old {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {x y : MPt} (e : x = y)
    (old : H4OriginalRootAtEndpointV1 (α := α) O x) :
    H4OriginalRootAtEndpointV1 (α := α) O y :=
  Eq.ndrec (motive := fun u => H4OriginalRootAtEndpointV1 (α := α) O u) old e

private lemma h3c3_top_anchor_cast {ι κ α γ : Type} [Fintype κ] [Fintype α] [Fintype γ]
    {O : IndependentOperatorTuple ι} {B : IndependentOperatorTuple κ}
    {x y : MPt} (e : x = y) (r : κ → ι)
    (old : H4OriginalRootAtEndpointV1 (α := α) O x) (Ct : H3c3TopAtlas (γ := γ) B x)
    (h : j6eRefRootSliceAnchoredTo r old Ct) :
    j6eRefRootSliceAnchoredTo r (h3c3_top_retag_old e old) (e ▸ Ct) := by
  cases e
  exact h

private lemma h3c3_top_old_cancel {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {x y z : MPt} (e : x = y) (f : y = z)
    (old : H4OriginalRootAtEndpointV1 (α := α) O z) :
    h3c3_top_retag_old (e.trans f) (h3c3_top_retag_old e.symm (h3c3_top_retag_old f.symm old)) = old := by
  cases e
  cases f
  rfl

private lemma h3c3_top_old_inverse {ι α : Type} [Fintype α]
    {O : IndependentOperatorTuple ι} {x y : MPt} (e : x = y)
    (old : H4OriginalRootAtEndpointV1 (α := α) O y) :
    h3c3_top_retag_old e (h3c3_top_retag_old e.symm old) = old := by
  cases e
  rfl

private lemma h3c3_top_atlas_cast_trans {ι γ : Type} [Fintype γ]
    {O : IndependentOperatorTuple ι} {x y z : MPt} (e : x = y) (f : y = z)
    (Ct : H3c3TopAtlas (γ := γ) O x) :
    (f ▸ (e ▸ Ct) : H3c3TopAtlas (γ := γ) O z) = ((e.trans f) ▸ Ct) := by
  cases e
  cases f
  rfl

private lemma h3c3_top_flat {ι α : Type} [Fintype α] {m k : ℕ}
    {Q : IndependentOperatorTuple ι} {A : IndependentOperatorTuple (Fin m)}
    {r : Fin m → ι} {x : MPt}
    (old : H4OriginalRootAtEndpointV1 (α := α) Q x)
    (Cs : H3c3TopAtlas (γ := Fin k) A x)
    (hRef : IsOpFiniteRefinementV2 Q A r) (hAnc : j6eRefRootSliceAnchoredTo r old Cs) :
    Cs.flat x ((false, false), false) f1CalibratedConePt = A.coneFrame x := by
  rcases hAnc.2 with ⟨C, _, hAC, _, hflat, _⟩
  rw [hflat x, hAC.2.2.2.1 0, old.reference,
    hRef.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]

theorem S_j_6e_h3d_normalized_upper_path_v2_v1
    (hAff : T_h_4c2c_aff_germ_cancellation_and_restriction_v1)
    (h3a1 : T_j_6e_h3a1_moving_aff_nat_and_hom_bij_v1)
    (h3b1 : T_j_6e_h3b1_guarded_ref_restr_and_assoc_v1)
    (h3b2 : T_j_6e_h3b2_moving_ref_germ_helpers_v1)
    (h3b3 : T_j_6e_h3b3_moving_comp_props_and_root_swap_v1)
    (h3c1a : T_j_6e_h3c1a_ref_pullback_and_leg_nbhd_v1)
    (hNested : T_j_6e_h3c3_prescribed_nested_top_lift_v1)
    (hSatIncl : T_j_6e_h3c3_saturated_refinement_inclusion_v1)
    (hUpperData : T_j_6e_h3d_upper_s2_and_germ_v2) :
    T_j_6e_h3d_normalized_upper_path_v2 := by
  intro Λ i12 n22 α₀ β₀ κT _ _ _ Q12 Q22 oldS oldT hTau hTauInv L
    ST gT hN ρ₁ ρtr ρRay E φ ψ Waux hQ12 hQ22 hTauB hL hρtr
    hAdm12 hAdmLS hAdm22 hAdmLT hRayT hRecRayT hRayAdm hWaux h0aux hCone
  have hLS : IsIndependentOperatorObjectV2 Λ L.srcObj := hL.1
  have hLT : IsIndependentOperatorObjectV2 Λ L.tgtObj := hL.2.1
  have hLRS : IsOpFiniteRefinementV2 Q12 L.srcObj L.srcRef := hL.2.2.1
  have hLRT : IsOpFiniteRefinementV2 Q22 L.tgtObj L.tgtRef := hL.2.2.2.1
  have hLTail1 := hL.2.2.2.2.2.2.2.2.2.2
  have hFromLSB := hLTail1.1
  have hFromLSV := hLTail1.2.1
  have hFromLSF := hLTail1.2.2.1
  have hFromLSC := hLTail1.2.2.2.1
  have hLTail2 := hLTail1.2.2.2.2.2.2.2.2.2
  have hFromLTB : L.h_from_tgt.base = id := hLTail2.1
  have hFromLTV := hLTail2.2.1
  have hFromLTF := hLTail2.2.2.1
  have hFromLTC := hLTail2.2.2.2.1
  have hLTail3 := hLTail2.2.2.2.2.2.2.2.2.2
  have hLegB : L.cTo.affHom.base = hTau.base := hLTail3.2.2.2.2.2.2.1
  rcases hSatIncl Q12 L.srcObj L.srcRef L.h_from_src hQ12 hLS hLRS hFromLSB hFromLSV hFromLSF hFromLSC
    with ⟨hToS, hToSB, hToSV, hToSI, hToSC, hToSCov⟩
  rcases hSatIncl Q22 L.tgtObj L.tgtRef L.h_from_tgt hQ22 hLT hLRT hFromLTB hFromLTV hFromLTF hFromLTC
    with ⟨hToT, hToTB, hToTV, hToTI, hToTC, hToTCov⟩
  rcases h3a1.1.1 hToSC hToSB hFromLSC hFromLSB (hFromLSV.trans hToSV.symm) hAdm12 hAdmLS
    with ⟨WS, hWS, h0S, hPostS⟩
  rcases h3c1a.2 L hQ12 hQ22 hTauB hL
    with ⟨WL, hFL, hWLopen, h0L, hWL, hPbL, hPbLRef⟩
  rcases hUpperData.2 Q12 Q22 L.tgtObj L.tgtRef hToT L.h_from_tgt ST gT hN ρtr ρRay E φ ψ
    hQ22 hLT hLRT hToTB hToTV hToTI hToTC hFromLTB hFromLTV hFromLTC
    hρtr hAdm22 hAdmLT hRayT hRecRayT hRayAdm
    with ⟨WT, δ, hWT, h0T, hδ, hδρ, hDoUpper⟩
  have hCalLS := h3c3_top_cal hLS
  have hClock0 : ∀ᶠ u in 𝓝 (0 : MPt), h4MovingAffineClockAtV1 L.srcObj u :=
    hCalLS.2.2.2.2.1.mono (fun _ hu => hu.2.2.2.1)
  rcases _root_.mem_nhds_iff.mp hClock0 with ⟨WC, hWCsub, hWC, h0C⟩
  refine ⟨Waux ∩ WL ∩ (WS ∩ WC) ∩ WT, δ,
    ((hWaux.inter hWLopen).inter (hWS.inter hWC)).inter hWT,
    ⟨⟨⟨h0aux, h0L⟩, ⟨h0S, h0C⟩⟩, h0T⟩, hδ, hδρ, ?_⟩
  intro i11 α₁ α₂ β₂ κS _ _ _ _ Q11 old11 hCan
  dsimp only
  intro old12 old22 SS gS s hQ11 hRec11 hRayS hRecRayS hx hBall hSky12 hSky22 hAffPb hCanA hTopA
  let x2 := hCan.base 0
  let hTop := h4CompAffHom (opToCalibratedAffine Q12) hCan hTau
  let hInto := h4CompAffHom (opToCalibratedAffine Q12) hCan hToS
  have hTop0 : hTop.base 0 = x2 := by
    change hTau.base x2 = x2
    exact congrFun hTauB x2
  have hxL := hx.1.1.2
  have hLAt := hWL x2 hxL
  have hSkyLS := hLAt.1
  have hNearLS := hLAt.2.1
  have hSkyLT := hLAt.2.2.1
  have hNearLT := hLAt.2.2.2.1
  have hCal11 := h3c3_top_cal hQ11
  have hCanS := hPostS hCal11 le_rfl hCanA hx.1.2.1
  have hInto0 : hInto.base 0 = x2 := congrFun hCanS.1 0
  have hDom := (hWL 0 h0L).2.2.2.2.2.2.1
  have hCovAt0 := (hWL 0 h0L).2.2.2.2.2.1
  have hCovAtX := hLAt.2.2.2.2.2.1
  have hCovT0 := (hWL 0 h0L).2.2.2.2.2.2.2.1
  have hConeLS : L.srcObj.coneLocSys = Q12.coneLocSys :=
    hLRS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hFrameLS : L.srcObj.coneFrame = Q12.coneFrame :=
    hLRS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hConeAt := hCone x2 hx.1.1.1
  rw [← hConeLS, ← hFrameLS] at hConeAt
  have hClock : ∀ᶠ u in 𝓝 x2, h4MovingAffineClockAtV1 L.srcObj u :=
    Filter.mem_of_superset (hWC.mem_nhds hx.1.2.2) hWCsub
  let old12I : H4OriginalRootAtEndpointV1 (α := α₂) Q12 (hInto.base 0) := h3c3_top_retag_old hInto0.symm old12
  rcases hNested Q11 Q12 L.srcObj L.srcRef ρ₁ E φ ψ hInto s old11 old12I L.cTo.affHom.Vsrc
    hQ11 hQ12 hLS hLRS (hInto0.symm ▸ hNearLS) (hInto0.symm ▸ hSky12) (hInto0.symm ▸ hSkyLS)
    hCanS.2 (fun j => (hDom.1 j).1) (fun j => (hDom.1 j).2) hCovAt0
    (hInto0.symm ▸ hCovAtX) (hInto0.symm ▸ hClock) (hInto0.symm ▸ hConeAt)
    with ⟨m, n, A, B, rA, rB, hFromA, hToB, c, kS, kT, Cs, Ct, hc0I,
      hFirstRaw⟩
  have hA := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hB := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hrA := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hrB := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hrB12 := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hSkyBI := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hNearBI := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hNearB12I := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hSub := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hFirstRaw := hFirstRaw.2
  have hOver := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hFromAB := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hFromAV := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hFromAF := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hFromAC := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hToBB := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hToBV := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hToBI := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hToBC := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hCovBI := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hcBI := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hcS := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hInitialGerm := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hAnc11 := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hAnc12I := hFirstRaw.1
  have hFirstRaw := hFirstRaw.2
  have hFirstRaw := hFirstRaw.2
  have hFirstRaw := hFirstRaw.2
  have hRoot := hFirstRaw
  have hcB : c.affHom.base = hCan.base := hcBI.trans hCanS.1
  have hc0 : c.affHom.base 0 = x2 := hc0I.trans hInto0
  have hSkyB : h4HasLocalSkyModuleDataV1 B x2 := hInto0 ▸ hSkyBI
  have hNearB : h4IsOpRefinementNear L.srcObj B rB x2 := hInto0 ▸ hNearBI
  have hNearB12 : h4IsOpRefinementNear Q12 B (L.srcRef ∘ rB) x2 := hInto0 ▸ hNearB12I
  have hCovB : ∀ a b z j, AtlasInChart L.srcObj.OY (L.srcObj.Q x2 a b z) j →
      atlasCoord L.srcObj.phiY (L.srcObj.Q x2 a b z) j ∈ hToB.Vsrc j := hInto0 ▸ hCovBI
  have hCovS := hToSCov x2 hNearLS
  have hCal12 := h3c3_top_cal hQ12
  have hCalA := h3c3_top_cal hA
  have hCalB := h3c3_top_cal hB
  rcases h3b1.2.2.1.2.1 Q12 L.srcObj B L.srcRef rB x2 hToS hToB hQ12 hLS hB hLRS hrB hNearLS
    hToSB hToSV hToSI hToSC hCovS hToBB hToBV hToBI hToBC hCovB
    with ⟨hTo12, hTo12B, hTo12V, hTo12I, hTo12C, hCov12⟩
  let hPre := h4CompAffHom (opToCalibratedAffine Q11) hFromA hCan
  let hLocalA := h4CompAffHom (opToCalibratedAffine Q11) hFromA hInto
  have hPreA := h3a1.1.2 hCalA hCal11 hFromAC hFromAB hAdm12 le_rfl hCanA
  have hLocalAA := h3a1.1.2 hCalA hCal11 hFromAC hFromAB hAdmLS le_rfl hCanS.2
  have hPreLSA := hPostS hCalA le_rfl hPreA.2 (by rw [hPreA.1]; exact hx.1.2.1)
  have hAssoc := h3b1.2.1 hCalA hCal11 hCal12 hCalLS hFromAB hFromAC hCanA hToSB hToSC hCovS
  have hMidGerm := h3b3.2.2.2.1 hCalA hCalLS hCalB hLocalAA.2 hPreLSA.2 hToBC hToBB
    (by rw [hLocalAA.1]; exact hCovBI) hAssoc
  have hCollapse := h3b2.2.2.2.2.1 hA hQ12 hLS hB hLRS hrB hrB12
    (by rw [hPreA.1]; exact hSky12) (by rw [hPreA.1]; exact hSkyLS)
    (by rw [hPreA.1]; exact hSkyB) (by rw [hPreA.1]; exact hNearLS)
    (by rw [hPreA.1]; exact hNearB) (by rw [hPreA.1]; exact hNearB12)
    hToSB hToSV hToSI hToSC (by rw [hPreA.1]; exact hCovS)
    hToBB hToBV hToBI hToBC (by rw [hPreA.1]; exact hCovB)
    hTo12B hTo12V hTo12I hTo12C (by rw [hPreA.1]; exact hCov12) hPreA.2
  have hMUL := h3b3.1 (C₁ := opToCalibratedAffine A) (C₃ := opToCalibratedAffine B)
    (h₁₂ := hLocalA) (h₂₃ := hToB) hCalLS
    hLocalAA.2.2.2.2.2.2.2.1.1 hToBC.2.2.2.2.2.1.1
    (fun i y j hy hIn => (hLocalAA.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
    (fun j w k hw hIn => (hToBC.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
  have hMUM := h3b3.1 (C₁ := opToCalibratedAffine A) (C₃ := opToCalibratedAffine B)
    (h₁₂ := h4CompAffHom (opToCalibratedAffine Q12) hPre hToS) (h₂₃ := hToB) hCalLS
    hPreLSA.2.2.2.2.2.2.2.1.1 hToBC.2.2.2.2.2.1.1
    (fun i y j hy hIn => (hPreLSA.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
    (fun j w k hw hIn => (hToBC.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
  have hMUF := h3b3.1 (C₁ := opToCalibratedAffine A) (C₃ := opToCalibratedAffine B)
    (h₁₂ := hPre) (h₂₃ := hTo12) hCal12 hPreA.2.2.2.2.2.2.2.1.1 hTo12C.2.2.2.2.2.1.1
    (fun i y j hy hIn => (hPreA.2.2.2.2.2.2.2.2.2.2.2.2.1 i y j hy hIn).1)
    (fun j w k hw hIn => (hTo12C.2.2.2.2.2.2.2.2.2.2.1 j w k hw hIn).1)
  have hFirst := hAff.2.1.2.2 hCalA hCalB hMUL.1 hMUF.2 hInitialGerm.1
    (hAff.2.1.2.2 hCalA hCalB hMUM.1 hMUF.2 hMidGerm hCollapse)
  let old12C : H4OriginalRootAtEndpointV1 (α := α₂) Q12 (c.affHom.base 0) := h3c3_top_retag_old hc0I.symm old12I
  let CtC : H3c3TopAtlas (γ := Fin kT) B (c.affHom.base 0) := hc0I.symm ▸ Ct
  have hAnc12C := h3c3_top_anchor_cast hc0I.symm (L.srcRef ∘ rB) old12I Ct hAnc12I
  have hOld12 : h3c3_top_retag_old hc0 old12C = old12 := h3c3_top_old_cancel hc0I hInto0 old12
  have hInitialLift : j6eIsAnchoredRefLift Q11 Q12 A B rA (L.srcRef ∘ rB)
      ρ₁ E φ ψ hCan s x2 old11 old12 c := by
    have hAnc12 := h3c3_top_anchor_cast hc0 (L.srcRef ∘ rB) old12C CtC hAnc12C
    rw [hOld12] at hAnc12
    exact ⟨hcB, hcS, hSkyB, hNearB12, hc0,
      ⟨hFromA, hTo12, hFromAB, hFromAV, hFromAF, hFromAC, hTo12B, hTo12V, hTo12I,
        hTo12C, hCov12, hFirst, hcS⟩, kS, kT, Cs, CtC, hAnc11, hAnc12, hRoot⟩
  have hPbC : IsCalibratedAffineObject Λ
      (calibratedAffineBasePullback c.affHom.base (opToCalibratedAffine L.srcObj)) := hcB.symm ▸ hAffPb
  have hcAt : c.affHom.base 0 ∈ WL := hc0.symm ▸ hxL
  have hPbS := hPbL c.affHom.base hRoot.1.1 hcAt hPbC
  have hPbB := hPbLRef B rB c.affHom.base hB hrB hRoot.1.1 hcAt hPbC
    (hc0.symm ▸ hSkyB) (hc0.symm ▸ hNearB)
  have hBallTr : ψ x2 ∈ Metric.ball (0 : Point) ρtr := Metric.ball_subset_ball hδρ hBall
  have hFull : ∀ i j y, y ∈ L.srcObj.OY (rB i) (rB j) → y ∈ B.UY i →
      L.srcObj.phiY (rB i) (rB j) y ∈ B.UY j → y ∈ B.OY i j := by
    intro i j y hy hi hj
    rw [hOver i j]
    exact ⟨hy, hi, hj⟩
  let old22C : H4OriginalRootAtEndpointV1 (α := β₂) Q22 (c.affHom.base 0) := h3c3_top_retag_old hc0.symm old22
  have hSatC : ∀ (a b : Bool) (z : ℂ × ℂ), ∃ k : Fin L.n,
      let τ := L.tgtObj.modPatch k
      let p := L.tgtObj.Q 0 τ.1 τ.2 (p1p1Coord (a, b) τ z)
      (a ≠ τ.1 → z.1 ≠ 0) ∧ (b ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart L.tgtObj.OY p k ∧
      ((∃ a' b' z', AtlasSame L.tgtObj.OY L.tgtObj.phiY (L.tgtObj.Q (c.affHom.base 0) a' b' z') p) →
        atlasCoord L.tgtObj.phiY p k ∈ L.cTo.affHom.Vtgt k) := by
    intro a b z
    rcases hCovT0 a b z with ⟨k, h1, h2, hIn, hV⟩
    exact ⟨k, h1, h2, hIn, fun _ => hV⟩
  rcases hUpperData.1 L WL hFL A B rA rB c ρ₁ ρtr E φ ψ old11 old12C old22C Cs CtC
    hQ11 hQ12 hQ22 hA hB hrA hrB hFull hSub hTauB hL hWLopen h0L hWL hcAt
    hSatC (hc0.symm ▸ hSky12) (hc0.symm ▸ hSky22)
    (hc0.symm ▸ hSkyB) (hc0.symm ▸ hNearB) hPbS.1 hPbS.2 hPbB.1 hPbB.2
    (hc0.symm ▸ hBallTr) hAnc11 hAnc12C (h3c3_top_flat old11 Cs hrA hAnc11)
    (h3c3_top_flat old12C CtC hrB12 hAnc12C) hRoot
    with ⟨hTauR, hFromR, kPb, kTgt, CtrX, CtrPb, CtrT, Mtr,
      mF, nF, AF, BF, pA, pB, pMid, hFromFA, hToFB, cTop, kF1, kF2, CF1, CF2,
      hUpperRaw⟩
  have hTauRC := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hTauRB := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hFromRB := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hFromRV := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hFromRF := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hFromRC := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hRGerm := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hCtrX := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hCtrPb := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hCtrT := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hAF := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hBF := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hpA := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hpB := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hrAF := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hrBF := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hSkyBFC := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hNearBFC := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hFromFAB := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hFromFAV := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hFromFAF := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hFromFAC := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hToFBB := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hToFBV := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hToFBI := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hToFBC := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hCovFBC := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hTopS := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hTopBase := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hGuard := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hK := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hT := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hMod := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hLocalGerm := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hAncF1 := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hAncF2C := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hRootTop := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hMidA := hUpperRaw.1
  have hUpperRaw := hUpperRaw.2
  have hNearFBC := hUpperRaw
  have hSkyBF : h4HasLocalSkyModuleDataV1 BF x2 := hc0 ▸ hSkyBFC
  have hNearBF : h4IsOpRefinementNear Q22 BF (L.tgtRef ∘ pB) x2 := hc0 ▸ hNearBFC
  have hNearFB : h4IsOpRefinementNear L.tgtObj BF pB x2 := hc0 ▸ hNearFBC
  have hCovFB : ∀ a b z j, AtlasInChart L.tgtObj.OY (L.tgtObj.Q x2 a b z) j →
      atlasCoord L.tgtObj.phiY (L.tgtObj.Q x2 a b z) j ∈ hToFB.Vsrc j := hc0 ▸ hCovFBC
  rcases hDoUpper Q11 A B AF BF rA pA pB hFromA hFromFA hToFB hCan hTau hTauR c cTop SS gS s
    hQ11 hA hAF hBF hrA hpA hpB hrBF (hTop0.symm ▸ hSky22) (hTop0.symm ▸ hSkyLT)
    (hTop0.symm ▸ hSkyBF) (hTop0.symm ▸ hNearLT) (hTop0.symm ▸ hNearFB) (hTop0.symm ▸ hNearBF)
    (hToTCov _ (hTop0.symm ▸ hNearLT)) (hTop0.symm ▸ hCovFB)
    hFromAB hFromAV hFromAF hFromAC hFromFAB hFromFAV hFromFAF hFromFAC
    hToFBB hToFBV hToFBI hToFBC hRec11 hRayS hRecRayS hcB (hTauRB.trans hLegB) hcS
    (hTop0.symm ▸ hx.2) (hTop0.symm ▸ hBall) hMidA hTopA hLocalGerm
    with ⟨hFromOut, hToOut, hFromOutB, hFromOutV, hFromOutF, hFromOutC, hToOutB, hToOutV,
      hToOutI, hToOutC, hToOutCov, hAmbientGerm⟩
  have hOld22 : h3c3_top_retag_old hc0 old22C = old22 :=
    h3c3_top_old_inverse hc0 old22
  have hAncCtrX := h3c3_top_anchor_cast hc0 (L.srcRef ∘ rB) old12C CtrX hCtrX
  rw [hOld12] at hAncCtrX
  obtain ⟨hCtrT0, hAncCtrTC⟩ := hCtrT
  obtain ⟨hCF20, hAncCF2C⟩ := hAncF2C
  -- Reassociate the endpoint casts without changing either of the old atlases.
  have hAncCtrT := h3c3_top_anchor_cast hc0 L.tgtRef old22C (hCtrT0 ▸ CtrT) hAncCtrTC
  have hAncCF2 := h3c3_top_anchor_cast hc0 (L.tgtRef ∘ pB) old22C (hCF20 ▸ CF2) hAncCF2C
  rw [hOld22, h3c3_top_atlas_cast_trans hCtrT0 hc0 CtrT] at hAncCtrT
  rw [hOld22, h3c3_top_atlas_cast_trans hCF20 hc0 CF2] at hAncCF2
  have hTopEnd : hTop.base 0 = hCan.base 0 := hTop0
  have hToOutCovAt :
      ∀ a b z j, AtlasInChart Q22.OY (Q22.Q (hCan.base 0) a b z) j →
        atlasCoord Q22.phiY (Q22.Q (hCan.base 0) a b z) j ∈ hToOut.Vsrc j :=
    Eq.ndrec (motive := fun u =>
      ∀ (a b : Bool) (z : ℂ × ℂ) (j : Fin n22), AtlasInChart Q22.OY (Q22.Q u a b z) j →
        atlasCoord Q22.phiY (Q22.Q u a b z) j ∈ hToOut.Vsrc j) hToOutCov hTopEnd
  exact ⟨m, n, A, B, rA, rB, c, hTauR, kPb, kTgt, CtrX, CtrPb, CtrT, Mtr,
    mF, nF, AF, BF, pA, pB, pMid, cTop, kF1, kF2, CF1, CF2, hFromOut, hToOut,
    ⟨hA, hB, hrA, hrB, hrB12, hSkyLS, hNearLS, hSkyLT, hNearLT, hNearB, hInitialLift,
      hTauRC, hTauRB, ⟨hFromR, hFromRB, hFromRV, hFromRF, hFromRC, hRGerm⟩,
      ⟨hc0, hAncCtrX⟩, hCtrPb, ⟨hCtrT0.trans hc0, hAncCtrT⟩⟩,
    ⟨hAF, hBF, hpA, hpB, hrAF, hrBF, hSkyBF, hNearBF, hTopS.trans hcS, hTopBase,
      hGuard, hK, hT, hMod, hAncF1, ⟨hCF20.trans hc0, hAncCF2⟩, hRootTop⟩,
    hFromOutB, hFromOutV, hFromOutF, hFromOutC, hToOutB, hToOutV, hToOutI, hToOutC,
    hToOutCovAt, hAmbientGerm⟩


end ProjectiveTwistorEinsteinGerms.Cards
end
