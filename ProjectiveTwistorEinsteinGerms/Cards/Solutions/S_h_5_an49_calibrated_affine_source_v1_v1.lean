module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_an49_calibrated_affine_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_an49_clock_readout_supply_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_generated_ray_at_one_bridge_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_contact_dual_calibration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_an49_affine_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_7_d78_projective_jet_and_root_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_an49_stored_affine_at_clock_frame_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set Metric Filter
open scoped Topology

private theorem h5ClockChartMaps (P : GenerationPresentation) (D : GenerationDomains)
    (Y : StoredRayTuple ℂ) (S₀ S : RayTuple K5Chart)
    (hG : IsStoredRayGeometry D Y S) (hN : IsLaunchChartNormalization P D Y S₀ S)
    (Λ : ℂ) (hObj : IsRayObjectT Λ S₀) :
    ∀ i, ∀ z ∈ D.chart i, storedMoser Y i false z ∈ S₀.1 i := by
  rcases S₀ with ⟨U₀, O₀, φ₀, α₀, c₀, Q₀, G₀, H₀, I₀, Y₀, T₀⟩
  rcases S with ⟨U,O,φ,α,c,Q,G,H,I,Ysec,Tr⟩
  intro i z hz
  have hU : U = D.chart := hG.1
  have hA : IsHoloAtlas 5 U O φ := hG.2.2.2.2.2.2.2.1
  have hz' : z ∈ O i i := by rwa [(hA.2.2.1 i).1, hU]
  have hw := (hN.2.1 i i z hz').1
  have hA₀ : IsHoloAtlas 5 U₀ O₀ φ₀ := hObj.1.1.1
  rwa [(hA₀.2.2.1 i).1] at hw

theorem S_h_5_an49_calibrated_affine_source_v1_v1
    (hSupply : T_h_5_an49_clock_readout_supply_v1)
    (hGen : T_2_4_generated_ray_at_one_bridge_v1)
    (hDual : T_8_1_contact_dual_calibration_v1)
    (hClock : T_h_5_an49_affine_comparison_v1)
    (h57 : T_5_7_d78_projective_jet_and_root_v1)
    (hRead : T_h_5_an49_stored_affine_at_clock_frame_v1) :
    T_h_5_an49_calibrated_affine_source_v1 := by
  intro Tc Tb Tin hTc hTb hTin P hP k a ha W h61
  obtain ⟨B, ℓ, ℓMax, K, Cc, ρX, ρ, cu, hBTc, hU, hShrink, hTrace⟩ :=
    hSupply Tc Tb Tin hTc hTb hTin P hP k a ha W h61
  refine ⟨B, ℓ, ℓMax, K, Cc, hBTc, hU, hShrink, ?_⟩
  intro p hp S Y Tclock
  have hW := h61.2.2.2.2.1
  have h1B : (1 : ℂ) ∈ closedBall 0 B.Tc := by
    rw [hBTc]
    simpa only [Metric.mem_closedBall, dist_zero_right, norm_one] using hTc.le
  obtain ⟨hComplete, hCmp, hTr⟩ := hTrace p hp 1 h1B
  have hWsub : B.Tc < W.Tb := hU.1.2.2.2.1
  have h1W : (1 : ℂ) ∈ closedBall 0 W.Tb := closedBall_subset_closedBall hWsub.le h1B
  have hpBase := hU.1.1.2.2 hp
  have hPhys := (hW.2.2.2.2.2 p hpBase 1 h1W).2.2.2.2.2.2.2.2.1
  have hData := hU.1.2.2.2.2.2.2.2.2 p hp 1 h1B
  have hMap := h5ClockChartMaps P B.D Y (W.ray p 1) S hData.2.2.2.2.1 hData.2.2.1 _ hPhys
  obtain ⟨hObj, _, _, g, hg, _, hEin, _, _, _, _, _, hPlus, hMinus, _⟩ := hGen.1 P k a W B ha hW hU.1 p hp
  obtain ⟨V, Tcal, hCal, hV⟩ := (hDual.2.1 (a.label p) K5Chart inferInstance S hObj).1
  have hCalClock : IsContactDualTranslation S V Tclock :=
    (hClock P a W B p hW hU.1 hp hComplete hCmp hMap V Tcal hCal).1
  have hLift := h57.2.2.2.1 (a.label p) K5Chart inferInstance S hObj g hg V Tclock hCalClock
  have hA := hRead P a W B p hW hU.1 hp hComplete ρX ρ (cu p 1) hTr
  change RayRecoversT S g at hg
  generalize hS : S = S' at hCalClock hg hV hLift ⊢
  rcases S' with ⟨U,O,φ,α,c,Q,G,H,I,Ysec,Tr⟩
  have hBS : B.ray p 1 = (U,O,φ,α,c,Q,G,H,I,Ysec,Tr) := hS
  rw [hBS] at hA
  obtain ⟨V', C, hVsub, hV', hCU, hCO, hφ, hα, hc, he, hβ, hQ, hQnear,
    hObjC, hRecC, hMoves, hShift, hTau⟩ := hLift hV
  refine ⟨V, C, g, hCalClock, hObjC, hRecC, hg, hEin, hPlus, hMinus, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, hφ, hα, hc, he, hβ, hQ, hQnear, hMoves, hShift, hTau⟩
    · intro i
      rw [hCU]
      exact hVsub i
    · intro ab1 ab2 z i hz
      rw [hCU]
      exact hV' ab1 ab2 z i hz
    · rwa [hCU]
  · apply hA C
    refine ⟨?_, hφ, hc, ?_⟩
    · rwa [hCU]
    · intro i j z hz
      have hTC : ∀ l w, Tclock l w = (an20ChartUnit Y l w)⁻¹ • Tr l w := by
        intro l w
        change (an20ChartUnit Y l w)⁻¹ • S.2.2.2.2.2.2.2.2.2.2 l w = _
        rw [hS]
      simpa only [hTC] using (hMoves i j z hz).2

end ProjectiveTwistorEinsteinGerms.Cards
end
