module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_recenter_valid_helper_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_recenter_and_spin_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_moving_recenter_gluing_and_unit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_actual_slice_sheaf_module_maps_v1

/-!
# Proof of S2 Helper C1 (`T_h_4c2c_moving_recenter_valid_helper_v1`)
Slim 3-seed assembly of Clause (1) of S2 with decoupled moved-sky chart-coverage validity for `c2_rec`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma c1_c2_rec_valid {Lam : ℂ} {ι₂ ι₃ α₂ α₃ α₂₀ α₃₀ : Type}
    [Fintype α₂] [Fintype α₃] [Fintype α₂₀] [Fintype α₃₀]
    {O2 : IndependentOperatorTuple ι₂} {O3 : IndependentOperatorTuple ι₃}
    {rho3 : ℝ} {E3 : Point → Matrix Index Index ℂ} {phi3 psi3 : Point → Point}
    {f1 : MPt → MPt} {c2 : OpPhysicalComparison ι₂ ι₃} {K_AB : FullSpinGroup.Spin}
    {r2₀ : MPt → ι₂ → H3ModQ → Prop} {r3₀ : MPt → ι₃ → H3ModQ → Prop}
    {r2x : MPt → ι₂ → H3ModQ → Prop} {r3x : MPt → ι₃ → H3ModQ → Prop}
    (hSheaf : T_h_4c2c_actual_slice_sheaf_module_maps_v1)
    {C2_0 : H1SlitProjectiveCalibrationAtlasV1 (α := α₂₀) (fun _ => O2) (fun _ => (0 : MPt)) r2₀}
    {C3_y3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃₀) (fun _ => O3)
      (fun _ => c2.affHom.base 0) r3₀}
    {C2_pb : H1SlitProjectiveCalibrationAtlasV1 (α := α₂)
      (fun _ : MPt => h4ReindexPointV1 O2 f1) (fun _ => (0 : MPt))
      (fun _ j q => r2x (f1 0) j q)}
    {C3_x3 : H1SlitProjectiveCalibrationAtlasV1 (α := α₃) (fun _ => O3)
      (fun _ => c2.affHom.base (f1 0)) r3x}
    (hf1Cont : ContinuousAt f1 0)
    (hO2_pb : IsIndependentOperatorObjectV2 Lam (h4ReindexPointV1 O2 f1))
    (hO3 : IsIndependentOperatorObjectV2 Lam O3)
    (hLoc2pb : h4HasLocalSkyModuleDataV1 (h4ReindexPointV1 O2 f1) 0)
    (hLoc3x : h4HasLocalSkyModuleDataV1 O3 (c2.affHom.base (f1 0)))
    (hc2 : IsRootedOpPhysicalComparisonV1 O2 O3 rho3 E3 phi3 psi3 c2 C2_0 C3_y3)
    (hg2_pb_arr : IsCalibratedAffinePhysicalArrow
      (opToCalibratedAffine (h4ReindexPointV1 O2 f1)) (opToCalibratedAffine O3)
      rho3 E3 phi3 psi3 { c2.affHom with base := fun u => c2.affHom.base (f1 u) } K_AB)
    (M2 : h4HasSliceGluedModuleMapsV1 (h4ReindexPointV1 O2 f1) O3
      { c2.affHom with base := fun u => c2.affHom.base (f1 u) } c2.kOp c2.TOp C2_pb C3_x3)
    (hSlitM2 : ∀ R : H4RootedPhysicalSliceWindowV1
        (h := { c2.affHom with base := fun u => c2.affHom.base (f1 u) })
        (k := c2.kOp) C2_pb C3_x3,
      h4GluedSliceWindowSlitMarkComparisonV1 R (Classical.choose (Classical.choose_spec M2)))
    {W_hF2 : Set MPt} {hF2 : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ}
    (hWhF2o : IsOpen W_hF2) (hx2_hF2 : f1 0 ∈ W_hF2)
    (hWhF2sub : ∀ x ∈ W_hF2,
      O2.coneFrame x ≠ 0 ∧ O3.coneFrame (c2.affHom.base x) ≠ 0 ∧
      f1IsConeLocalSystemIso (O3.coneLocSys (c2.affHom.base x)) (O2.coneLocSys x) (hF2 x) ∧
      hF2 x ((false, false), false) f1CalibratedConePt * O2.coneFrame x =
        O3.coneFrame (c2.affHom.base x))
    (hCovSrcAll : ∀ ab1 ab2 z j, AtlasInChart O2.OY (O2.Q (f1 0) ab1 ab2 z) j →
      atlasCoord O2.phiY (O2.Q (f1 0) ab1 ab2 z) j ∈ c2.affHom.Vsrc j)
    (hCovTgtAll : ∀ ab1' ab2' z' k,
      AtlasInChart O3.OY (O3.Q (c2.affHom.base (f1 0)) ab1' ab2' z') k →
      atlasCoord O3.phiY (O3.Q (c2.affHom.base (f1 0)) ab1' ab2' z') k ∈ c2.affHom.Vtgt k) :
    IsRootedOpPhysicalComparisonV1 (h4ReindexPointV1 O2 f1) O3 rho3 E3 phi3 psi3
      ⟨{ c2.affHom with base := fun u => c2.affHom.base (f1 u) },
        K_AB, c2.kOp, c2.TOp, Classical.choose (Classical.choose_spec M2)⟩
      C2_pb C3_x3 := by
  have hMod2_sheaf := hSheaf hg2_pb_arr hO2_pb hO3 hLoc2pb hLoc3x M2
  rcases hLoc3x with ⟨Wloc3, hWloc3_mem, _, _, hWloc3_at⟩
  have hx3_at := hWloc3_at (c2.affHom.base (f1 0)) (mem_of_mem_nhds hWloc3_mem)
  exact ⟨hg2_pb_arr, hx3_at.2.2, hCovSrcAll,
    fun ab1' ab2' z' k hk => ⟨hCovTgtAll ab1' ab2' z' k hk,
      fun t' ht' => (hx3_at.2.1 ab1' ab2' z' t' ht').1 k hk⟩,
    hc2.2.2.2.2.1, hc2.2.2.2.2.2.1, hc2.2.2.2.2.2.2.1,
    fun j k => ⟨(hMod2_sheaf.1 j k).1, ⟨_, (hMod2_sheaf.1 j k).2.1⟩, (hMod2_sheaf.1 j k).2.2⟩,
    hMod2_sheaf.2,
    ⟨fun x => hF2 (f1 x),
      Filter.Eventually.mono (hf1Cont.preimage_mem_nhds (hWhF2o.mem_nhds hx2_hF2))
        fun x hx => hWhF2sub (f1 x) hx⟩,
    ⟨Classical.choose M2,
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec M2))).1,
      fun R _ => hSlitM2 R⟩⟩

/-- Proof of S2 Helper C1 (`T_h_4c2c_moving_recenter_valid_helper_v1`). -/
theorem S_h_4c2c_moving_recenter_valid_helper_v1_v1
    (hH1a1 : T_h_4c2c_moving_recenter_and_spin_core_v1)
    (hH1a2 : T_h_4c2c_moving_recenter_gluing_and_unit_v1)
    (hSheaf : T_h_4c2c_actual_slice_sheaf_module_maps_v1) :
    T_h_4c2c_moving_recenter_valid_helper_v1 := by
  delta T_h_4c2c_moving_recenter_valid_helper_v1
  intro calPullbackAdm uniqueCompIso transportedRootAt
    Lam ι₂ ι₃ α₂₀ α₃₀ _ _ _ _ O2 O3 g2 g3 hN2 hN3 rho2 rho3 E2 E3 phi2 psi2 phi3 psi3
    c2 r2₀ r3₀ C2_0 C3_y3 hO2 hO3 hRec2 hRec3 hAdm2 hAdm3 hLoc3 hClock3 hc2
  rcases hH1a1.2 C2_0 C3_y3 hO2 hO3 hRec2 hRec3 hAdm2 hAdm3 hLoc3 hClock3 hc2 with
    ⟨δ₁, hδ₁pos, hδ₁le, hStep1⟩
  rcases hc2.2.2.2.2.2.2.2.2.2.1 with ⟨hF2, hF2ev⟩
  rcases mem_nhds_iff.mp hF2ev with ⟨W_hF2, hWhF2sub, hWhF2o, h0WhF2⟩
  have hPhi2_mem : phi2 ⁻¹' W_hF2 ∈ 𝓝 (0 : Point) :=
    hAdm2.1.2.2.1.continuousAt.preimage_mem_nhds
      (by rw [hAdm2.1.2.2.2.1]; exact hWhF2o.mem_nhds h0WhF2)
  rcases Metric.mem_nhds_iff.mp hPhi2_mem with ⟨δ₂, hδ₂pos, hδ₂sub⟩
  refine ⟨min δ₁ δ₂, lt_min hδ₁pos hδ₂pos, (min_le_left _ _).trans hδ₁le, ?_⟩
  intro ι₁ α₁ α₂ α₃ _ _ _ _ O1 c1 r1 r2x r3x C1 C2_x2 C3_x3
    _ _ _ _ _ hO1 hBall hStd2x hStd3x hr2x hr3x hFl2x hFl3x hc1
  have hBall₁ : psi2 (c1.affHom.base 0) ∈ Metric.ball (0 : Point) δ₁ :=
    Metric.ball_subset_ball (min_le_left _ _) hBall
  have hBall₂ : psi2 (c1.affHom.base 0) ∈ Metric.ball (0 : Point) δ₂ :=
    Metric.ball_subset_ball (min_le_right _ _) hBall
  have hx2_hF2 : c1.affHom.base 0 ∈ W_hF2 := by
    have h := hδ₂sub hBall₂; rwa [Set.mem_preimage, hc1.1.2.2.1] at h
  rcases hStep1 C1 C2_x2 hO1 hBall₁ hc1 with
    ⟨hO2_pb, hCalEq, hLoc2pb, hLoc3x, hClock3x, hCovSrc, hCovTgt, hAffSky, hPhaseEq,
      c_end, K_AB, hUniq, hComp, hc_eq, hc_ball, hphi_eq, hg2_pb_arr⟩
  rcases hH1a2 C1 C2_0 C3_y3 C2_x2 C3_x3 hO1 hO2 hO2_pb hO3 hc1 hc2 hg2_pb_arr
      hLoc2pb hLoc3x hCovSrc hCovTgt hAffSky hStd2x hStd3x hr2x hr3x hFl2x hFl3x with
    ⟨hh_comp_arr, C2_pb, hTransp, hStd2pb, hFl2pb, M2, hSlitM2, hConsist⟩
  exact ⟨hO2_pb, hCalEq, hLoc3x, hClock3x, hPhaseEq,
    c_end, K_AB, C2_pb, hUniq, hComp, hc_eq, hc_ball, hphi_eq,
    hg2_pb_arr, hh_comp_arr, hTransp, hStd2pb, hFl2pb, M2, hSlitM2,
    fun hCovSrcAll hCovTgtAll =>
      c1_c2_rec_valid hSheaf hc1.1.1.continuousAt hO2_pb hO3 hLoc2pb hLoc3x hc2 hg2_pb_arr
        M2 hSlitM2 hWhF2o hx2_hF2 hWhF2sub hCovSrcAll hCovTgtAll,
    fun c2_given hc2g0 h1 h2 h3 h4 h5 => (hConsist c2_given hc2g0 h1 h2 h3 h4 h5).2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
