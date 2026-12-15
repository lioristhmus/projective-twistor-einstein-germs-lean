module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_11_main_correspondence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_4_operator_infinity_point_comparisons_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_i_1_preadmission_reduction_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_family_moving_three_edges_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_single_P_shared_generation_and_roundtrip_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_1_single_P_conditioned_diagrams_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_1_single_P_real_and_chiral_families_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_original_unit_for_same_generated_source_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_arbitrary_rooted_source_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_retained_original_operator_root_input_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_fixed_geometric_root_to_angular_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_1_fixed_angular_calibration_root_supply_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_relative_family_records_sheaf_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_composition_and_central_spin_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_and_hom_bijection_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_rooted_real_structure_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_rooted_real_structure_existence_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_anchored_real_structure_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_poisson_ideal_filtration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_repair_lift_filtration_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_radial_spin_frame_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_5_actual_defect_to_schouten_class_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_artin_sky_constancy_v1

/-!
# Solution Card: Theorem 9.11 Final Integration (`S_9_11_main_correspondence_v1_v1`)

Thin single-`(P, pick)` assembly of `T_9_11_main_correspondence_v1` directly from 23 `closed` cards
(zero `S_extra_defs`, zero `D_*`/`C_*`/`S_*` imports, zero equating of distinct existential
witnesses, strictly `[propext, Classical.choice, Quot.sound]`).
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set
open scoped Topology BigOperators Matrix TensorProduct

/-- Proof of Theorem 9.11 (`T_9_11_main_correspondence_v1`) from 23 closed theorem cards on ONE
shared presentation `P` and ONE shared rooted source selection `pick`. -/
theorem S_9_11_main_correspondence_v1_v1
    (hI4 : T_i_4_operator_infinity_point_comparisons_v1)
    (hI1 : T_i_1_preadmission_reduction_v1)
    (hH3Fam : T_h_3_family_moving_three_edges_jets_v1)
    (hShared : T_9_10_single_P_shared_generation_and_roundtrip_v1)
    (hDiag : T_2_1_single_P_conditioned_diagrams_v1)
    (hRealChiral : T_2_1_single_P_real_and_chiral_families_v1)
    (hUnit : T_9_10_original_unit_for_same_generated_source_v1)
    (hArbitrary : T_9_10_arbitrary_rooted_source_counit_v1)
    (hRootInput : T_9_10_retained_original_operator_root_input_v1)
    (hGeom : T_h_1_fixed_geometric_root_to_angular_v1)
    (hSupply : T_h_1_fixed_angular_calibration_root_supply_v1)
    (hRelFam : T_9_10_relative_family_records_sheaf_counit_v1)
    (hH4Faith : T_h_4c2c_rooted_faithfulness_v1)
    (hH4Comp : T_h_4c2c_rooted_composition_and_central_spin_v1)
    (hH4HomBij : T_h_4c2c_common_refinement_and_hom_bijection_v1)
    (hH4RealEq : T_h_4c2d_rooted_real_structure_equivalence_v1)
    (hH4RealLift : T_h_4c2d_rooted_real_structure_existence_lift_v1)
    (hH4Anch : T_h_4c2d_anchored_real_structure_lift_v1)
    (hPois : T_5_9_poisson_ideal_filtration_v1)
    (hRepLift : T_5_9_repair_lift_filtration_v1)
    (hSpin : T_6_3_radial_spin_frame_lift_v1)
    (hT55 : T_5_5_actual_defect_to_schouten_class_v1)
    (hArtin : T_d_1_artin_sky_constancy_v1) :
    T_9_11_main_correspondence_v1 := by
  obtain ⟨P, src, hP, hRT⟩ := hShared
  let pick : SameRootedSourceSelection P := sameRootedSourceSelection src
  have hCond : HasSinglePConditionedDiagramCommonDomain P := hDiag P hP hRT
  obtain ⟨hReal, hChiral⟩ := hRealChiral P hP hRT hCond
  have hUnitAll : ∀ {k : ℕ} (a : GenerationInput k) (ha : IsGenerationInput a),
      HasSameRootedOriginalUnit P pick a ha := fun a ha => hUnit src a ha
  have hIndep : HasSameRootedIndependentCounit P pick := hArbitrary src hP.1
  have hRetained : HasSameRootedRetainedIndependentCounit P pick := by
    intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites B u hu Q Λ s x
    obtain ⟨hs, hO, hx, K, hKeep, hActual, hCover, hFrame⟩ := hRootInput B u hu
    exact ⟨hs, hO, hx, K, hKeep, hActual, hCover, hFrame,
      hIndep Λ ι α Q x _ hO hx hActual hCover hFrame⟩
  obtain ⟨hRel1, hRel2, hRel3a, hRel3b, hRel3c⟩ := hRelFam P pick hUnitAll hIndep hRetained
  obtain ⟨hI4_1, ⟨hI4_2a, hI4_2b, hI4_2c_trial, hI4_2c_ring, _⟩,
    ⟨⟨hI4_3a_pt, _⟩, hI4_3b, hI4_3c, ⟨hI4_3d_asm, hI4_3d_int, _⟩, ⟨hI4_3e_sky, _⟩⟩⟩ := hI4
  obtain ⟨hLiftFil, hRepFil⟩ := hRepLift P hP
  obtain ⟨_, _, hSpinFin, hSpinAn, hSpinInv⟩ := hSpin
  refine ⟨P, pick, hP, hI4_1, ?_, ?_, ?_⟩
  -- Assertion (2): independent holomorphic infinity ↔ parallel tractor & rank-4/2 local-twistor forms;
  --                pre-admission Lemma I.1 + Prop H.5 + D.9 + Thm 5.5 + single-P filtration
  · refine ⟨hI4_2a, hI4_2b, hI4_2c_trial, ⟨hI4_2c_ring.1, ?_, hI1.2.2.2.1.1, hI4_2c_ring.2⟩,
      hPois, hLiftFil, hRepFil, ?_⟩
    · intro R Zi Zj Zk _ phi psi si sj sk Bij Bjk Bik cij cjk z
      dsimp only
      intro hComp hd1 hd2 hdet1 hdet2
      have h := hI1.2.2.1 R Zi Zj Zk phi psi si sj sk Bij Bjk Bik cij cjk z hComp hd1 hd2 hdet1 hdet2
      exact ⟨h.2.2.1, h.2.2.2.1⟩
    · intro N P₀ trial_d r_pt r_dir ρ₀ R d_trial T_read hP₀ hGraph hCubic hDens hFlat hRead hSch hR hTube
      obtain ⟨hNC, hAll⟩ := hT55.1 trial_d d_trial T_read hP₀ hGraph hCubic hDens hFlat hRead hSch hR hTube
      refine ⟨hNC, fun n => ?_⟩
      obtain ⟨_, hr, E_iso, _, _, hEq, hD0, hCorr, _⟩ := hAll n
      exact ⟨hr, E_iso, hEq, hD0, fun Z =>
        let ⟨hO, hR', hU, _⟩ := hCorr Z
        ⟨hO, hR', hU⟩⟩
  -- Assertion (3): compact point modules, Prop H.3 4D moving 3-edge family, null Segre quadric, D.1
  · refine ⟨⟨fun O hO => ⟨(hI4_3a_pt O hO).1, (hI4_3a_pt O hO).2.1⟩, ?_⟩, hI4_3b, hI4_3c, hArtin⟩
    intro E _ _ D_t K_param W_op W_mod m F_op G_op F_mod G_mod ι Ω_chart hDt hKp hWop hCon hWmod hΩ hCov hLoc
    obtain ⟨s, hOpen, hSub, hAnOp, _, _, hGevOp, hJetOp, _, _, _, hGevMod, hJetMod⟩ :=
      hH3Fam.2.2 E D_t K_param W_op W_mod m F_op G_op F_mod G_mod ι Ω_chart hDt hKp hWop hCon hWmod hΩ hCov hLoc
    exact ⟨s, hOpen, hSub, hAnOp, fun Kt KW hKt hKtS hKW hKWS => (hGevOp Kt KW hKt hKtS hKW hKWS).1,
      hJetOp, fun Kt KW hKt hKtS hKW hKWS => (hGevMod Kt KW hKt hKtS hKW hKWS).1, hJetMod⟩
  -- Assertion (4): two-sided actual inverses, complete curvature records / all Weyl / Λ = 0,
  --                rooted physical/full-spin Hom + 1D2b quotient bijection, & coupled Lorentz real-structure lift
  · refine ⟨?_, ?_, ?_, ?_⟩
    -- (4a) Single-(P, pick) two-sided inverses, Thm 6.3 representatives, diagrams, real/chiral & spin-frame lift
    · refine ⟨hRT, hCond, hReal, hChiral, hUnitAll,
        fun Λ a ha => hUnitAll (singleGenerationInput Λ a) (sameRootedSingleInput Λ a ha),
        hIndep, hRetained, ?_, ?_, ?_, ?_⟩
      · intro ι Λ Q G
        obtain ⟨A, hBasis, hSquare, hBase⟩ := hGeom G
        obtain ⟨anchor, hAnchor, α, R, hStd, hCover, hFlat, hAngular, hSlit⟩ := hSupply A
        exact ⟨A, anchor, α, R, hBasis, hSquare, hBase, hAnchor, hFlat, hAngular, hSlit,
          hIndep Λ ι α Q (fun _ => 0) R A.original rfl hStd hCover hFlat⟩
      · intro k a E F_norm hFull
        exact hSpinFin hFull
      · intro k a Tb Tin W ha hW61
        exact hSpinAn ha hW61
      · intro Λ g F Sp Sm γ A rSpin r T D Y normalized hSp hr hrS
        dsimp only
        intro hHit hEv
        have h := hSpinInv P Λ g F Sp Sm γ A rSpin r T D Y normalized hSp hr hrS hHit hEv
        exact ⟨h.1, h.2.1, h.2.2.1⟩
    -- (4b) Relative bounded families, prescribed root sheaf lift, all Weyl types & Λ = 0
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites R
        obtain ⟨P_open, hPopen, hPCsub, hPsub, hRelCoord, Ω, r, G, Cbd, R₀,
          hΩopen, hKsub, hComp, hrpos, hProdSub, hGan, hGnd, hLan, hGrec, hCbd, hR0,
          hNormBd, hCompAn, _, hCech, hFib⟩ := hRel1 a Tin Rrad D L O sites R
        refine ⟨P_open, hPopen, hPCsub, hPsub, hRelCoord, Ω, r, G, Cbd, R₀,
          hΩopen, hKsub, hComp, hrpos, hProdSub, hGan, hGnd, hLan, hGrec, hCbd, hR0,
          hNormBd, hCompAn, hCech, fun u hu => ?_⟩
        obtain ⟨hCore, hInd, hLam, K_ep, hKeep, _, _, _, hCounit, hRec⟩ := hFib u hu
        exact ⟨hCore, hInd, hLam, K_ep, hKeep, hCounit, hRec⟩
      · intro B ι _ _ _ P_site O x K χ
        obtain ⟨anchor, α, finite, A, rootCore, _, hAnchor, hXsub, hCompCore, hCoreSub, hCovK,
          _, _, _, _, _, _, hFlatIso, hFlat0, _, hAng, _, hFib⟩ := hRel2 χ
        refine ⟨anchor, α, finite, A, rootCore, hAnchor, fun c => ⟨hXsub c, hCompCore c, hCoreSub c⟩,
          hCovK, hFlatIso, hFlat0, hAng, fun s₀ Λ hs₀ hx₀ hO hCov => ?_⟩
        obtain ⟨R_old, hIdx, hXeq, hVeq, hStd, _, _, _, hFl, _, _, _, hCounit⟩ := hFib s₀ Λ hs₀ hx₀ hO hCov
        exact ⟨R_old, fun c => ⟨hIdx c, hXeq c, hVeq c, hStd c⟩, hFl, hCounit⟩
      · intro Λ a ha
        obtain ⟨u, v, h0, hInd, _, hCal, g, hRec, hEin, hLam, hP, hM, hEq⟩ := hRel3a Λ a ha
        exact ⟨u, v, h0, hInd, hCal, g, hRec, hEin, hLam, hP, hM, hEq⟩
      · intro Λ U₀ V₀
        obtain ⟨hSD, hASD, hMix⟩ := hRel3b Λ U₀ V₀
        refine ⟨?_, ?_, ?_⟩
        · obtain ⟨h, ρ, E, δ, ρ_in, hEin, hNorm, hRad, hU0, hUr, hPure, hSDW, hWeyl, ha, hPureIn,
            u, v, h0, hInd, _, g, hRec, hEinG, hLamG, _, hPg, hMg, hIso1, hIso2⟩ := hSD
          exact ⟨h, ρ, E, δ, ρ_in, hEin, hNorm, hRad, hU0, hUr, hPure, hSDW, hPureIn, hWeyl,
            ha, u, v, h0, hInd, g, hRec, hEinG, hLamG, hPg, hMg, hIso1, hIso2⟩
        · obtain ⟨h, ρ, E, δ, ρ_in, hEin, hNorm, hRad, hV0, hVr, hPure, hASDW, hWeyl, ha, hPureIn,
            u, v, h0, hInd, _, g, hRec, hEinG, hLamG, _, hPg, hMg, hIso1, hIso2⟩ := hASD
          exact ⟨h, ρ, E, δ, ρ_in, hEin, hNorm, hRad, hV0, hVr, hPure, hASDW, hPureIn, hWeyl,
            ha, u, v, h0, hInd, g, hRec, hEinG, hLamG, hPg, hMg, hIso1, hIso2⟩
        · obtain ⟨h, ρ, E, δ, ρ_in, hEin, hNorm, hRad, hU0, hV0, hWeylP, hWeylM, ha,
            u, v, h0, hInd, _, g, hRec, hEinG, hLamG, hPg, hMg, hIso1, hIso2⟩ := hMix
          exact ⟨h, ρ, E, δ, ρ_in, hEin, hNorm, hRad, hU0, hV0, hWeylP, hWeylM,
            ha, u, v, h0, hInd, g, hRec, hEinG, hLamG, hPg, hMg, hIso1, hIso2⟩
      · obtain ⟨δ, ρ_in, ha, hDCZ, u, v, h0, hInd, _, g, hRec, hEinG, hLamG, hPP, hPN, hIso1, hIso2⟩ := hRel3c
        exact ⟨δ, ρ_in, ha, hDCZ, u, v, h0, hInd, g, hRec, hEinG, hLamG, hPP, hPN, hIso1, hIso2⟩
    -- (4c) Rooted physical/full-spin Hom assembly, faithfulness, unitary intertwiner,
    --      C0-anchored saturated identity/central spin, and full H.4 Card 1D2b
    · refine ⟨hI4_3d_asm, ?_, hH4Comp.2.2, hH4HomBij⟩
      · intro Lam ι κ α β _ _ O1 O2 rho E phi psi c1 c2 rs rt Cs Ct1 Ct2 hO1 hO2 hR1 hR2
        have hInt := hI4_3d_int c1 c2 Cs Ct1 Cs Ct2 hO1 hO2 hR1 hR2
        exact ⟨hInt.1, hInt.2.1, fun c3 Ct3 hR3 => hInt.2.2.1 c3 Cs Ct3 hR3,
          hInt.2.2.2.1, hInt.2.2.2.2,
          fun hLoc hStd hEq => hH4Faith.1 Cs Ct1 Ct2 hO1 hO2 hLoc hStd hEq hR1 hR2⟩
    -- (4d) Coupled Lorentz sky S² / U(1) fibers, rooted real-structure equivalence, O_flat inhabitation,
    --      global existence lift & bounded-family real compatibility (with J_aff_p ↔ J_p germ coupling)
    · refine ⟨⟨fun P_m => ⟨(hI4_3e_sky.1 P_m).1, fun hPm => ⟨((hI4_3e_sky.1 P_m).2 hPm).1, ((hI4_3e_sky.1 P_m).2 hPm).2.1⟩⟩,
          hI4_3e_sky.2.1, hI4_3e_sky.2.2.1, hI4_3e_sky.2.2.2.1, hI4_3e_sky.2.2.2.2.1,
          hI4_3e_sky.2.2.2.2.2.1, hI4_3e_sky.2.2.2.2.2.2⟩,
        ?_, ?_⟩
      · refine ⟨?_, hH4RealEq.2.2.1.1, ?_, ?_⟩
        · intro Lam ι α β _ _ O chartSwap rbar r Cbar hO
          obtain ⟨hRefl, hSymm, hTrans, _⟩ := hH4RealEq.1 (β := β) (r := r) Cbar hO
          refine ⟨hRefl, ?_, hTrans⟩
          intro J1 J2 JOp1 JOp2 TOp1 TOp2 ZOp1 ZOp2 jMod1 jMod2 P_u P_u' C1 C2 hR1 hR2 hIso
          obtain ⟨hInv, hUniq⟩ := hSymm C1 C2 hR1 hR2 hIso
          refine ⟨hInv, fun hIso' => ?_⟩
          obtain ⟨W_eq, hProp, hCov⟩ := hUniq hIso'
          exact ⟨W_eq, hCov, hProp⟩
        · intro Lam ι κ α β _ _ O1 O2 rho E phi psi J1 J2 hO1 hO2 hJ1 hJ2
          obtain ⟨hCompat, hDiagReal⟩ := hH4RealEq.2.2.1.2.1 (α := α) (β := β) (rho := rho) (E := E) (phi := phi) (psi := psi) hO1 hO2 hJ1 hJ2
          exact ⟨fun Cs Ct1 Ct2 hLoc hStd hEq hR1 hR2 hC1 hC2 => (hCompat Cs Ct1 Ct2 hLoc hStd hEq hR1 hR2).2 hC1 hC2, hDiagReal⟩
        · have hW := hH4RealEq.2.2.2.2.1
          exact ⟨hW.1, hW.2.1, hW.2.2.1, hW.2.2.2.1, hW.2.2.2.2.1, hW.2.2.2.2.2.1, hW.2.2.2.2.2.2.2.1, hW.2.2.2.2.2.2.2.2⟩
      · obtain ⟨hFlat, ⟨hConj, _, _, _, hLorRec⟩, _⟩ := hH4RealLift
        obtain ⟨hAnchGlob, _, hAnchFam⟩ := hH4Anch
        refine ⟨?_, hConj, ?_, ?_, ?_⟩
        · obtain ⟨O_flat, J_aff, JOp, TOp, ZOp, jMod, comp_flat, Cbar_flat, C_flat,
            _, hOf, _, hStdB, hStdC, _, hCbarCone, hCCone, hFlatEq, hLineEq, hStdEq,
            hRealSt, hAff, hSp, hKF, hTOp, hComp, hRig⟩ := hFlat
          exact ⟨O_flat, J_aff, JOp, TOp, ZOp, jMod, comp_flat, Cbar_flat, C_flat,
            hOf, hStdB, hStdC, hCbarCone, hCCone, hFlatEq, hLineEq, hStdEq,
            hRealSt, hAff, hSp, hKF, hTOp, hComp, hRig⟩
        · intro Λ ι α _ O J_aff r0 C0 hO hJ hStd hCov
          obtain ⟨n, R, ref, chartSwap, h_to, h_from, J_aff_R, JOp, TOp, ZOp, jMod, comp_R, γ, fγ,
            Cbar, C, old, hX0, _, hR, _, hRef, hSwap, _, _, hTo, hFrom, _, _, hJR, hGerm,
            hStdB, hStdC, hIdx, hSame, hLineSame, hFlatScale, hFlatEq0,
            hCbarCone, hCCone, hFlatEq, hLineEq, hStdEq, _,
            hRealSt, hAff, hSp, hKF, hTOp, hComp, hRig⟩ :=
            hAnchGlob C0 hO hJ hStd hCov
          exact ⟨n, R, ref, chartSwap, h_to, h_from, J_aff_R, JOp, TOp, ZOp, jMod, comp_R, γ, fγ,
            Cbar, C, old, hRef, hSwap, hTo, hFrom, hJR, hGerm,
            fun a => ⟨hX0 a, (hIdx a).2.1⟩, hSame, hLineSame, hFlatScale, hFlatEq0,
            hR, hStdB, hStdC, hCbarCone, hCCone, hFlatEq, hLineEq, hStdEq,
            hRealSt, hAff, hSp, hKF, hTOp, hComp, hRig⟩
        · intro Λ ι O g hO hRec hLR
          obtain ⟨J_aff, hJ, _, _⟩ := hLorRec hO hRec hLR
          exact ⟨J_aff, hJ⟩
        · intro k ι V E U C α β _ _ _ _ _ _ _ a Tin R D L O sites F p Λ_r hp hL
          obtain ⟨hLiftF, hRecF⟩ := hAnchFam F p Λ_r hp hL
          refine ⟨fun J_p hJp => ?_, hRecF⟩
          obtain ⟨K_ep, n, R_p, ref_p, chartSwap_p, h_to_p, h_from_p, J_aff_p, JOp_p, TOp_p, ZOp_p, jMod_p, comp_p, γ, fγ,
            Cbar_p, C_p, old_p, hKeepEp, _, hRp, _, hRefp, hSwapp, hToBase, hFromBase, hTo, hFrom, _, _, _, hGerm,
            hKeepOld, hStdB, hStdC, _, hSameP, hLineSameP, hFlatEqP,
            hCbarConeP, hCConeP, hFlatEq, hLineEq, hStdEq, _,
            hRealSt, hAff, hSp, hKF, hTOp, hComp, hRig⟩ := hLiftF J_p hJp
          exact ⟨K_ep, n, R_p, ref_p, chartSwap_p, h_to_p, h_from_p, J_aff_p, JOp_p, TOp_p, ZOp_p, jMod_p, comp_p, γ, fγ,
            Cbar_p, C_p, old_p, hKeepEp, hRefp, hSwapp, hToBase, hFromBase, hTo, hFrom, hGerm, hKeepOld,
            hSameP, hLineSameP, hFlatEqP,
            hRp, hStdB, hStdC, hCbarConeP, hCConeP, hFlatEq, hLineEq, hStdEq,
            hRealSt, hAff, hSp, hKF, hTOp, hComp, hRig⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
