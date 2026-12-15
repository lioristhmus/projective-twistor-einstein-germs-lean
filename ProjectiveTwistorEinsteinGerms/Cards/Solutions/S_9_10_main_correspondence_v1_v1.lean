module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_main_correspondence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_single_P_diagrams_chiral_and_rooted_inverses_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_9_10_relative_family_records_sheaf_counit_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_2_4_ray_record_classification
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_1_prop81_contact_affine_comparison_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_3_ordinary_registration
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_7_4_ordinary_counits_and_cross_inverses
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ray_affine_physical_hom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_3_ordinary_physical_arrows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_chiral_limits_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_2_curved_chiral_cotangent_atlas_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_real_spin_arrows_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_ray_affine_reality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_8_4_ordinary_coupled_reality_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_public_candidate_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_d9_executed_finite_trial_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_5_executed_clock_preservation_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_fixed_shared_normalized_three_edges_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_3_family_moving_three_edges_jets_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_passive_base_complete_family_and_classifying_v3
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_d_1_artin_sky_constancy_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_faithfulness_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_rooted_composition_and_central_spin_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_rooted_real_structure_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_rooted_real_structure_existence_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_anchored_real_structure_lift_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2c_common_refinement_and_hom_bijection_v1

/-!
# Proof of Theorem 9.10 Main Correspondence (`S_9_10_main_correspondence_v1_v1`)

Thin unconditional assembly (imports ONLY `T_9_10_main_correspondence_v1` and 26 registered
`T_*` cards in exact binder order; zero `D_*`, `C_*`, or `S_*` imports) unpacking ONE single
`(P, pick)` from `T_9_10_single_P_diagrams_chiral_and_rooted_inverses_v1` and wiring all closed
pillars of Theorems 2.4, 6.3, 9.10, and Appendices D.1, H.1, H.3, H.4 (complete: 1D1b, 1D2a,
1D2b, 2B, 2C, anchored 2D), and H.5/D.9 onto that exact same `(P, pick)`, with zero legacy
symbol-law or raw frame-generator leaks and fully anchored `h4SameOriginalRootSliceV1` /
`h4EndpointKeepsRootAtlasV1` + `flat` preservation + full conjugate-atlas compatibility on all
rooted real-structure lifts (`O_flat`, `pick.operator`, general `(O, C0)`, transport, and
bounded-family fiberwise).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix TensorProduct Classical

/-- Unified unconditional assembly proof of `T_9_10_main_correspondence_v1` from 26 registered
`T_*` cards (25 closed + `T_9_10_single_P_diagrams_chiral_and_rooted_inverses_v1`). -/
theorem S_9_10_main_correspondence_v1_v1
    (hSingle : T_9_10_single_P_diagrams_chiral_and_rooted_inverses_v1)
    (hRelFam : T_9_10_relative_family_records_sheaf_counit_v1)
    (hRayClass : T_2_4_ray_record_classification)
    (hProp81 : T_8_1_prop81_contact_affine_comparison_v1)
    (hProp73 : T_7_3_ordinary_registration)
    (hT74 : T_7_4_ordinary_counits_and_cross_inverses)
    (hT83RayAff : T_8_3_ray_affine_physical_hom_v1)
    (hT83Ord : T_8_3_ordinary_physical_arrows_v1)
    (hChiralCore : T_8_2_chiral_limits_core_v1)
    (hCurvedCot : T_8_2_curved_chiral_cotangent_atlas_v1)
    (hRealSpin : T_8_4_real_spin_arrows_v1)
    (hRayAffReal : T_8_4_ray_affine_reality_v1)
    (hT84Ord : T_8_4_ordinary_coupled_reality_v1)
    (h63 : T_6_3_public_candidate_v2)
    (hH5D9 : T_h_5_d9_executed_finite_trial_v1)
    (hH5Clock : T_h_5_executed_clock_preservation_v1)
    (hH3Fix : T_h_3_fixed_shared_normalized_three_edges_v2)
    (hH3Mov : T_h_3_family_moving_three_edges_jets_v1)
    (hD1Fam : T_d_1_passive_base_complete_family_and_classifying_v3)
    (hD1Artin : T_d_1_artin_sky_constancy_v1)
    (hH4Faith : T_h_4c2c_rooted_faithfulness_v1)
    (hH4Comp : T_h_4c2c_rooted_composition_and_central_spin_v1)
    (hH4RealEq : T_h_4c2d_rooted_real_structure_equivalence_v1)
    (hH4RealLift : T_h_4c2d_rooted_real_structure_existence_lift_v1)
    (hH4Anch : T_h_4c2d_anchored_real_structure_lift_v1)
    (hH4HomBij : T_h_4c2c_common_refinement_and_hom_bijection_v1) :
    T_9_10_main_correspondence_v1 := by
  -- Unpack ONE SINGLE `(P, pick)` and bind Theorem 2.4 & relative-family pillars onto `(P, pick)`.
  obtain ⟨P, pick, hP, hRT, hCond, hRealFam, hChiralFam,
    hUnitFam, hUnitSingle, hIndep, hRet, hFixedRoot⟩ := hSingle
  have hT74P : HasThm74OrdinaryCounitsAndCrossInverses P :=
    ⟨hT74.1, hT74.2.1, hT74.2.2.1, hT74.2.2.2.1, hT74.2.2.2.2 P hP hRT⟩
  have hT83OrdP : HasThm83OrdinaryPhysicalArrowsAndCalibration P :=
    ⟨hT83Ord.1,
      ⟨hT83Ord.2.1.1,
        fun Λ ι₁ ι₂ W₁ W₂ hW₁ hW₂ =>
          ⟨(hT74P.2.2.2.2.1 Λ ι₁ W₁ hW₁).1,
           (hT74P.2.2.2.2.1 Λ ι₂ W₂ hW₂).1,
           hT83Ord.2.1.2.1 P hP hRT Λ ι₁ ι₂ W₁ W₂ hW₁ hW₂⟩,
        hT83Ord.2.1.2.2⟩,
      hT83Ord.2.2.1, hT83Ord.2.2.2⟩
  have hT84OrdP : HasProp84OrdinaryCoupledReality P :=
    ⟨hT84Ord.1,
      ⟨hT84Ord.2.1.1,
        fun Λ ι W hW =>
          ⟨(hT74P.2.2.2.2.1 (Λ : ℂ) ι W hW).1,
           hT84Ord.2.1.2.1 P hP hRT Λ ι W hW⟩,
        hT84Ord.2.1.2.2.1, hT84Ord.2.1.2.2.2⟩,
      hT84Ord.2.2⟩
  obtain ⟨hRelBridge, hSheafLift, hRealizeSingle, hRealizeWeyl, hRealizeFlat⟩ :=
    hRelFam P pick hUnitFam hIndep hRet
  -- Assemble all 26 registered theorem pillars (complete including Card 1D2b & anchored 2D lifts).
  refine ⟨h63.1,
    ⟨P, pick,
      hP, hRT, hRayClass, hProp81, hProp73, hT74P, hT83RayAff, hT83OrdP,
      hChiralCore, hCurvedCot, hChiralFam, hCond, hRealFam,
      hRealSpin, hRayAffReal, hT84OrdP,
      ⟨hH5D9.1, hH5D9.2.1, hH5D9.2.2.1,
        fun a E N p hp hFix hNC => ⟨hH5D9.2.2.2.1 hNC, hH5Clock.1 P a E N p hp hFix hNC⟩⟩,
      hUnitFam, hUnitSingle, hIndep, hRet, hFixedRoot,
      ⟨hRelBridge, hSheafLift⟩,
      ⟨?_, ?_, ?_, ?_⟩⟩,
    ?_,
    ⟨hH3Mov.1, hH3Mov.2.2⟩,
    hD1Fam,
    hD1Artin,
    hH4Faith,
    hH4Comp,
    ⟨?_, hH4RealEq.2.2.1.1, hH4RealEq.2.2.1.2.1, ?_⟩,
    ⟨hH4RealLift.1, ⟨hH4RealLift.2.1.1, hH4Anch.1, ?_⟩, ⟨hH4Anch.2.1, hH4RealLift.2.2.2.1, hH4Anch.2.2⟩⟩,
    ⟨hH4HomBij.1, hH4HomBij.2.1,
      ⟨hH4HomBij.2.2.1, ⟨hH4HomBij.2.2.2.1.1, hH4HomBij.2.2.2.1.2.1⟩, hH4HomBij.2.2.2.2⟩⟩⟩
  · -- (I.5a) Single-input realization at every `Λ : ℂ` (including `Λ = 0`)
    intro Λ a ha
    obtain ⟨u, v, h0, hInd, _, hAff, hRest⟩ := hRealizeSingle Λ a ha
    exact ⟨u, v, h0, hInd, hAff, hRest⟩
  · -- (I.5b) Pure self-dual, pure anti-self-dual, and arbitrary mixed Weyl (Petrov) realization
    intro Λ U₀ V₀
    obtain ⟨hSD, hASD, hMix⟩ := hRealizeWeyl Λ U₀ V₀
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨h, ρ, E, δ, ρ_in, h1, h2, h3, h4, h5, h6, h7, h8, ha, hP_in, u, v, h0, hInd, _, hg⟩ := hSD
      exact ⟨h, ρ, E, δ, ρ_in, h1, h2, h3, h4, h5, h6, h7, h8, ha, hP_in, u, v, h0, hInd, hg⟩
    · obtain ⟨h, ρ, E, δ, ρ_in, h1, h2, h3, h4, h5, h6, h7, h8, ha, hN_in, u, v, h0, hInd, _, hg⟩ := hASD
      exact ⟨h, ρ, E, δ, ρ_in, h1, h2, h3, h4, h5, h6, h7, h8, ha, hN_in, u, v, h0, hInd, hg⟩
    · obtain ⟨h, ρ, E, δ, ρ_in, h1, h2, h3, h4, h5, h6, h7, ha, u, v, h0, hInd, _, hg⟩ := hMix
      exact ⟨h, ρ, E, δ, ρ_in, h1, h2, h3, h4, h5, h6, h7, ha, u, v, h0, hInd, hg⟩
  · -- (I.5c) Explicit `Λ = 0` flat Minkowski double-chiral realization
    obtain ⟨δ, ρ_in, ha, hZero, u, v, h0, hInd, _, hg⟩ := hRealizeFlat
    exact ⟨δ, ρ_in, ha, hZero, u, v, h0, hInd, hg⟩
  · -- (I.5d) Direct `𝔠`-fixed Lorentz-real source-to-`IsRootedOpRealStructureV1` lift on `(P, pick)`
    --        anchored to `out.root` via `h4SameOriginalRootSliceV1`, `C.flat s = out.root.flat 0`,
    --        full conjugate-atlas compatibility, and `s ≠ 1` framing rigidity.
    intro Λ a ha hLor
    let a₀ := singleGenerationInput (Λ : ℂ) a
    let ha₀ := sameRootedSingleInput (Λ : ℂ) a ha
    obtain ⟨u, v, h0, hInd, _, _, g, hRec, hEin, _, hPlus, hMinus, _⟩ :=
      hRealizeSingle (Λ : ℂ) a ha
    have hLor_g : IsLorentzRealRecordPair (Λ : ℂ) (germPlusRecord (Λ : ℂ) g) (germMinusRecord (Λ : ℂ) g) := by
      simpa only [hPlus, hMinus] using hLor
    obtain ⟨J_aff, hInv, _⟩ := hH4RealLift.2.1.2.2.2.2 hInd hRec hLor_g
    obtain ⟨_, _, _, _, _, _, _, _, hOv⟩ := (hUnitSingle (Λ : ℂ) a ha).2.2.2.2.2.2.2 u
    obtain ⟨_, _, _, _, _, _, _, _, hAt⟩ := hOv v
    obtain ⟨_, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      ⟨_, hRootStd, _, hRootFlat⟩, _, _⟩ := hAt 0 h0
    have hStdOut : h4RootSliceStandardAtV1 (pick.operator a₀ ha₀ u v 0 h0).root := by
      intro i _ W _ _
      refine ⟨fun m hm => by dsimp only [a₀, ha₀]; rw [hRootStd i 0]; exact hm,
        fun b m _ => by dsimp only [a₀, ha₀]; rw [hRootStd i 0]; intro _ _ _; rfl⟩
    obtain ⟨Wmod, hWmodN, _, hModAt, _⟩ := hInd.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hMod0 := hModAt 0 (mem_of_mem_nhds hWmodN)
    have hCovOut : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        ∃ (i : Fin (pick.operator a₀ ha₀ u v 0 h0).n) (q : H3ModQ),
          P1P1Same ab1 ab2 z ((pick.operator a₀ ha₀ u v 0 h0).tuple.modPatch i).1
            ((pick.operator a₀ ha₀ u v 0 h0).tuple.modPatch i).2 (q 0, q 1) ∧
          sameSourceKeep (pick.operator a₀ ha₀ u v 0 h0).tuple 0 i q := by
      intro ab1 ab2 z
      obtain ⟨i, h1, h2, hAtlas⟩ := hMod0.2.2.2.1 ab1 ab2 z
      let w := p1p1Coord (ab1, ab2) ((pick.operator a₀ ha₀ u v 0 h0).tuple.modPatch i) z
      refine ⟨i, ![w.1, w.2], ⟨?_, ?_⟩, (hMod0.2.1 i (w.1, w.2) 1).2 ⟨one_ne_zero, hAtlas⟩⟩
      · by_cases heq : ab1 = ((pick.operator a₀ ha₀ u v 0 h0).tuple.modPatch i).1
        · left; exact ⟨heq, by simp [w, p1p1Coord, p1FactorCoord, heq]⟩
        · right; exact ⟨heq, h1 heq, by simp [w, p1p1Coord, p1FactorCoord, heq]⟩
      · by_cases heq : ab2 = ((pick.operator a₀ ha₀ u v 0 h0).tuple.modPatch i).2
        · left; exact ⟨heq, by simp [w, p1p1Coord, p1FactorCoord, heq]⟩
        · right; exact ⟨heq, h2 heq, by simp [w, p1p1Coord, p1FactorCoord, heq]⟩
    obtain ⟨n, R, ref, chartSwap, h_to, h_from, J_aff_R, JOp, TOp, ZOp, jMod, comp_R, γ, fγ,
      Cbar, C, old, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, _, a21, aRest⟩ :=
      hH4Anch.1 (pick.operator a₀ ha₀ u v 0 h0).root hInd hInv hStdOut hCovOut
    exact ⟨u, v, h0, hInd, g, J_aff, hRec, hEin, hPlus, hMinus, hInv,
      n, R, ref, chartSwap, h_to, h_from, J_aff_R, JOp, TOp, ZOp, jMod, comp_R, γ, fγ,
      Cbar, C, old, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17,
      a18, a19, a21 (hRootFlat 0), aRest⟩
  · -- (II.1) H.3 fixed-algebroid shared normalized three-edge operator & module associativity
    intro ι Lam O hO
    obtain ⟨W₀, hW₀N, hW₀O, hBody⟩ := hH3Fix O hO
    refine ⟨W₀, hW₀N, hW₀O, fun x hx Rcal β u I hxR hChart hPatch hDom R hR => ?_⟩
    obtain ⟨G, U, X, Parent, Q, F, FInv, Clock, frame, Ω, r, V, Vouter, χ, η, lam, J,
      Nphase, rPhase, MI, Vflow0, Vflow1, Vflow2, VflowB, Astd, Cstd, Dstd,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, hFlow, hMain⟩ :=
      hBody x hx Rcal β u I hxR hChart hPatch hDom R hR
    refine ⟨G, U, X, Parent, Q, F, FInv, Clock, frame, Ω, r, V, Vouter, χ, η, lam, J,
      Nphase, rPhase, MI, Vflow0, Vflow1, Vflow2, VflowB, Astd, Cstd, Dstd,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, ?_, hMain⟩
    intro a b hab
    obtain ⟨f1, f2, f3, f4, f5, _, f7, f8, f9, f10⟩ := hFlow a b hab
    exact ⟨f1, f2, f3, f4, f5, f7, f8, f9, f10⟩
  · -- (III.3a) Rooted real-structure equivalence relation, `P`-uniqueness, & gauge-change invariance
    intro Lam ι α β _ _ O chartSwap rbar r Cbar hO
    obtain ⟨hRefl, hSymm, hTrans, hGauge⟩ :=
      hH4RealEq.1 (β := β) (chartSwap := chartSwap) (r := r) Cbar hO
    refine ⟨hRefl, hSymm, hTrans, fun C hR hInv hP hSh hAd => ?_⟩
    obtain ⟨g1, g2, g3, g4, _⟩ := hGauge C hR hInv hP hSh hAd
    exact ⟨g1, g2, g3, g4⟩
  · -- (III.3d) `IsRealLorentzSpin` subgroup & constructive ruling-swapping Lorentz witness
    obtain ⟨J_U, J_cU, EJ_U, EJ_cU, Z_U, Z_cU, j_U, j_cU,
      w1, w2, w3, w4, w5, _, _, w8, w9⟩ := hH4RealEq.2.2.2.1
    obtain ⟨r1, r2, r3, _, _, _, r7, r8, r9⟩ := hH4RealEq.2.2.2.2.1
    exact ⟨hH4RealEq.2.2.1.2.2.1,
      ⟨J_U, J_cU, EJ_U, EJ_cU, Z_U, Z_cU, j_U, j_cU, w1, w2, w3, w4, w5, w8, w9⟩,
      ⟨r1, r2, r3, r7, r8, r9⟩⟩
  · -- (III.4c) Source-side `IsLorentzRealRecordPair` reality involution corollary
    intro Λ ι O g hO hRec hLor
    obtain ⟨J_aff, hInv, _⟩ := hH4RealLift.2.1.2.2.2.2 hO hRec hLor
    exact ⟨J_aff, hInv⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
