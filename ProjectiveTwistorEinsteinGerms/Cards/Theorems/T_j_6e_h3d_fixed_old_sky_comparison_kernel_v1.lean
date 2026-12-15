module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_j_6e_h3d_actual_old_sky_good_domain_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

def T_j_6e_h3d_fixed_old_sky_comparison_kernel_v1 : Prop :=
  ∀ {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {i : ι} {j : κ} {q0 q0' : ℂ × ℂ}
    {V1 V2 : Set H3ModQ} {rZ1 rTh1 rZ2 rTh2 : ℝ}
    {U1 U2 : Set F1PhasePt} {phi1 phi1Inv phi2 phi2Inv : F1PhasePt → F1PhasePt}
    (_hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (_hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (_hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0)
    (_hHol1 : ∀ ab1 ab2, IsAtlasHolOn O1.OY O1.phiY Set.univ (fun z : ℂ × ℂ => O1.Q 0 ab1 ab2 z))
    (_hDarb1 : ∀ a, ∀ y ∈ O1.UY a, ∀ w : P9Pt, O1.alphaY a y w = p81ContactForm y w)
    (_hDarb2 : ∀ b, ∀ y ∈ O2.UY b, ∀ w : P9Pt, O2.alphaY b y w = p81ContactForm y w)
    (_hUOp1o : ∀ a, IsOpen (O1.UOp a) ∧ f1IsConic (O1.UOp a))
    (_hUOp2o : ∀ b, IsOpen (O2.UOp b) ∧ f1IsConic (O2.UOp b) ∧ O2.UOp b ⊆ f1ConicSector)
    (_hStd1 : OpIsLocallyStandardModuleAtV2 O1 0)
    (_hStd2 : OpIsLocallyStandardModuleAtV2 O2 (h.base 0))
    (_hVsrc : ∀ a, IsOpen (h.Vsrc a) ∧ h.Vsrc a ⊆ O1.UY a)
    (_hVtgt : ∀ b, IsOpen (h.Vtgt b) ∧ h.Vtgt b ⊆ O2.UY b)
    (_hf : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f)
    (_hfInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (_hbij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    (_hunit_d : ∀ a b, DifferentiableOn ℂ (h.unit a b)
      {y | y ∈ h.Vsrc a ∧ AtlasInChart O2.OY (h.f (a, y)) b})
    (_hunit_c : ∀ a y b, y ∈ h.Vsrc a → AtlasInChart O2.OY (h.f (a, y)) b →
      h.unit a b y ≠ 0 ∧
      ∀ w : P9Pt, O2.alphaY b (atlasCoord O2.phiY (h.f (a, y)) b)
        (fderiv ℂ (fun y' => atlasCoord O2.phiY (h.f (a, y')) b) y w) =
        h.unit a b y * O1.alphaY a y w)
    -- Straightening 1 properties
    (_hV1o : IsOpen V1) (_hq0V1 : (![q0.1, q0.2] : H3ModQ) ∈ V1) (_hrZ1 : 0 < rZ1) (_hrTh1 : 0 < rTh1)
    (_hU1o : IsOpen U1) (_hU1c : f1IsConic U1) (_hU1_sub : U1 ⊆ O1.UOp i)
    (_hphi1_an : AnalyticOnNhd ℂ phi1 (h3Tube V1 rZ1 rTh1))
    (_hphi1Inv_an : AnalyticOnNhd ℂ phi1Inv U1)
    (_hphi1_maps : Set.MapsTo phi1 (h3Tube V1 rZ1 rTh1) U1)
    (_hphi1Inv_maps : Set.MapsTo phi1Inv U1 (h3Tube V1 rZ1 rTh1))
    (_hphi1_l : ∀ q ∈ h3Tube V1 rZ1 rTh1, phi1Inv (phi1 q) = q)
    (_hphi1_r : ∀ z ∈ U1, phi1 (phi1Inv z) = z)
    (_hphi1_hom : ∀ q ∈ h3Tube V1 rZ1 rTh1, ∀ c : ℂ, c ≠ 0 →
      phi1 (q.1, c • q.2) = ((phi1 q).1, c • (phi1 q).2))
    (_hphi1Inv_hom : ∀ z ∈ U1, ∀ c : ℂ, c ≠ 0 →
      phi1Inv (z.1, c • z.2) = ((phi1Inv z).1, c • (phi1Inv z).2))
    (_hphi1_1f : ∀ q ∈ h3Tube V1 rZ1 rTh1, ∀ v : F1PhasePt,
      ∑ a : Fin 3, (phi1 q).2 a * (fderiv ℂ phi1 q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a)
    (_hphi1_lam : ∀ q ∈ h3Tube V1 rZ1 rTh1 ∩ h3Lambda0Set,
      let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
      ∃ t' : ℂ, t' ≠ 0 ∧
        phi1 q = f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q2) i) t')
    -- Straightening 2 properties
    (_hV2o : IsOpen V2) (_hq0'V2 : (![q0'.1, q0'.2] : H3ModQ) ∈ V2) (_hrZ2 : 0 < rZ2) (_hrTh2 : 0 < rTh2)
    (_hV2_dom : ∀ q ∈ V2, ∀ t : ℂ, t ≠ 0 → ((q 0, q 1), t) ∈ O2.modDom (h.base 0) j)
    (_hU2o : IsOpen U2) (_hU2c : f1IsConic U2) (_hU2_sub : U2 ⊆ O2.UOp j)
    (_hphi2_an : AnalyticOnNhd ℂ phi2 (h3Tube V2 rZ2 rTh2))
    (_hphi2Inv_an : AnalyticOnNhd ℂ phi2Inv U2)
    (_hphi2_maps : Set.MapsTo phi2 (h3Tube V2 rZ2 rTh2) U2)
    (_hphi2Inv_maps : Set.MapsTo phi2Inv U2 (h3Tube V2 rZ2 rTh2))
    (_hphi2_l : ∀ q ∈ h3Tube V2 rZ2 rTh2, phi2Inv (phi2 q) = q)
    (_hphi2_r : ∀ z ∈ U2, phi2 (phi2Inv z) = z)
    (_hphi2_hom : ∀ q ∈ h3Tube V2 rZ2 rTh2, ∀ c : ℂ, c ≠ 0 →
      phi2 (q.1, c • q.2) = ((phi2 q).1, c • (phi2 q).2))
    (_hphi2Inv_hom : ∀ z ∈ U2, ∀ c : ℂ, c ≠ 0 →
      phi2Inv (z.1, c • z.2) = ((phi2Inv z).1, c • (phi2Inv z).2))
    (_hphi2_1f : ∀ q ∈ h3Tube V2 rZ2 rTh2, ∀ v : F1PhasePt,
      ∑ a : Fin 3, (phi2 q).2 a * (fderiv ℂ phi2 q v).1 a = ∑ a : Fin 3, q.2 a * v.1 a)
    (_hphi2_lam : ∀ q ∈ h3Tube V2 rZ2 rTh2 ∩ h3Lambda0Set,
      let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
      ∃ t' : ℂ, t' ≠ 0 ∧
        phi2 q = f1ContactToPhase
          (atlasCoord O2.phiY (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q2) j) t')
    -- Matched central point + local sky coverage
    (_hdtgt0 : (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j)
    (_hdsrc0 : (q0, (1 : ℂ)) ∈ opCompModDsrc O1 O2 h i j)
    (_hmaps0 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q0)
      (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q0'))
    (_hnear : ∀ᶠ q' in 𝓝 q0', ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 ab1 ab2 z) (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q')),
    let x2 := h.base 0
    let Φ_c : P9Pt → P9Pt := fun y' => atlasCoord O1.phiY (h.fInv (j, y')) i
    let ΦInv_c : P9Pt → P9Pt := fun y => atlasCoord O2.phiY (h.f (i, y)) j
    let c_c : P9Pt → ℂ := fun y' => (h.unit i j (Φ_c y'))⁻¹
    let ΦInv_op : F1PhasePt → F1PhasePt := f1ContactSymplect ΦInv_c (fun y => (c_c (ΦInv_c y))⁻¹)
    let Φ_comp : F1PhasePt → F1PhasePt := fun pt => phi1Inv (opCompPhaseMap O1 h i j (phi2 pt))
    let ΦInv_comp : F1PhasePt → F1PhasePt := fun pt => phi2Inv (ΦInv_op (phi1 pt))
    ∃ (r_s r_t rZ_s rTh_s rZ_t rTh_t : ℝ)
      (U_s_loc U_t_loc : Set F1PhasePt)
      (χ χInv : H3ModQ → H3ModQ) (lam J : H3ModQ → ℂ),
      0 < r_s ∧ 0 < r_t ∧ 0 < rZ_s ∧ rZ_s ≤ rZ1 ∧ 0 < rTh_s ∧ rTh_s ≤ rTh1 ∧
      0 < rZ_t ∧ rZ_t ≤ rZ2 ∧ 0 < rTh_t ∧ rTh_t ≤ rTh2 ∧
      let V_s : Set H3ModQ := Metric.ball ![q0.1, q0.2] r_s
      let V_t : Set H3ModQ := Metric.ball ![q0'.1, q0'.2] r_t
      V_s ⊆ V1 ∧ V_t ⊆ V2 ∧
      IsOpen U_s_loc ∧ f1IsConic U_s_loc ∧ U_s_loc ⊆ U1 ∧
      IsOpen U_t_loc ∧ f1IsConic U_t_loc ∧ U_t_loc ⊆ U2 ∩ opCompDgood O1 O2 h i j ∧
      Set.MapsTo phi1 (h3Tube V_s rZ_s rTh_s) U_s_loc ∧
      Set.MapsTo phi2 (h3Tube V_t rZ_t rTh_t) U_t_loc ∧
      Set.MapsTo (opCompPhaseMap O1 h i j) U_t_loc U_s_loc ∧
      Set.MapsTo ΦInv_op U_s_loc U_t_loc ∧
      (∀ q ∈ U_t_loc, ΦInv_op (opCompPhaseMap O1 h i j q) = q) ∧
      (∀ z ∈ U_s_loc, opCompPhaseMap O1 h i j (ΦInv_op z) = z) ∧
      AnalyticOnNhd ℂ Φ_comp (h3Tube V_t rZ_t rTh_t) ∧
      AnalyticOnNhd ℂ ΦInv_comp (h3Tube V_s rZ_s rTh_s) ∧
      AnalyticOnNhd ℂ χ V_t ∧ AnalyticOnNhd ℂ χInv V_s ∧
      AnalyticOnNhd ℂ lam V_t ∧ AnalyticOnNhd ℂ J V_t ∧
      (∀ q ∈ V_t, χ q ∈ V_s ∧ χInv (χ q) = q ∧ lam q ≠ 0 ∧ J q ≠ 0 ∧
        (J q) ^ 2 =
          (fderiv ℂ (fun w => χ w 0) q ![1, 0] * fderiv ℂ (fun w => χ w 1) q ![0, 1] -
           fderiv ℂ (fun w => χ w 0) q ![0, 1] * fderiv ℂ (fun w => χ w 1) q ![1, 0]) ∧
        ((q 0, q 1), (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j ∧
        ((χ q 0, χ q 1), (1 : ℂ)) ∈ opCompModDsrcV2 O1 O2 h i j ∧
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
          (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ q 0, χ q 1))
          (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 (q 0, q 1))) ∧
      (∀ q ∈ V_s, χInv q ∈ V2 ∧ χ (χInv q) = q) ∧
      Set.MapsTo Φ_comp (h3Tube V_t rZ_t rTh_t) (h3Tube V_s rZ_s rTh_s) ∧
      (∀ pt ∈ h3Tube V_t rZ_t rTh_t, ΦInv_comp (Φ_comp pt) = pt) ∧
      (∀ pt ∈ h3Tube V_s rZ_s rTh_s, Φ_comp (ΦInv_comp pt) = pt) ∧
      (∀ pt ∈ h3Tube V_t rZ_t rTh_t, ∀ c : ℂ, c ≠ 0 →
        Φ_comp (pt.1, c • pt.2) = ((Φ_comp pt).1, c • (Φ_comp pt).2)) ∧
      (∀ pt ∈ h3Tube V_t rZ_t rTh_t, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (Φ_comp pt).2 a * (fderiv ℂ Φ_comp pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a) ∧
      (∀ q ∈ V_t, ∀ t : ℂ, t ≠ 0 →
        Φ_comp (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ q 0, χ q 1], ![lam q * t, 0, 0]))

end ProjectiveTwistorEinsteinGerms.Cards
end
