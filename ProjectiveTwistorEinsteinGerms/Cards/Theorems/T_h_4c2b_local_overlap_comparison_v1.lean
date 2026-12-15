module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

/-- Same-chart agreement and local semilinearity for the cross-chart overlap comparison. -/
def T_h_4c2b_local_overlap_comparison_v1 : Prop :=
  (∀
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {kOp : ι → κ → F1ZSym → F1ZSym}
    (_hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (_hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (_hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0)
    (_hDarb1 : ∀ i, ∀ y ∈ O1.UY i, ∀ w : P9Pt, O1.alphaY i y w = p81ContactForm y w)
    (_hDarb2 : ∀ j, ∀ y ∈ O2.UY j, ∀ w : P9Pt, O2.alphaY j y w = p81ContactForm y w)
    (_hUOp1 : ∀ i, IsOpen (O1.UOp i) ∧ f1IsConic (O1.UOp i) ∧ O1.UOp i ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O1.UOp i) (O1.UY i))
    (_hUOp2 : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.UOp j) (O2.UY j))
    (_hStd1 : OpIsLocallyStandardModuleAtV2 O1 0) (_hStd2 : OpIsLocallyStandardModuleAtV2 O2 (h.base 0))
    (_hVsrc : ∀ i, IsOpen (h.Vsrc i) ∧ h.Vsrc i ⊆ O1.UY i)
    (_hVtgt : ∀ j, IsOpen (h.Vtgt j) ∧ h.Vtgt j ⊆ O2.UY j)
    (_hf : IsAtlasMapOn O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f)
    (_hfInv : IsAtlasMapOn O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv)
    (_hbij : ∀ p q, AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f p q ↔
      AtlasMapsTo O2.OY O2.phiY O1.OY O1.phiY h.Vtgt h.fInv q p)
    (_hunit_d : ∀ i j, DifferentiableOn ℂ (h.unit i j)
      {y | y ∈ h.Vsrc i ∧ AtlasInChart O2.OY (h.f (i, y)) j})
    (_hunit_c : ∀ i y j, y ∈ h.Vsrc i → AtlasInChart O2.OY (h.f (i, y)) j →
      h.unit i j y ≠ 0 ∧
      ∀ w : P9Pt, O2.alphaY j (atlasCoord O2.phiY (h.f (i, y)) j)
        (fderiv ℂ (fun y' => atlasCoord O2.phiY (h.f (i, y')) j) y w) =
        h.unit i j y * O1.alphaY i y w)
    {i : ι} {j : κ}
    (_hkOp_ij : f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h i j) (kOp i j)
      (opCompPhaseMap O1 h i j))
    {V_s1 V_t1 V_s2 V_t2 : Set H3ModQ}
    {F1 F1Inv F2 : OpModSec → OpModSec}
    {χ1 χInv1 χ2 : H3ModQ → H3ModQ}
    (_hVs1_o : IsOpen V_s1) (_hVt1_o : IsOpen V_t1) (_hVs2_o : IsOpen V_s2) (_hVt2_o : IsOpen V_t2)
    (_hWs1_sub : {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s1 ∧ pt.2 ≠ 0} ⊆ opCompModDsrcV2 O1 O2 h i j)
    (_hWt1_sub : {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t1 ∧ pt.2 ≠ 0} ⊆ opCompModDtgtV2 O1 O2 h i j)
    (_hχ1_an : AnalyticOnNhd ℂ χ1 V_t1) (_hχInv1_an : AnalyticOnNhd ℂ χInv1 V_s1)
    (_hχ1_p : ∀ q ∈ V_t1, χ1 q ∈ V_s1 ∧ χInv1 (χ1 q) = q ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ1 q 0, χ1 q 1))
        (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 (q 0, q 1)))
    (_hχInv1_p : ∀ q ∈ V_s1, χInv1 q ∈ V_t1 ∧ χ1 (χInv1 q) = q)
    (_hχ2_p : ∀ q ∈ V_t2, χ2 q ∈ V_s2 ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ2 q 0, χ2 q 1))
        (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 (q 0, q 1)))
    (_hF1_p : ∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s1 → IsOpen V2 → V2 ⊆ V_t1 →
      Set.MapsTo χ1 V2 V1 →
      let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
      let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
        opModEqOn W1 m1 m2 → opModEqOn W2 (F1 m1) (F1 m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
        opModEqOn W2 (F1 (opModAdd m1 m2)) (opModAdd (F1 m1) (F1 m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W1 v →
        opModEqOn W2 (F1 (opModSmul c v)) (opModSmul c (F1 v))) ∧
      (∀ d v, opModIsAnalytic d W1 v → opModIsAnalytic d W2 (F1 v)) ∧
      (∀ (U1 U2 : Set F1PhasePt),
        OpModDomLiftsInto O1 0 i U1 W1 → OpModDomLiftsInto O2 (h.base 0) j U2 W2 →
        U2 ⊆ opCompDtgt O1 O2 h i j → Set.MapsTo (opCompPhaseMap O1 h i j) U2 U1 →
        ∀ m d P v, f1ZIsAnalytic m U1 P → opModIsAnalytic d W1 v →
          opModEqOn W2 (F1 (O1.modAct 0 i P v)) (O2.modAct (h.base 0) j (kOp i j P) (F1 v))))
    (_hF1Inv_p : ∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s1 → IsOpen V2 → V2 ⊆ V_t1 →
      Set.MapsTo χInv1 V1 V2 →
      let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
      let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d W2 m1 → opModIsAnalytic d W2 m2 →
        opModEqOn W2 m1 m2 → opModEqOn W1 (F1Inv m1) (F1Inv m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W2 m1 → opModIsAnalytic d W2 m2 →
        opModEqOn W1 (F1Inv (opModAdd m1 m2)) (opModAdd (F1Inv m1) (F1Inv m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W2 v →
        opModEqOn W1 (F1Inv (opModSmul c v)) (opModSmul c (F1Inv v))) ∧
      (∀ d v, opModIsAnalytic d W2 v → opModIsAnalytic d W1 (F1Inv v)))
    (_hInv1_p : ∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s1 → IsOpen V2 → V2 ⊆ V_t1 →
      Set.MapsTo χ1 V2 V1 → Set.MapsTo χInv1 V1 V2 →
      let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
      let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
      (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (F1Inv (F1 v)) v) ∧
      (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (F1 (F1Inv w)) w))
    (_hF2_p : ∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s2 → IsOpen V2 → V2 ⊆ V_t2 →
      Set.MapsTo χ2 V2 V1 →
      let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
      let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
        opModEqOn W1 m1 m2 → opModEqOn W2 (F2 m1) (F2 m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
        opModEqOn W2 (F2 (opModAdd m1 m2)) (opModAdd (F2 m1) (F2 m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W1 v →
        opModEqOn W2 (F2 (opModSmul c v)) (opModSmul c (F2 v))) ∧
      (∀ d v, opModIsAnalytic d W1 v → opModIsAnalytic d W2 (F2 v)) ∧
      (∀ (U1 U2 : Set F1PhasePt),
        OpModDomLiftsInto O1 0 i U1 W1 → OpModDomLiftsInto O2 (h.base 0) j U2 W2 →
        U2 ⊆ opCompDtgt O1 O2 h i j → Set.MapsTo (opCompPhaseMap O1 h i j) U2 U1 →
        ∀ m d P v, f1ZIsAnalytic m U1 P → opModIsAnalytic d W1 v →
          opModEqOn W2 (F2 (O1.modAct 0 i P v)) (O2.modAct (h.base 0) j (kOp i j P) (F2 v))))
    {u0' : H3ModQ} (_hu0'1 : u0' ∈ V_t1) (_hu0'2 : u0' ∈ V_t2)
    (_hprinc_ne : opModPrincipal 0 (F1 opModGen0) (u0' 0, u0' 1) 1 ≠ 0)
    (_hprinc_eq : opModPrincipal 0 (F2 opModGen0) (u0' 0, u0' 1) 1 =
      opModPrincipal 0 (F1 opModGen0) (u0' 0, u0' 1) 1),
    ∃ (B_s B_t : Set H3ModQ),
      IsOpen B_s ∧ IsOpen B_t ∧ χ1 u0' ∈ B_s ∧ u0' ∈ B_t ∧
      B_s ⊆ V_s1 ∩ V_s2 ∧ B_t ⊆ V_t1 ∩ V_t2 ∧
      Set.MapsTo χ1 B_t B_s ∧ Set.MapsTo χInv1 B_s B_t ∧
      ∀ d v, opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s ∧ pt.2 ≠ 0} v →
        opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0} (F2 v) (F1 v)) ∧
  (∀
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {kOp : ι → κ → F1ZSym → F1ZSym}
    (i1 i2 : ι) (j1 : κ)
    (_hStd1 : OpIsLocallyStandardModuleAtV2 O1 0)
    (_hStd2 : OpIsLocallyStandardModuleAtV2 O2 (h.base 0))
    (_hOOp1_sub : O1.OOp i1 i2 ⊆ O1.UOp i1)
    (_hphiOp1 : f1IsSheafLocalOpMap (O1.UOp i2) (O1.OOp i1 i2) (O1.phiOp i1 i2)
      (f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)))
    (_hkOp1 : f1IsSheafLocalOpMap (O1.UOp i1) (opCompDtgt O1 O2 h i1 j1) (kOp i1 j1) (opCompPhaseMap O1 h i1 j1))
    {V_st_s V_st_t B_s2 B_t : Set H3ModQ} {rZ_s rTh_s rZ_t rTh_t : ℝ}
    {U_st_s U_st_t U_s2_tube U_s1_ov U_t_ov : Set F1PhasePt}
    {phi_s phiInv_s phi_t : F1PhasePt → F1PhasePt}
    {st_s stInv_s st_t : F1ZSym → F1ZSym}
    {iso_s isoInv_s iso_t isoInv_t : OpModSec → OpModSec}
    (_hBs2_o : IsOpen B_s2) (_hBs2_sub : B_s2 ⊆ V_st_s)
    (_hBto : IsOpen B_t) (_hBt_sub : B_t ⊆ V_st_t)
    (_hrZ_s : 0 < rZ_s) (_hrTh_s : 0 < rTh_s) (_hrZ_t : 0 < rZ_t) (_hrTh_t : 0 < rTh_t)
    (_hUss_sub : U_st_s ⊆ O1.UOp i2)
    (_hUs2t_o : IsOpen U_s2_tube) (_hUs2t_c : f1IsConic U_s2_tube) (_hUs2t_sub : U_s2_tube ⊆ U_st_s)
    (_hUs2t_phiInv : Set.MapsTo phiInv_s U_s2_tube (h3Tube B_s2 rZ_s rTh_s))
    (_hUs1_o : IsOpen U_s1_ov) (_hUs1_c : f1IsConic U_s1_ov) (_hUs1_OOp : U_s1_ov ⊆ O1.OOp i1 i2)
    (_hUs1_cs : Set.MapsTo (f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)) U_s1_ov U_s2_tube)
    (_hUtov_o : IsOpen U_t_ov) (_hUtov_c : f1IsConic U_t_ov)
    (_hUtov_dtgt : U_t_ov ⊆ opCompDtgt O1 O2 h i1 j1) (_hUtov_Ust : U_t_ov ⊆ U_st_t)
    (_hUtov_to_Us1 : Set.MapsTo (opCompPhaseMap O1 h i1 j1) U_t_ov U_s1_ov)
    (_hphi_Us2 : Set.MapsTo phi_s (h3Tube B_s2 rZ_s rTh_s) U_s2_tube)
    (_hphit_an : AnalyticOnNhd ℂ phi_t (h3Tube V_st_t rZ_t rTh_t))
    (_hphit_hom : ∀ q ∈ h3Tube V_st_t rZ_t rTh_t, ∀ c : ℂ, c ≠ 0 →
      phi_t (q.1, c • q.2) = ((phi_t q).1, c • (phi_t q).2))
    (_hphit_lam : ∀ q ∈ h3Tube V_st_t rZ_t rTh_t ∩ h3Lambda0Set,
      let q2 := (h3BaseQ q 0, h3BaseQ q 1)
      ∃ t' : ℂ, t' ≠ 0 ∧ phi_t q =
        f1ContactToPhase (atlasCoord O2.phiY (O2.Q (h.base 0) (O2.modPatch j1).1 (O2.modPatch j1).2 q2) j1) t')
    (_hstInvs_sl : f1IsSheafLocalOpMap (h3Tube V_st_s rZ_s rTh_s) U_st_s stInv_s phiInv_s)
    (_hsts_inv_r : ∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_st_s rZ_s rTh_s →
      ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (st_s (stInv_s Q)) Q)
    (_hstt_sl : f1IsSheafLocalOpMap U_st_t (h3Tube V_st_t rZ_t rTh_t) st_t phi_t)
    (_hiso_s : ∀ V'' : Set H3ModQ, IsOpen V'' → V'' ⊆ V_st_s →
      let W'' : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'' ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 →
        opModEqOn W'' m1 m2 → opModEqOn W'' (iso_s m1) (iso_s m2) ∧ opModEqOn W'' (isoInv_s m1) (isoInv_s m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 →
        opModEqOn W'' (iso_s (opModAdd m1 m2)) (opModAdd (iso_s m1) (iso_s m2)) ∧
        opModEqOn W'' (isoInv_s (opModAdd m1 m2)) (opModAdd (isoInv_s m1) (isoInv_s m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W'' v →
        opModEqOn W'' (iso_s (opModSmul c v)) (opModSmul c (iso_s v)) ∧
        opModEqOn W'' (isoInv_s (opModSmul c v)) (opModSmul c (isoInv_s v))) ∧
      (∀ d v, opModIsAnalytic d W'' v → opModIsAnalytic d W'' (iso_s v) ∧ opModIsAnalytic d W'' (isoInv_s v)) ∧
      (∀ d v, opModIsAnalytic d W'' v → opModEqOn W'' (isoInv_s (iso_s v)) v ∧ opModEqOn W'' (iso_s (isoInv_s v)) v) ∧
      (∀ (U'' : Set F1PhasePt) (rZ'' rTh'' : ℝ), 0 < rZ'' → rZ'' ≤ rZ_s → 0 < rTh'' → rTh'' ≤ rTh_s →
        IsOpen U'' → f1IsConic U'' → U'' ⊆ U_st_s → Set.MapsTo phi_s (h3Tube V'' rZ'' rTh'') U'' →
        ∀ m d P v, f1ZIsAnalytic m U'' P → opModIsAnalytic d W'' v →
          opModEqOn W'' (iso_s (O1.modAct 0 i2 P v)) (opStdModAct m d (st_s P) (iso_s v))))
    (_hiso_t : ∀ V'' : Set H3ModQ, IsOpen V'' → V'' ⊆ V_st_t →
      let W'' : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V'' ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 →
        opModEqOn W'' m1 m2 → opModEqOn W'' (iso_t m1) (iso_t m2) ∧ opModEqOn W'' (isoInv_t m1) (isoInv_t m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W'' m1 → opModIsAnalytic d W'' m2 →
        opModEqOn W'' (iso_t (opModAdd m1 m2)) (opModAdd (iso_t m1) (iso_t m2)) ∧
        opModEqOn W'' (isoInv_t (opModAdd m1 m2)) (opModAdd (isoInv_t m1) (isoInv_t m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W'' v →
        opModEqOn W'' (iso_t (opModSmul c v)) (opModSmul c (iso_t v)) ∧
        opModEqOn W'' (isoInv_t (opModSmul c v)) (opModSmul c (isoInv_t v))) ∧
      (∀ d v, opModIsAnalytic d W'' v → opModIsAnalytic d W'' (iso_t v) ∧ opModIsAnalytic d W'' (isoInv_t v)) ∧
      (∀ d v, opModIsAnalytic d W'' v → opModEqOn W'' (isoInv_t (iso_t v)) v ∧ opModEqOn W'' (iso_t (isoInv_t v)) v) ∧
      (∀ (U'' : Set F1PhasePt) (rZ'' rTh'' : ℝ), 0 < rZ'' → rZ'' ≤ rZ_t → 0 < rTh'' → rTh'' ≤ rTh_t →
        IsOpen U'' → f1IsConic U'' → U'' ⊆ U_st_t → Set.MapsTo phi_t (h3Tube V'' rZ'' rTh'') U'' →
        ∀ m d P v, f1ZIsAnalytic m U'' P → opModIsAnalytic d W'' v →
          opModEqOn W'' (iso_t (O2.modAct (h.base 0) j1 P v)) (opStdModAct m d (st_t P) (iso_t v))))
    (_hLs2_tube : OpModDomLiftsInto O1 0 i2 U_s2_tube {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0})
    (_hLt_ov : OpModDomLiftsInto O2 (h.base 0) j1 U_t_ov {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0})
    (M : OpModSec → OpModSec)
    (_hMc : ∀ d m1 m2,
      opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0} m1 →
      opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0} m2 →
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0} m1 m2 →
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0} (M m1) (M m2))
    (_hMa : ∀ d m1 m2,
      opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0} m1 →
      opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0} m2 →
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0} (M (opModAdd m1 m2)) (opModAdd (M m1) (M m2)))
    (_hMs : ∀ d (c : ℂ) v,
      opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0} v →
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0} (M (opModSmul c v)) (opModSmul c (M v)))
    (_hMan : ∀ d v,
      opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0} v →
      opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0} (M v))
    (_hMsem : ∀ m d P v, f1ZIsAnalytic m U_s2_tube P →
      opModIsAnalytic d {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0} v →
      opModEqOn {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0}
        (M (O1.modAct 0 i2 P v)) (O2.modAct (h.base 0) j1 (kOp i1 j1 (O1.phiOp i1 i2 P)) (M v))),
    h4IsOpModSemiOn (h3Tube B_s2 rZ_s rTh_s)
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_s2 ∧ pt.2 ≠ 0}
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ B_t ∧ pt.2 ≠ 0}
      h4GermStdModAct h4GermStdModAct
      (fun P => st_t (kOp i1 j1 (O1.phiOp i1 i2 (stInv_s P))))
      (fun v => iso_t (M (isoInv_s v))))

end ProjectiveTwistorEinsteinGerms.Cards
