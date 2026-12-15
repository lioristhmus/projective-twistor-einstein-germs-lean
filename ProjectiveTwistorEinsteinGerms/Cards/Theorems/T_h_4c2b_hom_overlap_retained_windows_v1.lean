module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_intrinsic_gr0_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix

/-- The two actual composites on a common refinement window have one scalar ratio.
At each physical graph point the window may be chosen inside given angular neighbourhoods.
The same witnesses give all four angular maps of the two comparisons and
the normalized overlap operator on the chosen phase window. The ratio is
unchanged under comparison on a smaller nonempty window. -/
def T_h_4c2b_hom_overlap_retained_windows_v1 : Prop :=
  ∀
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    {kOp : ι → κ → F1ZSym → F1ZSym} {TOp : ι → ι → κ → κ → F1ZSym}
    (_hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (_hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (_hCon1 : IsHoloContact O1.UY O1.OY O1.phiY O1.alphaY O1.cY)
    (_hCon2 : IsHoloContact O2.UY O2.OY O2.phiY O2.alphaY O2.cY)
    (_hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0)
    (_hSky2 : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q (h.base 0))
    (_hDarb1 : ∀ i, ∀ y ∈ O1.UY i, ∀ w : P9Pt, O1.alphaY i y w = p81ContactForm y w)
    (_hDarb2 : ∀ j, ∀ y ∈ O2.UY j, ∀ w : P9Pt, O2.alphaY j y w = p81ContactForm y w)
    (_hUOp1 : ∀ i, IsOpen (O1.UOp i) ∧ f1IsConic (O1.UOp i) ∧ O1.UOp i ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O1.UOp i) (O1.UY i))
    (_hUOp2 : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.UOp j) (O2.UY j))
    (_hOOp1 : ∀ i1 i2, IsOpen (O1.OOp i1 i2) ∧ f1IsConic (O1.OOp i1 i2) ∧ O1.OOp i1 i2 ⊆ O1.UOp i1 ∧
      Set.MapsTo f1PhaseToContact (O1.OOp i1 i2) (O1.OY i1 i2))
    (_hOOp2 : ∀ j1 j2, IsOpen (O2.OOp j1 j2) ∧ f1IsConic (O2.OOp j1 j2) ∧ O2.OOp j1 j2 ⊆ O2.UOp j1 ∧
      Set.MapsTo f1PhaseToContact (O2.OOp j1 j2) (O2.OY j1 j2))
    (_hSky1_OOp : ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 → ∀ i1 i2,
      AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i1 → AtlasInChart O1.OY (O1.Q 0 ab1 ab2 z) i2 →
      f1ContactToPhase (atlasCoord O1.phiY (O1.Q 0 ab1 ab2 z) i1) t ∈ O1.OOp i1 i2)
    (_hSky2_OOp : ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (t' : ℂ), t' ≠ 0 → ∀ j1 j2,
      AtlasInChart O2.OY (O2.Q (h.base 0) ab1' ab2' z') j1 → AtlasInChart O2.OY (O2.Q (h.base 0) ab1' ab2' z') j2 →
      f1ContactToPhase (atlasCoord O2.phiY (O2.Q (h.base 0) ab1' ab2' z') j1) t' ∈ O2.OOp j1 j2)
    (_hphiOp1 : ∀ i1 i2, f1IsSheafLocalOpMap (O1.UOp i2) (O1.OOp i1 i2) (O1.phiOp i1 i2)
      (f1ContactSymplect (O1.phiY i1 i2) (O1.cY i1 i2)))
    (_hphiOp2 : ∀ j1 j2, f1IsSheafLocalOpMap (O2.UOp j2) (O2.OOp j1 j2) (O2.phiOp j1 j2)
      (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2)))
    (_hStd1 : OpIsLocallyStandardModuleAtV2 O1 0)
    (_hStd2 : OpIsLocallyStandardModuleAtV2 O2 (h.base 0))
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
    (_hunit_coc : ∀ i i2 j j2 y y2, y ∈ h.Vsrc i → y2 ∈ h.Vsrc i2 →
      AtlasSame O1.OY O1.phiY (i, y) (i2, y2) →
      AtlasInChart O2.OY (h.f (i, y)) j → AtlasInChart O2.OY (h.f (i2, y2)) j2 →
      h.unit i2 j2 y2 * O1.cY i i2 y =
        O2.cY j j2 (atlasCoord O2.phiY (h.f (i, y)) j) * h.unit i j y)
    {i1 i2 : ι} {j1 j2 : κ}
    (_hkOp1 : f1IsSheafLocalOpMap (O1.UOp i1) (opCompDtgt O1 O2 h i1 j1) (kOp i1 j1) (opCompPhaseMap O1 h i1 j1))
    (_hkOp2 : f1IsSheafLocalOpMap (O1.UOp i2) (opCompDtgt O1 O2 h i2 j2) (kOp i2 j2) (opCompPhaseMap O1 h i2 j2))
    (_hTOp12 :
      let Dov := opCompDov O1 O2 h i1 i2 j1 j2
      f1ZIsAnalytic 0 Dov (TOp i1 i2 j1 j2) ∧
      f1FirstUnitClass Dov (TOp i1 i2 j1 j2) ∧
      f1ZEqOn Dov (f1ZProd 0 0 (f1ZAdjoint 0 (TOp i1 i2 j1 j2)) (TOp i1 i2 j1 j2)) f1ZOne ∧
      f1ZEqOn Dov (f1ZProd 0 0 (TOp i1 i2 j1 j2) (f1ZAdjoint 0 (TOp i1 i2 j1 j2))) f1ZOne ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ O1.UOp i2 →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q => opCompPhaseMap O1 h i2 j2 (f1ContactSymplect (O2.phiY j1 j2) (O2.cY j1 j2) q))
          V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (kOp i1 j1 (O1.phiOp i1 i2 P))
            (f1ZProd m 0 (f1ZProd 0 m (TOp i1 i2 j1 j2) (O2.phiOp j1 j2 (kOp i2 j2 P)))
              (f1ZAdjoint 0 (TOp i1 i2 j1 j2))))
    {V_s1 V_t1 V_s2 V_t2 : Set H3ModQ}
    {F1 F1Inv F2 : OpModSec → OpModSec}
    {χ1 χInv1 χ2 χInv2 : H3ModQ → H3ModQ}
    (_hVs1_o : IsOpen V_s1) (_hVt1_o : IsOpen V_t1) (_hVs2_o : IsOpen V_s2) (_hVt2_o : IsOpen V_t2)
    (_hWs1_sub : {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s1 ∧ pt.2 ≠ 0} ⊆ opCompModDsrcV2 O1 O2 h i1 j1)
    (_hWt1_sub : {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t1 ∧ pt.2 ≠ 0} ⊆ opCompModDtgtV2 O1 O2 h i1 j1)
    (_hWs2_sub : {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s2 ∧ pt.2 ≠ 0} ⊆ opCompModDsrcV2 O1 O2 h i2 j2)
    (_hWt2_sub : {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t2 ∧ pt.2 ≠ 0} ⊆ opCompModDtgtV2 O1 O2 h i2 j2)
    (_hχ1_an : AnalyticOnNhd ℂ χ1 V_t1) (_hχInv1_an : AnalyticOnNhd ℂ χInv1 V_s1)
    (_hχ2_an : AnalyticOnNhd ℂ χ2 V_t2) (_hχInv2_an : AnalyticOnNhd ℂ χInv2 V_s2)
    (_hχ1_p : ∀ q ∈ V_t1, χ1 q ∈ V_s1 ∧ χInv1 (χ1 q) = q ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 (O1.modPatch i1).1 (O1.modPatch i1).2 (χ1 q 0, χ1 q 1))
        (O2.Q (h.base 0) (O2.modPatch j1).1 (O2.modPatch j1).2 (q 0, q 1)))
    (_hχInv1_p : ∀ q ∈ V_s1, χInv1 q ∈ V_t1 ∧ χ1 (χInv1 q) = q)
    (_hχ2_p : ∀ q ∈ V_t2, χ2 q ∈ V_s2 ∧ χInv2 (χ2 q) = q ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q 0 (O1.modPatch i2).1 (O1.modPatch i2).2 (χ2 q 0, χ2 q 1))
        (O2.Q (h.base 0) (O2.modPatch j2).1 (O2.modPatch j2).2 (q 0, q 1)))
    (_hχInv2_p : ∀ q ∈ V_s2, χInv2 q ∈ V_t2 ∧ χ2 (χInv2 q) = q)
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
        OpModDomLiftsInto O1 0 i1 U1 W1 → OpModDomLiftsInto O2 (h.base 0) j1 U2 W2 →
        U2 ⊆ opCompDtgt O1 O2 h i1 j1 → Set.MapsTo (opCompPhaseMap O1 h i1 j1) U2 U1 →
        ∀ m d P v, f1ZIsAnalytic m U1 P → opModIsAnalytic d W1 v →
          opModEqOn W2 (F1 (O1.modAct 0 i1 P v)) (O2.modAct (h.base 0) j1 (kOp i1 j1 P) (F1 v))))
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
        OpModDomLiftsInto O1 0 i2 U1 W1 → OpModDomLiftsInto O2 (h.base 0) j2 U2 W2 →
        U2 ⊆ opCompDtgt O1 O2 h i2 j2 → Set.MapsTo (opCompPhaseMap O1 h i2 j2) U2 U1 →
        ∀ m d P v, f1ZIsAnalytic m U1 P → opModIsAnalytic d W1 v →
          opModEqOn W2 (F2 (O1.modAct 0 i2 P v)) (O2.modAct (h.base 0) j2 (kOp i2 j2 P) (F2 v))))
    (_hF2_surj : ∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s2 → IsOpen V2 → V2 ⊆ V_t2 →
      Set.MapsTo χ2 V2 V1 → Set.MapsTo χInv2 V1 V2 →
      ∀ d w, opModIsAnalytic d (h1SymbolCone V2) w →
        ∃ v, opModIsAnalytic d (h1SymbolCone V1) v ∧ opModEqOn (h1SymbolCone V2) (F2 v) w)
    {u0' u0'' : H3ModQ} (_hu0'1 : u0' ∈ V_t1) (_hu0''2 : u0'' ∈ V_t2)
    (_hp1_0 : P1P1Same (O2.modPatch j1).1 (O2.modPatch j1).2 (u0' 0, u0' 1)
      (O2.modPatch j2).1 (O2.modPatch j2).2 (u0'' 0, u0'' 1))
    {N_s N_t : Set H3ModQ}
    (_hNs_o : IsOpen N_s) (_hNt_o : IsOpen N_t)
    (_hNs0 : χ2 u0'' ∈ N_s) (_hNt0 : u0' ∈ N_t),
    let x2 : MPt := h.base 0
    let _σ1 := O1.modPatch i1
    let _σ2 := O1.modPatch i2
    let τ1 := O2.modPatch j1
    let τ2 := O2.modPatch j2
    let q1' := (u0' 0, u0' 1)
    let q2' := p1p1Coord τ1 τ2 q1'
    let q1 := (χ1 u0' 0, χ1 u0' 1)
    let q2 := (χ2 u0'' 0, χ2 u0'' 1)
    ∃ (B_s1 B_s2 B_t B_t2 : Set H3ModQ) (U_s1 U_s2 U_t U_t2 : Set F1PhasePt),
      let W_s1 := h1SymbolCone B_s1
      let W_s2 := h1SymbolCone B_s2
      let W_t := h1SymbolCone B_t
      let W_t2 := h1SymbolCone B_t2
      let L := fun v => F1 (O1.tauMod 0 i1 i2 v)
      let R := fun v => O2.modAct x2 j1 (TOp i1 i2 j1 j2) (O2.tauMod x2 j1 j2 (F2 v))
      IsOpen B_s1 ∧ IsOpen B_s2 ∧ IsOpen B_t ∧ IsOpen B_t2 ∧
      OpModDomLiftsInto O1 0 i1 U_s1 W_s1 ∧ OpModDomLiftsInto O1 0 i2 U_s2 W_s2 ∧
      OpModDomLiftsInto O2 x2 j1 U_t W_t ∧ OpModDomLiftsInto O2 x2 j2 U_t2 W_t2 ∧
      (q1, (1 : ℂ)) ∈ W_s1 ∧ (q2, (1 : ℂ)) ∈ W_s2 ∧
      (q1', (1 : ℂ)) ∈ W_t ∧ (q2', (1 : ℂ)) ∈ W_t2 ∧
      B_s1 ⊆ V_s1 ∧ B_s2 ⊆ V_s2 ∩ N_s ∧ B_t ⊆ V_t1 ∩ N_t ∧ B_t2 ⊆ V_t2 ∧
      OpModOvPair O1 0 i1 i2 W_s2 W_s1 ∧ OpModOvPair O2 x2 j1 j2 W_t2 W_t ∧
      Set.MapsTo χ1 B_t B_s1 ∧ Set.MapsTo χInv1 B_s1 B_t ∧
      Set.MapsTo χ2 B_t2 B_s2 ∧ Set.MapsTo χInv2 B_s2 B_t2 ∧
      f1ZIsAnalytic 0 U_t (TOp i1 i2 j1 j2) ∧ f1FirstUnitClass U_t (TOp i1 i2 j1 j2) ∧
      ∃ c : ℂ, c ≠ 0 ∧
        (∀ d v, opModIsAnalytic d W_s2 v → opModEqOn W_t (L v) (opModSmul c (R v))) ∧
        (∀ (B_s' : Set H3ModQ) (W_t' : Set ((ℂ × ℂ) × ℂ)),
          IsOpen B_s' → B_s' ⊆ B_s2 → W_t' ⊆ W_t → W_t'.Nonempty →
          ∀ c' : ℂ,
          (∀ d v, opModIsAnalytic d (h1SymbolCone B_s') v →
            opModEqOn W_t' (L v) (opModSmul c' (R v))) → c' = c)

end ProjectiveTwistorEinsteinGerms.Cards

end
