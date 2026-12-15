module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_retained_physical_straightening_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-! Local packages for the framed module comparison in H.4. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

/-- One retained physical local map, on the actual selected source and
target rays, with both old straightening packets. -/
def T_j_6e_h3d_actual_fixed_ray_retained_physical_local_map_v1 : Prop :=
  ∀
    {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ}
    {kOp : ι → κ → F1ZSym → F1ZSym}
    (_hAt1 : IsHoloAtlas 5 O1.UY O1.OY O1.phiY)
    (_hAt2 : IsHoloAtlas 5 O2.UY O2.OY O2.phiY)
    (_hSky1 : IsSkyAt O1.OY O1.phiY O1.alphaY O1.cY O1.Q 0)
    (_hSky2 : IsSkyAt O2.OY O2.phiY O2.alphaY O2.cY O2.Q (h.base 0))
    (_hHol1 : ∀ ab1 ab2, IsAtlasHolOn O1.OY O1.phiY Set.univ (fun z : ℂ × ℂ => O1.Q 0 ab1 ab2 z))
    (_hDarb1 : ∀ i, ∀ y ∈ O1.UY i, ∀ w : P9Pt, O1.alphaY i y w = p81ContactForm y w)
    (_hDarb2 : ∀ j, ∀ y ∈ O2.UY j, ∀ w : P9Pt, O2.alphaY j y w = p81ContactForm y w)
    (_hUOp1 : ∀ i, IsOpen (O1.UOp i) ∧ f1IsConic (O1.UOp i) ∧ O1.UOp i ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O1.UOp i) (O1.UY i))
    (_hUOp2 : ∀ j, IsOpen (O2.UOp j) ∧ f1IsConic (O2.UOp j) ∧ O2.UOp j ⊆ f1ConicSector ∧
      Set.MapsTo f1PhaseToContact (O2.UOp j) (O2.UY j))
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
    (_hCover : ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ),
      ∃ (i' : ι) (j' : κ) (q' : ℂ × ℂ),
        P1P1Same ab1' ab2' z' (O2.modPatch j').1 (O2.modPatch j').2 q' ∧
        (q', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i' j')
    (i : ι) (j : κ)
    (_hkOp : f1IsSheafLocalOpMap (O1.UOp i) (opCompDtgt O1 O2 h i j) (kOp i j)
      (opCompPhaseMap O1 h i j))
    (q0 q0' : ℂ × ℂ) (_hdtgt0 : (q0', (1 : ℂ)) ∈ opCompModDtgtV2 O1 O2 h i j)
    (_hdsrc0 : (q0, (1 : ℂ)) ∈ opCompModDsrc O1 O2 h i j)
    (_hmaps0 : AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
      (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 q0)
      (O2.Q (h.base 0) (O2.modPatch j).1 (O2.modPatch j).2 q0')),
    let x2 : MPt := h.base 0
    ∃ (r_t : ℝ) (V_s : Set H3ModQ) (F FInv : OpModSec → OpModSec)
      (χ χInv : H3ModQ → H3ModQ) (lam J : H3ModQ → ℂ)
      (phi1 phi1Inv phi2 phi2Inv Φ : F1PhasePt → F1PhasePt)
      (iso1 iso1Inv iso2 iso2Inv τ τInv : OpModSec → OpModSec),
      0 < r_t ∧
      let V_t : Set H3ModQ := Metric.ball ![q0'.1, q0'.2] r_t
      let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0}
      let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}
      IsOpen V_s ∧ IsPreconnected V_s ∧
      W_s ⊆ opCompModDsrcV2 O1 O2 h i j ∧
      W_t ⊆ opCompModDtgtV2 O1 O2 h i j ∧
      AnalyticOnNhd ℂ χ V_t ∧ AnalyticOnNhd ℂ χInv V_s ∧
      (∀ q ∈ V_t, χ q ∈ V_s ∧ χInv (χ q) = q ∧
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
          (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ q 0, χ q 1))
          (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 (q 0, q 1))) ∧
      (∀ q ∈ V_s, χInv q ∈ V_t ∧ χ (χInv q) = q) ∧
      χ ![q0'.1,q0'.2] = ![q0.1,q0.2] ∧
      V_s = χ '' V_t ∧
      Φ = (fun pt => phi1Inv (opCompPhaseMap O1 h i j (phi2 pt))) ∧
      F = (fun v => iso2Inv (τ (iso1 v))) ∧
      FInv = (fun v => iso1Inv (τInv (iso2 v))) ∧
      AnalyticOnNhd ℂ J V_t ∧
      (∀ q ∈ V_t, lam q ≠ 0 ∧ J q ≠ 0 ∧
        J q ^ 2 =
          (fderiv ℂ (fun w => χ w 0) q ![1, 0] * fderiv ℂ (fun w => χ w 1) q ![0, 1] -
           fderiv ℂ (fun w => χ w 0) q ![0, 1] * fderiv ℂ (fun w => χ w 1) q ![1, 0])) ∧
      (∀ q ∈ V_t, ∀ t : ℂ, t ≠ 0 →
        let p_t : F1PhasePt := (![0, q 0, q 1], ![t, 0, 0])
        let p_s : F1PhasePt := (![0, χ q 0, χ q 1], ![lam q * t, 0, 0])
        Φ p_t = p_s ∧ opCompPhaseMap O1 h i j (phi2 p_t) = phi1 p_s ∧
        (∃ t_s : ℂ, t_s ≠ 0 ∧ phi1 p_s =
          f1ContactToPhase (atlasCoord O1.phiY
            (O1.Q 0 (O1.modPatch i).1 (O1.modPatch i).2 (χ q 0, χ q 1)) i) t_s) ∧
        (∃ t_t : ℂ, t_t ≠ 0 ∧ phi2 p_t =
          f1ContactToPhase (atlasCoord O2.phiY
            (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 (q 0, q 1)) j) t_t)) ∧
      (∀ V, IsOpen V → V ⊆ V_s → ∀ d v, opModIsAnalytic d (h1SymbolCone V) v →
        opModIsAnalytic d (h1SymbolCone V) (iso1 v)) ∧
      (∀ V, IsOpen V → V ⊆ V_t → ∀ d v, opModIsAnalytic d (h1SymbolCone V) v →
        opModIsAnalytic d (h1SymbolCone V) (iso2 v)) ∧
      (let e₁ := iso1Inv opModGen0
       opModIsAnalytic 0 W_s e₁ ∧
       opModEqOn W_s (iso1 e₁) opModGen0 ∧
       opModEqOn W_t (iso2 (F e₁)) (τ opModGen0) ∧
       (∀ pt ∈ W_t, opModPrincipal 0 (iso2 (F e₁)) pt.1 pt.2 = J ![pt.1.1, pt.1.2]) ∧
       ∀ (Va Vb : Set H3ModQ), IsOpen Va → Va ⊆ V_s → IsOpen Vb → Vb ⊆ V_t →
         Set.MapsTo χ Vb Va →
         ∀ (v : OpModSec), opModIsAnalytic 0 (h1SymbolCone Va) v → ∀ pt ∈ h1SymbolCone Vb,
           let q := (![pt.1.1, pt.1.2] : H3ModQ)
           let m₁ := opModPrincipal 0 (iso1 v) (χ q 0, χ q 1) (lam q * pt.2)
           opModPrincipal 0 (iso2 (F v)) pt.1 pt.2 = m₁ * J q ∧
           ∀ (m₂ : ℂ), m₁ ≠ 0 → m₂ ≠ 0 →
             let a := m₂ / (m₁ * J ![pt.1.1, pt.1.2])
             a ≠ 0 ∧ opModPrincipal 0 (iso2 (opModSmul a (F v))) pt.1 pt.2 = m₂) ∧
      (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s → IsOpen V2 → V2 ⊆ V_t →
        Set.MapsTo χ V2 V1 →
        let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
        let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
        (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
          opModEqOn W1 m1 m2 → opModEqOn W2 (F m1) (F m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
          opModEqOn W2 (F (opModAdd m1 m2)) (opModAdd (F m1) (F m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W1 v →
          opModEqOn W2 (F (opModSmul c v)) (opModSmul c (F v))) ∧
        (∀ d v, opModIsAnalytic d W1 v → opModIsAnalytic d W2 (F v)) ∧
        (∀ (U1 U2 : Set F1PhasePt),
          OpModDomLiftsInto O1 0 i U1 W1 → OpModDomLiftsInto O2 x2 j U2 W2 →
          U2 ⊆ opCompDtgt O1 O2 h i j → Set.MapsTo (opCompPhaseMap O1 h i j) U2 U1 →
          ∀ m d P v, f1ZIsAnalytic m U1 P → opModIsAnalytic d W1 v →
            opModEqOn W2 (F (O1.modAct 0 i P v)) (O2.modAct x2 j (kOp i j P) (F v)))) ∧
      (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s → IsOpen V2 → V2 ⊆ V_t →
        Set.MapsTo χInv V1 V2 →
        let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
        let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
        (∀ d m1 m2, opModIsAnalytic d W2 m1 → opModIsAnalytic d W2 m2 →
          opModEqOn W2 m1 m2 → opModEqOn W1 (FInv m1) (FInv m2)) ∧
        (∀ d m1 m2, opModIsAnalytic d W2 m1 → opModIsAnalytic d W2 m2 →
          opModEqOn W1 (FInv (opModAdd m1 m2)) (opModAdd (FInv m1) (FInv m2))) ∧
        (∀ d (c : ℂ) v, opModIsAnalytic d W2 v →
          opModEqOn W1 (FInv (opModSmul c v)) (opModSmul c (FInv v))) ∧
        (∀ d v, opModIsAnalytic d W2 v → opModIsAnalytic d W1 (FInv v))) ∧
      (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s → IsOpen V2 → V2 ⊆ V_t →
        Set.MapsTo χ V2 V1 → Set.MapsTo χInv V1 V2 →
        let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
        let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
        (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (FInv (F v)) v) ∧
        (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (F (FInv w)) w)) ∧
      Nonempty (H1RetainedPhysicalStraighteningV1 O1 0 i V_s phi1 phi1Inv iso1 iso1Inv) ∧
      Nonempty (H1RetainedPhysicalStraighteningV1 O2 x2 j V_t phi2 phi2Inv iso2 iso2Inv)
end ProjectiveTwistorEinsteinGerms.Cards

end
