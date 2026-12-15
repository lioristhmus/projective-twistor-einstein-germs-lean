module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_germ_line_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Set

/-- Two actual physical comparisons on compatible windows are normalized
with the original angular calibrations. The filtered square and the image
of the nonzero vector use the same comparison maps and overlap operator. -/
def T_h_4c2b_slit_angular_four_window_v1 : Prop :=
  ∀ {ι κ : Type} {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {i1 i2 : ι} {j1 j2 : κ}
    (x : MPt) {Xs Xt : Set MPt} {Vs1 Vs2 Vt1 Vt2 : Set H3ModQ}
    {As1 As2 At1 At2 : MPt → OpModSec → OpModSec}
    (S1 : H1SlitProjectiveGermLineV1 (fun _ => O1) id i1 Xs Vs1 As1)
    (S2 : H1SlitProjectiveGermLineV1 (fun _ => O1) id i2 Xs Vs2 As2)
    (T1 : H1SlitProjectiveGermLineV1 (fun _ => O2) id j1 Xt Vt1 At1)
    (T2 : H1SlitProjectiveGermLineV1 (fun _ => O2) id j2 Xt Vt2 At2)
    (hxs : x ∈ Xs) (hxt : h.base x ∈ Xt)
    (F1 F2 : OpModSec → OpModSec) (T : F1ZSym) (c γ1 γ2 : ℂ),
    h1IsAngularGermLineTransitionV1 S1 S2 → h1IsAngularGermLineTransitionV1 T1 T2 →
    OpIsLocallyStandardModuleAtV2 O1 x → OpIsLocallyStandardModuleAtV2 O2 (h.base x) →
    c ≠ 0 → γ1 ≠ 0 → γ2 ≠ 0 → O1.coneFrame x ≠ 0 → O2.coneFrame (h.base x) ≠ 0 →
    ∀ (Bs1 Bs2 Bt1 Bt2 : Set H3ModQ),
    IsOpen Bs1 → ∀ (subS1 : Bs1 ⊆ Vs1), IsOpen Bs2 → ∀ (subS2 : Bs2 ⊆ Vs2),
    IsOpen Bt1 → ∀ (subT1 : Bt1 ⊆ Vt1), IsOpen Bt2 → ∀ (subT2 : Bt2 ⊆ Vt2),
    let Ws1 := h1SymbolCone Bs1
    let Ws2 := h1SymbolCone Bs2
    let Wt1 := h1SymbolCone Bt1
    let Wt2 := h1SymbolCone Bt2
    ∀ (Us1 Us2 Ut1 Ut2 : Set F1PhasePt)
      (Ls1 : OpModDomLiftsInto O1 x i1 Us1 Ws1)
      (Ls2 : OpModDomLiftsInto O1 x i2 Us2 Ws2)
      (Lt1 : OpModDomLiftsInto O2 (h.base x) j1 Ut1 Wt1)
      (Lt2 : OpModDomLiftsInto O2 (h.base x) j2 Ut2 Wt2),
    OpModOvPair O1 x i1 i2 Ws2 Ws1 → OpModOvPair O2 (h.base x) j1 j2 Wt2 Wt1 →
    ∀ (ps1 ps2 pt1 pt2 : (ℂ × ℂ) × ℂ),
    ∀ (hs1 : ps1 ∈ Ws1) (hs2 : ps2 ∈ Ws2) (ht1 : pt1 ∈ Wt1) (ht2 : pt2 ∈ Wt2),
    let hps1 : ps1 ∈ h1SymbolCone Vs1 := ⟨subS1 hs1.1,hs1.2⟩
    let hps2 : ps2 ∈ h1SymbolCone Vs2 := ⟨subS2 hs2.1,hs2.2⟩
    let hpt1 : pt1 ∈ h1SymbolCone Vt1 := ⟨subT1 ht1.1,ht1.2⟩
    let hpt2 : pt2 ∈ h1SymbolCone Vt2 := ⟨subT2 ht2.1,ht2.2⟩
    p1p1Coord (O1.modPatch i1) (O1.modPatch i2) ps1.1 = ps2.1 →
    p1p1Coord (O2.modPatch j1) (O2.modPatch j2) pt1.1 = pt2.1 →
    let y1 := atlasCoord O1.phiY (O1.Q x (O1.modPatch i1).1 (O1.modPatch i1).2 ps1.1) i1
    let y2 := atlasCoord O1.phiY (O1.Q x (O1.modPatch i2).1 (O1.modPatch i2).2 ps2.1) i2
    let y1' := atlasCoord O2.phiY (O2.Q (h.base x) (O2.modPatch j1).1 (O2.modPatch j1).2 pt1.1) j1
    let u1 := h.unit i1 j1 y1
    let u2 := h.unit i2 j2 y2
    let cs := O1.cY i1 i2 y1
    let ct := O2.cY j1 j2 y1'
    u1 ≠ 0 → u2 ≠ 0 → cs ≠ 0 → ct ≠ 0 → u2 * cs = ct * u1 →
    let ks1 := O1.skyFrame x i1 ps1.1
    let ks2 := O1.skyFrame x i2 ps2.1
    let kt1 := O2.skyFrame (h.base x) j1 pt1.1
    let kt2 := O2.skyFrame (h.base x) j2 pt2.1
    let τs := O1.tauMod x i1 i2
    let τt := O2.tauMod (h.base x) j1 j2
    f1ZIsAnalytic 0 Ut1 T →
    f1Principal 0 T (h1SymbolSkyLift O2 (h.base x) j1 pt1) = 1 →
    (∀ v : H1SymbolSection Ws1, ∀ hv : opModIsAnalytic 0 Wt1 (F1 v.val),
      h1GermAngularReadV1 T1 (h.base x) hxt pt1 hpt1 (Quot.mk _ ⟨Ut1,Wt1,Lt1,ht1,⟨F1 v.val,hv⟩⟩) =
        γ1 * (h1GermAngularReadV1 S1 x hxs ps1 hps1 (Quot.mk _ ⟨Us1,Ws1,Ls1,hs1,v⟩))) →
    (∀ v : H1SymbolSection Ws2, ∀ hv : opModIsAnalytic 0 Wt2 (F2 v.val),
      h1GermAngularReadV1 T2 (h.base x) hxt pt2 hpt2 (Quot.mk _ ⟨Ut2,Wt2,Lt2,ht2,⟨F2 v.val,hv⟩⟩) =
        γ2 * (h1GermAngularReadV1 S2 x hxs ps2 hps2 (Quot.mk _ ⟨Us2,Ws2,Ls2,hs2,v⟩))) →
    (∀ d v, opModIsAnalytic d Ws1 v → opModIsAnalytic d Wt1 (F1 v)) →
    (∀ d v, opModIsAnalytic d Ws2 v → opModIsAnalytic d Wt2 (F2 v)) →
    (∀ d v, opModIsAnalytic d Ws2 v →
      opModEqOn Wt1 (F1 (τs v)) (opModSmul c (O2.modAct (h.base x) j1 T (τt (F2 v))))) →
    (∀ (a : ℂ) (v : H1SymbolSection Ws2),
      opModPrincipal 0 (As2 x (opModSmul a v.val)) ps2.1 ps2.2 =
        a * opModPrincipal 0 (As2 x v.val) ps2.1 ps2.2) →
    (∀ (a : ℂ) (v : H1SymbolSection Wt1),
      opModPrincipal 0 (At1 (h.base x) (opModSmul a v.val)) pt1.1 pt1.2 =
        a * opModPrincipal 0 (At1 (h.base x) v.val) pt1.1 pt1.2) →
    (∀ (a : ℂ) (v : H1SymbolSection Wt2),
      opModPrincipal 0 (At2 (h.base x) (opModSmul a v.val)) pt2.1 pt2.2 =
        a * opModPrincipal 0 (At2 (h.base x) v.val) pt2.1 pt2.2) →
    ∀ (e : H1SymbolSection Ws2),
    opModPrincipal 0 (As2 x e.val) ps2.1 ps2.2 = 1 →
    let η1 := γ1 / (u1⁻¹ * kt1 / ks1)
    let η2 := γ2 / (u2⁻¹ * kt2 / ks2)
    let ρ := O2.coneFrame (h.base x) / O1.coneFrame x
    ρ ≠ 0 ∧ η1 ≠ 0 ∧ η2 ≠ 0 ∧ η1 = c * η2 ∧
    (∀ d v, opModIsAnalytic d Ws2 v →
      opModEqOn Wt1 (opModSmul (ρ / η1) (F1 (τs v)))
        (O2.modAct (h.base x) j1 T (τt (opModSmul (ρ / η2) (F2 v))))) ∧
    ∃ eM : H1SymbolSection Ws2,
      h1GermAngularReadV1 S2 x hxs ps2 hps2 (Quot.mk _ ⟨Us2,Ws2,Ls2,hs2,eM⟩) =
        ks2 * O1.coneFrame x ∧
      ∃ hM : opModIsAnalytic 0 Wt2 (opModSmul (ρ / η2) (F2 eM.val)),
        h1GermAngularReadV1 T2 (h.base x) hxt pt2 hpt2
          (Quot.mk _ ⟨Ut2,Wt2,Lt2,ht2,⟨opModSmul (ρ / η2) (F2 eM.val),hM⟩⟩) =
          u2⁻¹ * (kt2 * O2.coneFrame (h.base x))

end ProjectiveTwistorEinsteinGerms.Cards

end
