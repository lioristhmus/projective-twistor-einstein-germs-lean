module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_moving_quantized_local_maps_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_quantized_atlas_arrow_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2c_chosen_chart_restriction_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_local_sky_module_data_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_germ_line_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology Matrix BigOperators

/-- The actual witnesses selected together at one sky point for a fixed
physical arrow and quantization. The calibrated-root clause belongs to
this same pair of module maps and this same pair of standardizations. -/
structure H4FinitePhysicalParentV1 {ι κ : Type}
    (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (k : ι → κ → F1ZSym → F1ZSym) where
  i : ι
  j : κ
  center : ℂ × ℂ
  center_dom : (center, (1 : ℂ)) ∈ h4ModTgtAtV1 O1 O2 h 0 i j
  radius : ℝ
  source : Set H3ModQ
  forward : OpModSec → OpModSec
  reverse : OpModSec → OpModSec
  angle : H3ModQ → H3ModQ
  angleInv : H3ModQ → H3ModQ
  lam : H3ModQ → ℂ
  J : H3ModQ → ℂ
  phi1 : F1PhasePt → F1PhasePt
  phi1Inv : F1PhasePt → F1PhasePt
  phi2 : F1PhasePt → F1PhasePt
  phi2Inv : F1PhasePt → F1PhasePt
  phase : F1PhasePt → F1PhasePt
  iso1 : OpModSec → OpModSec
  iso1Inv : OpModSec → OpModSec
  iso2 : OpModSec → OpModSec
  iso2Inv : OpModSec → OpModSec
  transport : OpModSec → OpModSec
  transportInv : OpModSec → OpModSec
  spec :
    let x : MPt := 0
    let x2 := h.base x
    0 < radius ∧
    let V_t : Set H3ModQ := Metric.ball ![center.1, center.2] radius
    let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ source ∧ pt.2 ≠ 0}
    let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}
    IsOpen source ∧ IsPreconnected source ∧
    W_s ⊆ h4ModSrcAtV1 O1 O2 h x i j ∧
    W_t ⊆ h4ModTgtAtV1 O1 O2 h x i j ∧
    AnalyticOnNhd ℂ angle V_t ∧ AnalyticOnNhd ℂ angleInv source ∧
    (∀ q ∈ V_t, angle q ∈ source ∧ angleInv (angle q) = q ∧
      AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
        (O1.Q x (O1.modPatch i).1 (O1.modPatch i).2 (angle q 0, angle q 1))
        (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 (q 0, q 1))) ∧
    (∀ q ∈ source, angleInv q ∈ V_t ∧ angle (angleInv q) = q) ∧
    source = angle '' V_t ∧
    phase = (fun pt => phi1Inv (opCompPhaseMap O1 h i j (phi2 pt))) ∧
    forward = (fun v => iso2Inv (transport (iso1 v))) ∧
    reverse = (fun v => iso1Inv (transportInv (iso2 v))) ∧
    AnalyticOnNhd ℂ J V_t ∧
    (∀ q ∈ V_t, lam q ≠ 0 ∧ J q ≠ 0 ∧
      J q ^ 2 =
        (fderiv ℂ (fun w => angle w 0) q ![1, 0] * fderiv ℂ (fun w => angle w 1) q ![0, 1] -
         fderiv ℂ (fun w => angle w 0) q ![0, 1] * fderiv ℂ (fun w => angle w 1) q ![1, 0])) ∧
    (∀ q ∈ V_t, ∀ t : ℂ, t ≠ 0 →
      let p_t : F1PhasePt := (![0, q 0, q 1], ![t, 0, 0])
      let p_s : F1PhasePt := (![0, angle q 0, angle q 1], ![lam q * t, 0, 0])
      phase p_t = p_s ∧ opCompPhaseMap O1 h i j (phi2 p_t) = phi1 p_s ∧
      (∃ t_s : ℂ, t_s ≠ 0 ∧ phi1 p_s =
        f1ContactToPhase (atlasCoord O1.phiY
          (O1.Q x (O1.modPatch i).1 (O1.modPatch i).2 (angle q 0, angle q 1)) i) t_s) ∧
      (∃ t_t : ℂ, t_t ≠ 0 ∧ phi2 p_t =
        f1ContactToPhase (atlasCoord O2.phiY
          (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 (q 0, q 1)) j) t_t)) ∧
    (∀ V, IsOpen V → V ⊆ source → ∀ d v, opModIsAnalytic d (h1SymbolCone V) v →
      opModIsAnalytic d (h1SymbolCone V) (iso1 v)) ∧
    (∀ V, IsOpen V → V ⊆ V_t → ∀ d v, opModIsAnalytic d (h1SymbolCone V) v →
      opModIsAnalytic d (h1SymbolCone V) (iso2 v)) ∧
    (let e₁ := iso1Inv opModGen0
     opModIsAnalytic 0 W_s e₁ ∧
     opModEqOn W_s (iso1 e₁) opModGen0 ∧
     opModEqOn W_t (iso2 (forward e₁)) (transport opModGen0) ∧
     (∀ pt ∈ W_t, opModPrincipal 0 (iso2 (forward e₁)) pt.1 pt.2 = J ![pt.1.1, pt.1.2]) ∧
     ∀ (Va Vb : Set H3ModQ), IsOpen Va → Va ⊆ source → IsOpen Vb → Vb ⊆ V_t →
       Set.MapsTo angle Vb Va →
       ∀ (v : OpModSec), opModIsAnalytic 0 (h1SymbolCone Va) v → ∀ pt ∈ h1SymbolCone Vb,
         let q := (![pt.1.1, pt.1.2] : H3ModQ)
         let m₁ := opModPrincipal 0 (iso1 v) (angle q 0, angle q 1) (lam q * pt.2)
         opModPrincipal 0 (iso2 (forward v)) pt.1 pt.2 = m₁ * J q ∧
         ∀ (m₂ : ℂ), m₁ ≠ 0 → m₂ ≠ 0 →
           let a := m₂ / (m₁ * J ![pt.1.1, pt.1.2])
           a ≠ 0 ∧ opModPrincipal 0 (iso2 (opModSmul a (forward v))) pt.1 pt.2 = m₂) ∧
    (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ source → IsOpen V2 → V2 ⊆ V_t →
      Set.MapsTo angle V2 V1 →
      let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
      let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
        opModEqOn W1 m1 m2 → opModEqOn W2 (forward m1) (forward m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W1 m1 → opModIsAnalytic d W1 m2 →
        opModEqOn W2 (forward (opModAdd m1 m2)) (opModAdd (forward m1) (forward m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W1 v →
        opModEqOn W2 (forward (opModSmul c v)) (opModSmul c (forward v))) ∧
      (∀ d v, opModIsAnalytic d W1 v → opModIsAnalytic d W2 (forward v)) ∧
      (∀ (U1 U2 : Set F1PhasePt),
        OpModDomLiftsInto O1 x i U1 W1 → OpModDomLiftsInto O2 x2 j U2 W2 →
        U2 ⊆ opCompDtgt O1 O2 h i j → Set.MapsTo (opCompPhaseMap O1 h i j) U2 U1 →
        ∀ m d P v, f1ZIsAnalytic m U1 P → opModIsAnalytic d W1 v →
          opModEqOn W2 (forward (O1.modAct x i P v)) (O2.modAct x2 j (k i j P) (forward v)))) ∧
    (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ source → IsOpen V2 → V2 ⊆ V_t →
      Set.MapsTo angleInv V1 V2 →
      let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
      let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
      (∀ d m1 m2, opModIsAnalytic d W2 m1 → opModIsAnalytic d W2 m2 →
        opModEqOn W2 m1 m2 → opModEqOn W1 (reverse m1) (reverse m2)) ∧
      (∀ d m1 m2, opModIsAnalytic d W2 m1 → opModIsAnalytic d W2 m2 →
        opModEqOn W1 (reverse (opModAdd m1 m2)) (opModAdd (reverse m1) (reverse m2))) ∧
      (∀ d (c : ℂ) v, opModIsAnalytic d W2 v →
        opModEqOn W1 (reverse (opModSmul c v)) (opModSmul c (reverse v))) ∧
      (∀ d v, opModIsAnalytic d W2 v → opModIsAnalytic d W1 (reverse v))) ∧
    (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ source → IsOpen V2 → V2 ⊆ V_t →
      Set.MapsTo angle V2 V1 → Set.MapsTo angleInv V1 V2 →
      let W1 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
      let W2 : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
      (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (reverse (forward v)) v) ∧
      (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (forward (reverse w)) w)) ∧
    Nonempty (H1RetainedPhysicalStraighteningV1 (h4RecenterPointV1 O1 x) 0 i source phi1 phi1Inv iso1 iso1Inv) ∧
    Nonempty (H1RetainedPhysicalStraighteningV1 O2 x2 j V_t phi2 phi2Inv iso2 iso2Inv) ∧
    ∀ {X_s X_t : Set MPt} {Q_s Q_t : Set H3ModQ}
      {A_s A_t : MPt → OpModSec → OpModSec}
      (Cs : H1SlitProjectiveGermLineV1 (fun _ => O1) id i X_s Q_s A_s)
      (Ct : H1SlitProjectiveGermLineV1 (fun _ => O2) id j X_t Q_t A_t)
      (hs : x ∈ X_s) (ht : x2 ∈ X_t),
      IsOpen Q_s → IsOpen Q_t →
      (∀ W, IsOpen W → W ⊆ Q_s →
        (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
          opModIsAnalytic 0 (h1SymbolCone W) (A_s x v)) ∧
        (∀ a v, opModIsAnalytic 0 (h1SymbolCone W) v →
          opModEqOn (h1SymbolCone W) (A_s x (opModSmul a v)) (opModSmul a (A_s x v)))) →
      (∀ W, IsOpen W → W ⊆ Q_t →
        (∀ v, opModIsAnalytic 0 (h1SymbolCone W) v →
          opModIsAnalytic 0 (h1SymbolCone W) (A_t x2 v)) ∧
        (∀ a v, opModIsAnalytic 0 (h1SymbolCone W) v →
          opModEqOn (h1SymbolCone W) (A_t x2 (opModSmul a v)) (opModSmul a (A_t x2 v)))) →
      let a_s := fun q : H3ModQ => Cs.frame.line (x,q) 1 *
        opModPrincipal 0 (A_s x (iso1Inv opModGen0)) (q 0,q 1) 1
      let a_t := fun q : H3ModQ => Ct.frame.line (x2,q) 1 *
        opModPrincipal 0 (A_t x2 (iso2Inv opModGen0)) (q 0,q 1) 1
      let γ := fun q => a_t q * J q / a_s (angle q)
      let C_s := fun q => Cs.frame.relativeSquare (x,q) * Cs.frame.baseFrame x
      let C_t := fun q => Ct.frame.relativeSquare (x2,q) * Ct.frame.baseFrame x2
      let D_s := fun q => a_s q ^ 2 * C_s q
      let D_t := fun q => a_t q ^ 2 * C_t q
      let B := (V_t ∩ Q_t) ∩ angle ⁻¹' Q_s
      AnalyticOnNhd ℂ γ B ∧
      ∀ q ∈ B,
        γ q ≠ 0 ∧
        γ q ^ 2 = (D_t q / D_s (angle q)) * (J q ^ 2 * C_s (angle q) / C_t q) ∧
        ∀ (u : ℂ) (_hu : u ≠ 0) (p_s p_t : (ℂ × ℂ) × ℂ),
          p_s.1 = (angle q 0,angle q 1) → p_t = ((q 0,q 1),u) →
          ∀ (ha : p_s ∈ h1SymbolCone Q_s) (hb : p_t ∈ h1SymbolCone Q_t),
          ∀ Va Vb, IsOpen Va → Va ⊆ source ∩ Q_s → IsOpen Vb → Vb ⊆ V_t ∩ Q_t →
            Set.MapsTo angle Vb Va →
            let Wa := h1SymbolCone Va
            let Wb := h1SymbolCone Vb
            ∀ (U_s U_t : Set F1PhasePt)
              (Ls : OpModDomLiftsInto O1 x i U_s Wa) (Lt : OpModDomLiftsInto O2 x2 j U_t Wb)
              (hps : p_s ∈ Wa) (hpt : p_t ∈ Wb) (v : H1SymbolSection Wa)
              (hv : opModIsAnalytic 0 Wb (forward v.val)),
              h1GermAngularReadV1 Ct x2 ht p_t hb (Quot.mk _ ⟨U_t,Wb,Lt,hpt,⟨forward v.val,hv⟩⟩) =
                γ q * h1GermAngularReadV1 Cs x hs p_s ha (Quot.mk _ ⟨U_s,Wa,Ls,hps,v⟩)

/-- The target-angle neighbourhood of the chosen physical comparison. -/
def H4FinitePhysicalParentV1.target {ι κ : Type}
    {O1 : IndependentOperatorTuple ι} {O2 : IndependentOperatorTuple κ}
    {h : CalibratedAffineHom ι κ} {k : ι → κ → F1ZSym → F1ZSym}
    (P : H4FinitePhysicalParentV1 O1 O2 h k) : Set H3ModQ :=
  Metric.ball ![P.center.1,P.center.2] P.radius

end ProjectiveTwistorEinsteinGerms.Cards

end
