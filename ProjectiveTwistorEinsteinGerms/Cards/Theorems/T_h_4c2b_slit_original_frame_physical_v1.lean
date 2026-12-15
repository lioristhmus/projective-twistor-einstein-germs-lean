module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2b_moving_quantized_local_maps_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_slit_projective_germ_line_v1

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set
open scoped Topology BigOperators Matrix Classical Nat

/-- The retained physical comparison acts on the given relative-root
frames of two objects. The two standards used by the comparison are kept;
each original root frame is reread in its corresponding physical standard. -/
def T_h_4c2b_slit_original_frame_physical_v1 : Prop :=
  ∀ {ι κ : Type} (O1 : IndependentOperatorTuple ι) (O2 : IndependentOperatorTuple κ)
    (h : CalibratedAffineHom ι κ) (kOp : ι → κ → F1ZSym → F1ZSym)
    (x : MPt) (i : ι) (j : κ) (q0' : ℂ × ℂ),
    OpIsLocallyStandardModuleAtV2 O1 x → OpIsLocallyStandardModuleAtV2 O2 (h.base x) →
    h4RetainedMovingLocalMapV1 O1 O2 h kOp x i j q0' →
    let x2 : MPt := h.base x
    ∃ (r_t : ℝ) (V_s : Set H3ModQ) (F FInv : OpModSec → OpModSec)
      (χ χInv : H3ModQ → H3ModQ) (lam J : H3ModQ → ℂ)
      (phi1 phi1Inv phi2 phi2Inv Φ : F1PhasePt → F1PhasePt)
      (iso1 iso1Inv iso2 iso2Inv τ τInv : OpModSec → OpModSec),
      0 < r_t ∧
      let V_t : Set H3ModQ := Metric.ball ![q0'.1, q0'.2] r_t
      let W_s : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0}
      let W_t : Set ((ℂ × ℂ) × ℂ) := {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}
      IsOpen V_s ∧ IsPreconnected V_s ∧
      W_s ⊆ h4ModSrcAtV1 O1 O2 h x i j ∧
      W_t ⊆ h4ModTgtAtV1 O1 O2 h x i j ∧
      AnalyticOnNhd ℂ χ V_t ∧ AnalyticOnNhd ℂ χInv V_s ∧
      (∀ q ∈ V_t, χ q ∈ V_s ∧ χInv (χ q) = q ∧
        AtlasMapsTo O1.OY O1.phiY O2.OY O2.phiY h.Vsrc h.f
          (O1.Q x (O1.modPatch i).1 (O1.modPatch i).2 (χ q 0, χ q 1))
          (O2.Q x2 (O2.modPatch j).1 (O2.modPatch j).2 (q 0, q 1))) ∧
      (∀ q ∈ V_s, χInv q ∈ V_t ∧ χ (χInv q) = q) ∧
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
            (O1.Q x (O1.modPatch i).1 (O1.modPatch i).2 (χ q 0, χ q 1)) i) t_s) ∧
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
          OpModDomLiftsInto O1 x i U1 W1 → OpModDomLiftsInto O2 x2 j U2 W2 →
          U2 ⊆ opCompDtgt O1 O2 h i j → Set.MapsTo (opCompPhaseMap O1 h i j) U2 U1 →
          ∀ m d P v, f1ZIsAnalytic m U1 P → opModIsAnalytic d W1 v →
            opModEqOn W2 (F (O1.modAct x i P v)) (O2.modAct x2 j (kOp i j P) (F v)))) ∧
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
      Nonempty (H1RetainedPhysicalStraighteningV1 (h4RecenterPointV1 O1 x) 0 i V_s phi1 phi1Inv iso1 iso1Inv) ∧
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
        let γ := fun q => a_t q * J q / a_s (χ q)
        let C_s := fun q => Cs.frame.relativeSquare (x,q) * Cs.frame.baseFrame x
        let C_t := fun q => Ct.frame.relativeSquare (x2,q) * Ct.frame.baseFrame x2
        let D_s := fun q => a_s q ^ 2 * C_s q
        let D_t := fun q => a_t q ^ 2 * C_t q
        let B := (V_t ∩ Q_t) ∩ χ ⁻¹' Q_s
        AnalyticOnNhd ℂ γ B ∧
        ∀ q ∈ B,
          γ q ≠ 0 ∧
          γ q ^ 2 = (D_t q / D_s (χ q)) * (J q ^ 2 * C_s (χ q) / C_t q) ∧
          ∀ (u : ℂ) (_hu : u ≠ 0) (p_s p_t : (ℂ × ℂ) × ℂ),
            p_s.1 = (χ q 0,χ q 1) → p_t = ((q 0,q 1),u) →
            ∀ (ha : p_s ∈ h1SymbolCone Q_s) (hb : p_t ∈ h1SymbolCone Q_t),
            ∀ Va Vb, IsOpen Va → Va ⊆ V_s ∩ Q_s → IsOpen Vb → Vb ⊆ V_t ∩ Q_t →
              Set.MapsTo χ Vb Va →
              let Wa := h1SymbolCone Va
              let Wb := h1SymbolCone Vb
              ∀ (U_s U_t : Set F1PhasePt)
                (Ls : OpModDomLiftsInto O1 x i U_s Wa) (Lt : OpModDomLiftsInto O2 x2 j U_t Wb)
                (hps : p_s ∈ Wa) (hpt : p_t ∈ Wb) (v : H1SymbolSection Wa)
                (hv : opModIsAnalytic 0 Wb (F v.val)),
                h1GermAngularReadV1 Ct x2 ht p_t hb (Quot.mk _ ⟨U_t,Wb,Lt,hpt,⟨F v.val,hv⟩⟩) =
                  γ q * h1GermAngularReadV1 Cs x hs p_s ha (Quot.mk _ ⟨U_s,Wa,Ls,hps,v⟩)

end ProjectiveTwistorEinsteinGerms.Cards

end
