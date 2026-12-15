module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_op_equivalence_v1

/-!
# Appendix H.4 Block C1c-1 (`T_h_4c1c1_local_tau_reduced_same_atlas_v1`)

Pure statement card exposing the five local standard-module and stalk-level intertwiner
theorems used to glue moving operator modules `tauMod`:
1. `h4GermStdModAct` module-action laws on arbitrary open conic domains over `V`
2. Principal symbol formula for order-0 `h4GermStdModAct`
3. Principal symbol formula for semilinear module intertwiners
4. Pointwise-to-open semilinearity gluing on matched open domains
5. Existence of local moving intertwiner `(τ_loc, τInv_loc)` at any overlap point `q0`
-/

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

def T_h_4c1c1_local_tau_reduced_same_atlas_v1 : Prop :=
  -- (1) h4GermStdModAct module-action laws
  (∀ (V : Set H3ModQ) (rZ rTh : ℝ) (W : Set ((ℂ × ℂ) × ℂ)),
    IsOpen V → 0 < rZ → 0 < rTh →
    IsOpen W → (∀ pt ∈ W, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W) →
    (∀ pt ∈ W, pt.2 ≠ 0 ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V) →
    let U := h3Tube V rZ rTh
    (∀ m d P1 P2 m1 m2, f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 →
      opModIsAnalytic d W m1 → opModIsAnalytic d W m2 → f1ZEqOn U P1 P2 → opModEqOn W m1 m2 →
      opModEqOn W (h4GermStdModAct P1 m1) (h4GermStdModAct P2 m2)) ∧
    (∀ m d P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModIsAnalytic (m + d) W (h4GermStdModAct P v)) ∧
    (∀ d v, opModIsAnalytic d W v → opModEqOn W (h4GermStdModAct f1ZOne v) v) ∧
    (∀ m1 m2 d P Q v, f1ZIsAnalytic m1 U P → f1ZIsAnalytic m2 U Q → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct (f1ZProd m1 m2 P Q) v)
        (h4GermStdModAct P (h4GermStdModAct Q v))) ∧
    (∀ m d P1 P2 v, f1ZIsAnalytic m U P1 → f1ZIsAnalytic m U P2 → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct (f1ZAdd P1 P2) v)
        (opModAdd (h4GermStdModAct P1 v) (h4GermStdModAct P2 v))) ∧
    (∀ m d (c : ℂ) P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct (f1ZSmul c P) v) (opModSmul c (h4GermStdModAct P v))) ∧
    (∀ m d P m1 m2, f1ZIsAnalytic m U P → opModIsAnalytic d W m1 → opModIsAnalytic d W m2 →
      opModEqOn W (h4GermStdModAct P (opModAdd m1 m2))
        (opModAdd (h4GermStdModAct P m1) (h4GermStdModAct P m2))) ∧
    (∀ m d (c : ℂ) P v, f1ZIsAnalytic m U P → opModIsAnalytic d W v →
      opModEqOn W (h4GermStdModAct P (opModSmul c v)) (opModSmul c (h4GermStdModAct P v)))) ∧
  -- (2) Order-0 principal symbol of h4GermStdModAct
  (∀ (V : Set H3ModQ) (rZ rTh : ℝ) (W : Set ((ℂ × ℂ) × ℂ)) (P : F1ZSym) (v : OpModSec),
    IsOpen V → 0 < rZ → 0 < rTh →
    IsOpen W → (∀ pt ∈ W, pt.2 ≠ 0 ∧ (![pt.1.1, pt.1.2] : H3ModQ) ∈ V) →
    f1ZIsAnalytic 0 (h3Tube V rZ rTh) P → opModIsAnalytic 0 W v →
    ∀ pt ∈ W,
      opModPrincipal 0 (h4GermStdModAct P v) pt.1 pt.2 =
        f1Principal 0 P (![0, pt.1.1, pt.1.2], ![1, 0, 0]) * opModPrincipal 0 v pt.1 pt.2) ∧
  -- (3) Principal symbol of semilinear intertwiner
  (∀ (V_s V_t : Set H3ModQ) (rZ_s rTh_s rZ_t rTh_t : ℝ)
    (Φ : F1PhasePt → F1PhasePt) (χ : H3ModQ → H3ModQ) (lam : H3ModQ → ℂ)
    (ψ : F1ZSym → F1ZSym) (F : OpModSec → OpModSec),
    IsOpen V_s → IsOpen V_t →
    0 < rZ_s → 0 < rTh_s → 0 < rZ_t → 0 < rTh_t →
    Set.MapsTo χ V_t V_s →
    Set.MapsTo Φ (h3Tube V_t rZ_t rTh_t) (h3Tube V_s rZ_s rTh_s) →
    (∀ q ∈ V_t, Φ (![0, q 0, q 1], ![1, 0, 0]) = (![0, χ q 0, χ q 1], ![lam q, 0, 0])) →
    f1IsLocalOpMap (h3Tube V_s rZ_s rTh_s) (h3Tube V_t rZ_t rTh_t) ψ (fun f q => f (Φ q)) →
    h4IsOpModSemiOn (h3Tube V_s rZ_s rTh_s)
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0}
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}
      h4GermStdModAct h4GermStdModAct ψ F →
    ∀ (v : OpModSec),
      opModIsAnalytic 0 {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_s ∧ pt.2 ≠ 0} v →
      ∀ pt ∈ ({pt : (ℂ × ℂ) × ℂ | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V_t ∧ pt.2 ≠ 0}),
        opModPrincipal 0 (F v) pt.1 pt.2 =
          opModPrincipal 0 v (χ ![pt.1.1, pt.1.2] 0, χ ![pt.1.1, pt.1.2] 1) 1 *
            opModPrincipal 0 (F opModGen0) pt.1 pt.2) ∧
  -- (4) Semilinearity gluing from local tube semilinearity
  (∀ (V_s' V_t' V1 V2 : Set H3ModQ) (rZ_s rTh_s rZ' rTh' : ℝ)
    (Φ : F1PhasePt → F1PhasePt) (χ : H3ModQ → H3ModQ) (lam : H3ModQ → ℂ)
    (ψ : F1ZSym → F1ZSym) (τ : OpModSec → OpModSec),
    IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
    0 < rZ_s → 0 < rTh_s → 0 < rZ' → 0 < rTh' →
    ContinuousOn χ V_t' → ContinuousOn Φ (h3Tube V_t' rZ' rTh') →
    (∀ pt ∈ h3Tube V_t' rZ' rTh', ∀ c : ℂ, c ≠ 0 → Φ (pt.1, c • pt.2) = ((Φ pt).1, c • (Φ pt).2)) →
    (∀ q ∈ V_t', lam q ≠ 0 ∧ Φ (![0, q 0, q 1], ![1, 0, 0]) = (![0, χ q 0, χ q 1], ![lam q, 0, 0])) →
    Set.MapsTo χ V2 V1 →
    (∀ (U1 U2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
      IsOpen U1 → U1 ⊆ V_s' → IsOpen U2 → U2 ⊆ V_t' →
      0 < rZ1 → rZ1 ≤ rZ_s → 0 < rTh1 → rTh1 ≤ rTh_s →
      0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
      Set.MapsTo χ U2 U1 → Set.MapsTo Φ (h3Tube U2 rZ2 rTh2) (h3Tube U1 rZ1 rTh1) →
      h4IsOpModSemiOn (h3Tube U1 rZ1 rTh1)
        {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ U1 ∧ pt.2 ≠ 0}
        {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ U2 ∧ pt.2 ≠ 0}
        h4GermStdModAct h4GermStdModAct ψ τ) →
    h4IsOpModSemiOn (h3Tube V1 rZ_s rTh_s)
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V1 ∧ pt.2 ≠ 0}
      {pt | (![pt.1.1, pt.1.2] : H3ModQ) ∈ V2 ∧ pt.2 ≠ 0}
      h4GermStdModAct h4GermStdModAct ψ τ) ∧
  -- (5) Stalk-level local intertwiner at any overlap point q0
  (∀ (Lam : ℂ) (n1 : ℕ) (O : IndependentOperatorTuple (Fin n1)) (x : MPt)
    (W_x : Set MPt)
    (V_st : Fin n1 → Set H3ModQ) (rZ_st rTh_st : Fin n1 → ℝ)
    (φ_st φInv_st : Fin n1 → F1PhasePt → F1PhasePt)
    (straight straightInv : Fin n1 → F1ZSym → F1ZSym),
    IsCalibratedAffineObject Lam (opToCalibratedAffine O) →
    h4IsDarbouxCalibratedAffine (opToCalibratedAffine O) →
    IsOpen W_x → x ∈ W_x →
    (∀ ab1 ab2, IsAtlasHolOn O.OY O.phiY (W_x ×ˢ Set.univ) (fun y => O.Q y.1 ab1 ab2 y.2)) →
    IsSkyAt O.OY O.phiY O.alphaY O.cY O.Q x →
    (∀ a, O.UOp a = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.UY a}) →
    (∀ a b, O.OOp a b = {q ∈ f1ConicSector | f1PhaseToContact q ∈ O.OY a b}) →
    (∀ a q t, (q, t) ∈ O.modDom x a ↔ t ≠ 0 ∧ AtlasInChart O.OY (O.Q x (O.modPatch a).1 (O.modPatch a).2 q) a) →
    (∀ a b, f1IsSheafLocalOpMap (O.UOp b) (O.OOp a b) (O.phiOp a b)
      (f1ContactSymplect (O.phiY a b) (O.cY a b))) →
    (∀ a b V_s V_t V_r,
      IsOpen V_s → f1IsConic V_s → V_s ⊆ O.UOp b →
      IsOpen V_t → f1IsConic V_t → V_t ⊆ O.OOp a b →
      IsOpen V_r → f1IsConic V_r → V_r ⊆ V_s → V_r ⊆ O.OOp b a →
      Set.MapsTo (f1ContactSymplect (O.phiY a b) (O.cY a b)) V_t V_s →
      Set.MapsTo (f1ContactSymplect (O.phiY b a) (O.cY b a)) V_r V_t →
      ∀ m P, f1ZIsAnalytic m V_s P → f1ZEqOn V_r (O.phiOp b a (O.phiOp a b P)) P) →
    (∀ a : Fin n1,
      IsOpen (V_st a) ∧ 0 < rZ_st a ∧ 0 < rTh_st a ∧
      (∀ q, AtlasInChart O.OY (O.Q x (O.modPatch a).1 (O.modPatch a).2 q) a → (![q.1, q.2] : H3ModQ) ∈ V_st a) ∧
      AnalyticOnNhd ℂ (φ_st a) (h3Tube (V_st a) (rZ_st a) (rTh_st a)) ∧
      AnalyticOnNhd ℂ (φInv_st a) (O.UOp a) ∧
      Set.MapsTo (φInv_st a) (O.UOp a) (h3Tube (V_st a) (rZ_st a) (rTh_st a)) ∧
      (∀ q ∈ h3Tube (V_st a) (rZ_st a) (rTh_st a), φ_st a q ∈ f1ConicSector ∧ φInv_st a (φ_st a q) = q) ∧
      (∀ w ∈ O.UOp a, φ_st a (φInv_st a w) = w) ∧
      (∀ q ∈ h3Tube (V_st a) (rZ_st a) (rTh_st a), ∀ c : ℂ, c ≠ 0 →
        φ_st a (q.1, c • q.2) = ((φ_st a q).1, c • (φ_st a q).2)) ∧
      (∀ w ∈ O.UOp a, ∀ c : ℂ, c ≠ 0 →
        φInv_st a (w.1, c • w.2) = ((φInv_st a w).1, c • (φInv_st a w).2)) ∧
      (∀ q ∈ h3Tube (V_st a) (rZ_st a) (rTh_st a), ∀ v : F1PhasePt,
        ∑ m : Fin 3, (φ_st a q).2 m * (fderiv ℂ (φ_st a) q v).1 m = ∑ m : Fin 3, q.2 m * v.1 m) ∧
      (∀ q ∈ h3Tube (V_st a) (rZ_st a) (rTh_st a) ∩ h3Lambda0Set,
        let q2 : ℂ × ℂ := (h3BaseQ q 0, h3BaseQ q 1)
        AtlasInChart O.OY (O.Q x (O.modPatch a).1 (O.modPatch a).2 q2) a →
        ∃ t' : ℂ, t' ≠ 0 ∧ φ_st a q = f1ContactToPhase (atlasCoord O.phiY (O.Q x (O.modPatch a).1 (O.modPatch a).2 q2) a) t') ∧
      f1IsSheafLocalOpMap (O.UOp a) (h3Tube (V_st a) (rZ_st a) (rTh_st a)) (straight a) (φ_st a) ∧
      f1IsSheafLocalOpMap (h3Tube (V_st a) (rZ_st a) (rTh_st a)) (O.UOp a) (straightInv a) (φInv_st a) ∧
      (∀ V_s V_t V_r, IsOpen V_s → f1IsConic V_s → V_s ⊆ O.UOp a →
        IsOpen V_t → f1IsConic V_t → V_t ⊆ h3Tube (V_st a) (rZ_st a) (rTh_st a) →
        IsOpen V_r → f1IsConic V_r → V_r ⊆ V_s →
        Set.MapsTo (φ_st a) V_t V_s → Set.MapsTo (φInv_st a) V_r V_t →
        ∀ m P, f1ZIsAnalytic m V_s P → f1ZEqOn V_r (straightInv a (straight a P)) P) ∧
      (∀ V_t V_r V_i, IsOpen V_t → f1IsConic V_t → V_t ⊆ h3Tube (V_st a) (rZ_st a) (rTh_st a) →
        IsOpen V_r → f1IsConic V_r → V_r ⊆ O.UOp a →
        IsOpen V_i → f1IsConic V_i → V_i ⊆ V_t →
        Set.MapsTo (φInv_st a) V_r V_t → Set.MapsTo (φ_st a) V_i V_r →
        ∀ m P, f1ZIsAnalytic m V_t P → f1ZEqOn V_i (straight a (straightInv a P)) P)) →
    ∀ (a b : Fin n1) (q0 : H3ModQ),
      ((q0 0, q0 1), (1 : ℂ)) ∈ opModDomOv O x a b →
      let σ := O.modPatch a
      let τ := O.modPatch b
      let χ : H3ModQ → H3ModQ := fun q => ![(p1p1Coord σ τ (q 0, q 1)).1, (p1p1Coord σ τ (q 0, q 1)).2]
      let χInv : H3ModQ → H3ModQ := fun q => ![(p1p1Coord τ σ (q 0, q 1)).1, (p1p1Coord τ σ (q 0, q 1)).2]
      let Φ : F1PhasePt → F1PhasePt := fun w => φInv_st b (f1ContactSymplect (O.phiY a b) (O.cY a b) (φ_st a w))
      let ΦInv : F1PhasePt → F1PhasePt := fun w => φInv_st a (f1ContactSymplect (O.phiY b a) (O.cY b a) (φ_st b w))
      let ψ : F1ZSym → F1ZSym := fun P => straight a (O.phiOp a b (straightInv b P))
      let ψInv : F1ZSym → F1ZSym := fun Q => straight b (O.phiOp b a (straightInv a Q))
      ∃ (V_t' V_s' : Set H3ModQ) (rZ_s rTh_s rZ' rTh' : ℝ) (lam : H3ModQ → ℂ)
        (τ_loc τInv_loc : OpModSec → OpModSec),
        IsOpen V_t' ∧ IsPreconnected V_t' ∧ q0 ∈ V_t' ∧
        IsOpen V_s' ∧ IsPreconnected V_s' ∧ χ q0 ∈ V_s' ∧
        0 < rZ_s ∧ rZ_s ≤ rZ_st b ∧ 0 < rTh_s ∧ rTh_s ≤ rTh_st b ∧
        0 < rZ' ∧ rZ' ≤ rZ_st a ∧ 0 < rTh' ∧ rTh' ≤ rTh_st a ∧
        (∀ q ∈ V_t', ((q 0, q 1), (1 : ℂ)) ∈ opModDomOv O x a b) ∧
        (∀ q ∈ V_s', ((q 0, q 1), (1 : ℂ)) ∈ opModDomOv O x b a) ∧
        Set.MapsTo χ V_t' V_s' ∧
        Set.MapsTo (φ_st a) (h3Tube V_t' rZ' rTh') (O.OOp a b) ∧
        Set.MapsTo (φ_st b) (h3Tube V_s' rZ_s rTh_s) (O.OOp b a) ∧
        f1IsSheafLocalOpMap (h3Tube V_s' rZ_s rTh_s) (h3Tube V_t' rZ' rTh') ψ Φ ∧
        ContinuousOn χ V_t' ∧ ContinuousOn χInv V_s' ∧
        ContinuousOn Φ (h3Tube V_t' rZ' rTh') ∧ ContinuousOn ΦInv (h3Tube V_s' rZ_s rTh_s) ∧
        (∀ pt ∈ h3Tube V_t' rZ' rTh', ∀ c : ℂ, c ≠ 0 → Φ (pt.1, c • pt.2) = ((Φ pt).1, c • (Φ pt).2)) ∧
        (∀ pt ∈ h3Tube V_s' rZ_s rTh_s, ∀ c : ℂ, c ≠ 0 → ΦInv (pt.1, c • pt.2) = ((ΦInv pt).1, c • (ΦInv pt).2)) ∧
        (∀ q ∈ V_t', lam q ≠ 0 ∧ Φ (![0, q 0, q 1], ![1, 0, 0]) = (![0, χ q 0, χ q 1], ![lam q, 0, 0])) ∧
        (∀ q ∈ V_s', χInv q ∈ V_t' → lam (χInv q) ≠ 0 ∧ ΦInv (![0, q 0, q 1], ![1, 0, 0]) = (![0, χInv q 0, χInv q 1], ![(lam (χInv q))⁻¹, 0, 0])) ∧
        (∀ pt ∈ {p : (ℂ × ℂ) × ℂ | (![p.1.1, p.1.2] : H3ModQ) ∈ V_t' ∧ p.2 ≠ 0},
          opModPrincipal 0 (τ_loc opModGen0) pt.1 pt.2 = h4P1RootTrans σ τ pt.1) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
          IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
          0 < rZ1 → rZ1 ≤ rZ_s → 0 < rTh1 → rTh1 ≤ rTh_s →
          0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
          Set.MapsTo χ V2 V1 → Set.MapsTo Φ (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
          h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1)
            {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V1 ∧ p.2 ≠ 0}
            {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V2 ∧ p.2 ≠ 0}
            h4GermStdModAct h4GermStdModAct ψ τ_loc) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
          IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
          0 < rZ1 → rZ1 ≤ rZ_s → 0 < rTh1 → rTh1 ≤ rTh_s →
          0 < rZ2 → rZ2 ≤ rZ' → 0 < rTh2 → rTh2 ≤ rTh' →
          Set.MapsTo χInv V1 V2 → Set.MapsTo ΦInv (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
          h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2)
            {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V2 ∧ p.2 ≠ 0}
            {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V1 ∧ p.2 ≠ 0}
            h4GermStdModAct h4GermStdModAct ψInv τInv_loc) ∧
        (∀ (V1 V2 : Set H3ModQ),
          IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
          Set.MapsTo χ V2 V1 → Set.MapsTo χInv V1 V2 →
          let W1 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V1 ∧ p.2 ≠ 0}
          let W2 : Set ((ℂ × ℂ) × ℂ) := {p | (![p.1.1, p.1.2] : H3ModQ) ∈ V2 ∧ p.2 ≠ 0}
          (∀ d v, opModIsAnalytic d W1 v → opModEqOn W1 (τInv_loc (τ_loc v)) v) ∧
          (∀ d w, opModIsAnalytic d W2 w → opModEqOn W2 (τ_loc (τInv_loc w)) w)))

end ProjectiveTwistorEinsteinGerms.Cards
