module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3a1: Paired Fiberwise `Cbar_p`, Full `(k_full, T_full)`, Glued `comp`,
and Intrinsic `jMod` (`T_h_4c2d_lorentz_family_paired_jmod_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division
by `Λ`; zero legacy V2/order-0 predicates) factoring the paired fiberwise rooted comparison and
intrinsic module-map construction of S3 Helper S3.3:

Given a paired operator chart `(R, R_bar, J_aff, J_aff_bar, JOp, TOp)` together with anchored
refined root slices `(C_p0, C_pbar0)` (matching `K_ep`, `K_epBar`, and `f₁`):
1. Conjugates `C_pbar0` to `Cbar_p` on `Rbar = conjOpTuple R_bar` satisfying all B3 barred
   anchoring clauses verbatim (`index`, `X`, `V`, `flat`, `line`, `standard`, `h1GermAngularReadV1`);
2. Extends diagonal `(JOp, TOp)` to full `Fin n × Fin n` comparison `(comp.kOp, comp.TOp)` via
   overlap-unit uniqueness (`T_h_4c2a`), pinning `comp.kOp i (chartSwap i) = JOp i` and
   `comp.TOp i₁ i₂ (chartSwap i₁) (chartSwap i₂) = TOp i₁ i₂`;
3. Glues the intrinsic framed module comparison `comp` (`IsRootedOpPhysicalComparisonV1` with
   universal `h4GluedSliceWindowSlitMarkComparisonV1`) and diagonal `jMod i = comp.FMod i (chartSwap i)`
   satisfying full linearity, analyticity, `JOp`-semilinearity, and `TOp`-overlap descent.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3a1: paired fiberwise `Cbar_p`, full `(k_full, T_full)`, glued `comp`, and
intrinsic `jMod`. -/
def T_h_4c2d_lorentz_family_paired_jmod_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β γ γBar : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C]
    [Fintype α] [Fintype β] [Fintype γ] [Fintype γBar]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (p : H1PassiveParameterV1 k) (n : ℕ) (ref refBar : Fin n → ι)
    (chartSwap chartSwapBar : Fin n → Fin n)
    (R R_bar : IndependentOperatorTuple (Fin n))
    (J_aff J_aff_bar : CalibratedAffineHom (Fin n) (Fin n))
    (JOp : Fin n → F1ZSym → F1ZSym) (TOp : Fin n → Fin n → F1ZSym)
    (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
    (K_epBar : H4OriginalRootAtEndpointV1 (α := α) (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2) 0)
    (C_p0 : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R)
      (fun _ : MPt => (0 : MPt)) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 c))
    (C_pbar0 : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => R_bar)
      (fun _ : MPt => (0 : MPt)) (fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R_bar.modDom 0 c))
    (oldBar_p : γBar → α),
    let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
    let Rbar : IndependentOperatorTuple (Fin n) := conjOpTuple R_bar
    let J_rev : CalibratedAffineHom (Fin n) (Fin n) := conjCalibratedAffineHom J_aff_bar
    let keepP : MPt → Fin n → H3ModQ → Prop :=
      fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ R.modDom 0 c
    let keepPBar : MPt → Fin n → H3ModQ → Prop :=
      fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ Rbar.modDom 0 c
    (∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i) →
    IsIndependentOperatorObjectV2 (L p.1 p.2) R →
    IsIndependentOperatorObjectV2 (L p.1 p.2) Rbar →
    IsIndependentOperatorObjectV2 (L pbar.1 pbar.2) R_bar →
    IsOpFiniteRefinementV2 (O p.1 p.2) R ref →
    IsOpFiniteRefinementV2 (O pbar.1 pbar.2) R_bar refBar →
    IsCalibratedAffineComparison (opToCalibratedAffine R) (opToCalibratedAffine Rbar) J_aff →
    IsCalibratedAffineComparison (opToCalibratedAffine Rbar) (opToCalibratedAffine R) J_rev →
    J_rev.base 0 = 0 →
    (∀ i : Fin n, J_rev.Vsrc i = Rbar.UY i) →
    (∀ j : Fin n, J_rev.Vtgt j = R.UY j) →
    (∀ i : Fin n, opCompDtgt Rbar R J_rev i (chartSwap i) = R.UOp (chartSwap i)) →
    (∀ i j : Fin n, opCompDtgt Rbar R J_rev i j ⊆ R.OOp j (chartSwap i)) →
    (∀ i : Fin n,
      f1IsSheafLocalOpMap (Rbar.UOp i) (opCompDtgt Rbar R J_rev i (chartSwap i))
        (JOp i) (opCompPhaseMap Rbar J_rev i (chartSwap i))) →
    (∀ i₁ i₂ : Fin n,
      let Dov : Set F1PhasePt := opCompDov Rbar R J_rev i₁ i₂ (chartSwap i₁) (chartSwap i₂)
      g5IsNormalizedUnitary Dov (TOp i₁ i₂) ∧
      ∀ (V_src V_tgt : Set F1PhasePt),
        IsOpen V_src → f1IsConic V_src → V_src ⊆ Rbar.UOp i₂ →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
        Set.MapsTo (fun q : F1PhasePt =>
          opCompPhaseMap Rbar J_rev i₂ (chartSwap i₂)
            (f1ContactSymplect (R.phiY (chartSwap i₁) (chartSwap i₂))
              (R.cY (chartSwap i₁) (chartSwap i₂)) q)) V_tgt V_src →
        ∀ m P, f1ZIsAnalytic m V_src P →
          f1ZEqOn V_tgt (JOp i₁ (Rbar.phiOp i₁ i₂ P))
            (g5Ad (TOp i₁ i₂) m (R.phiOp (chartSwap i₁) (chartSwap i₂) (JOp i₂ P)))) →
    h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep →
    h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (pbar, (0 : MPt)) K_epBar →
    h4RootSliceStandardAtV1 C_p0 → h4RootSliceStandardAtV1 C_pbar0 →
    (∀ c : γBar, C_pbar0.X c = Set.univ ∧
      F.base.rootAtlas.index (oldBar_p c) = refBar (C_pbar0.index c) ∧
      (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X (oldBar_p c)) →
    h4SameOriginalRootSliceV1 K_epBar.atlas C_pbar0 oldBar_p →
    (∀ (c : γBar) (s : MPt) (q : H3ModQ),
      (C_pbar0.line c).frame.line (s, q) = (K_epBar.atlas.line (oldBar_p c)).frame.line (0, q)) →
    (∀ (s : MPt) (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I →
      C_p0.flat s I z = f₁ (p, (0 : MPt)) I z) →
    (∀ (s : MPt) (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I →
      C_pbar0.flat s I z = f₁ (pbar, (0 : MPt)) I z) →
    C_p0.flat 0 ((false, false), false) f1CalibratedConePt = R.coneFrame 0 →
    C_pbar0.flat 0 ((false, false), false) f1CalibratedConePt = R_bar.coneFrame 0 →
    ∃ (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => Rbar)
        (fun _ : MPt => (0 : MPt)) keepPBar)
      (jMod : Fin n → OpModSec → OpModSec)
      (comp : OpPhysicalComparison (Fin n) (Fin n)),
      h4RootSliceStandardAtV1 Cbar_p ∧
      (∀ c : γBar, Cbar_p.index c = C_pbar0.index c ∧ Cbar_p.X c = Set.univ ∧
        Cbar_p.V c = {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ C_pbar0.V c} ∧
        F.base.rootAtlas.index (oldBar_p c) = refBar (Cbar_p.index c) ∧
        (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X (oldBar_p c) ∧
        (0 : MPt) ∈ Cbar_p.X c ∧
        Cbar_p.V c ⊆
          {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ K_epBar.atlas.V (oldBar_p c)}) ∧
      (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt),
        Cbar_p.flat 0 I z = star (C_pbar0.flat 0 (conjConeCoverIdx I) (conjQuadricPt z))) ∧
      (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I →
        Cbar_p.flat 0 I z = star (f₁ (pbar, (0 : MPt)) (conjConeCoverIdx I) (conjQuadricPt z))) ∧
      Cbar_p.flat 0 ((false, false), false) f1CalibratedConePt = Rbar.coneFrame 0 ∧
      (∀ (c : γBar) (q : H3ModQ),
        (Cbar_p.line c).frame.line (0, q) 1 =
          star ((C_pbar0.line c).frame.line (0, ![star (q 1), star (q 0)]) 1) ∧
        (Cbar_p.line c).frame.line (0, q) 1 =
          star ((K_epBar.atlas.line (oldBar_p c)).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
      (∀ (c : γBar) (s : MPt) (v : OpModSec),
        Cbar_p.standard c s v = opModSecConj (C_pbar0.standard c 0 (opModSecConj v)) ∧
        Cbar_p.standard c s v =
          opModSecConj (K_epBar.atlas.standard (oldBar_p c) 0 (opModSecConj v))) ∧
      (∀ (c : γBar) (s : MPt) (hs : s ∈ Cbar_p.X c) (pt : (ℂ × ℂ) × ℂ)
        (hp : pt ∈ h1SymbolCone (Cbar_p.V c))
        (v : H1RootGermRepV1 Rbar 0 (Cbar_p.index c) pt),
        v.W ⊆ h1SymbolCone (Cbar_p.V c) →
        h1GermAngularReadV1 (Cbar_p.line c) s hs pt hp (Quot.mk _ v) =
          star ((C_pbar0.line c).frame.line
            (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
            opModPrincipal 0 (C_pbar0.standard c 0 (opModSecConj v.rep.val))
              (conjAngular pt.1) (star pt.2)) ∧
        h1GermAngularReadV1 (Cbar_p.line c) s hs pt hp (Quot.mk _ v) =
          star ((K_epBar.atlas.line (oldBar_p c)).frame.line
            (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
            opModPrincipal 0 (K_epBar.atlas.standard (oldBar_p c) 0 (opModSecConj v.rep.val))
              (conjAngular pt.1) (star pt.2))) ∧
      comp.affHom = J_rev ∧ comp.spin = 1 ∧
      (∀ i : Fin n, comp.kOp i (chartSwap i) = JOp i ∧ comp.FMod i (chartSwap i) = jMod i) ∧
      (∀ i₁ i₂ : Fin n, comp.TOp i₁ i₂ (chartSwap i₁) (chartSwap i₂) = TOp i₁ i₂) ∧
      h4c2cIsQuantizedOperatorArrow Rbar R 1 (fun _ => 1) id id comp.affHom 1 comp.kOp ∧
      h4c2cHasOperatorOverlapUnits Rbar R comp.affHom comp.kOp comp.TOp ∧
      (∃ hF : MPt → F1ConeCoverIdx → F1QuadricPt → ℂ,
        ∀ᶠ x in 𝓝 (0 : MPt), Rbar.coneFrame x ≠ 0 ∧ R.coneFrame (J_rev.base x) ≠ 0 ∧
          f1IsConeLocalSystemIso (R.coneLocSys (J_rev.base x)) (Rbar.coneLocSys x) (hF x) ∧
          hF x ((false, false), false) f1CalibratedConePt * Rbar.coneFrame x = R.coneFrame (J_rev.base x)) ∧
      (∀ h_eq : comp.affHom.base 0 = (0 : MPt),
        let C_comp : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R)
            (fun _ : MPt => comp.affHom.base 0) keepP :=
          Eq.rec (motive := fun (x0 : MPt) _ =>
            H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R)
              (fun _ : MPt => x0) keepP)
            C_p0 h_eq.symm
        IsRootedOpPhysicalComparisonV1 Rbar R 1
          (fun _ : Point => (1 : Matrix Index Index ℂ)) id id comp Cbar_p C_comp ∧
        (∀ Rw : H4RootedPhysicalSliceWindowV1 (h := comp.affHom) (k := comp.kOp) Cbar_p C_comp,
          h4GluedSliceWindowSlitMarkComparisonV1 Rw comp.FMod) ∧
        (∀ (i j : Fin n) (q : ℂ × ℂ),
          (q, (1 : ℂ)) ∈ h4ModTgtAtV1 Rbar R comp.affHom 0 i j →
          ∃ P : H4RootedPhysicalSliceWindowV1 (h := comp.affHom) (k := comp.kOp) Cbar_p C_comp,
            P.P.i = i ∧ P.P.j = j ∧ P.center = ![q.1, q.2])) ∧
      (∀ i : Fin n,
        (∀ W_src W_tgt, OpCompModPair Rbar R J_rev i (chartSwap i) W_src W_tgt →
          (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
            opModEqOn W_src m1 m2 → opModEqOn W_tgt (jMod i m1) (jMod i m2)) ∧
          (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
            opModEqOn W_tgt (jMod i (opModAdd m1 m2)) (opModAdd (jMod i m1) (jMod i m2))) ∧
          (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
            opModEqOn W_tgt (jMod i (opModSmul c v)) (opModSmul c (jMod i v))) ∧
          (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (jMod i v))) ∧
        (∀ U_src U_tgt W_src W_tgt,
          OpCompModPair Rbar R J_rev i (chartSwap i) W_src W_tgt →
          OpModDomLiftsInto Rbar 0 i U_src W_src →
          OpModDomLiftsInto R 0 (chartSwap i) U_tgt W_tgt →
          U_tgt ⊆ opCompDtgt Rbar R J_rev i (chartSwap i) →
          Set.MapsTo (opCompPhaseMap Rbar J_rev i (chartSwap i)) U_tgt U_src →
          ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
            opModEqOn W_tgt (jMod i (Rbar.modAct 0 i P v))
              (R.modAct 0 (chartSwap i) (JOp i P) (jMod i v)))) ∧
      (∀ i₁ i₂ W_src W_ov,
        IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
        W_src ⊆ opCompModDsrcV2 Rbar R J_rev i₂ (chartSwap i₂) ∩ opModDomOv Rbar 0 i₂ i₁ →
        IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
        W_ov ⊆ opCompModDovV2 Rbar R J_rev i₁ i₂ (chartSwap i₁) (chartSwap i₂) →
        (∀ pt' ∈ W_ov,
          ∀ q1 : ℂ × ℂ,
            AtlasMapsTo Rbar.OY Rbar.phiY R.OY R.phiY J_rev.Vsrc J_rev.f
              (Rbar.Q 0 (Rbar.modPatch i₁).1 (Rbar.modPatch i₁).2 q1)
              (R.Q 0 (R.modPatch (chartSwap i₁)).1 (R.modPatch (chartSwap i₁)).2 pt'.1) →
            (p1p1Coord (Rbar.modPatch i₁) (Rbar.modPatch i₂) q1, pt'.2) ∈ W_src) →
        ∀ d v, opModIsAnalytic d W_src v →
          opModEqOn W_ov (jMod i₁ (Rbar.tauMod 0 i₁ i₂ v))
            (R.modAct 0 (chartSwap i₁) (TOp i₁ i₂)
              (R.tauMod 0 (chartSwap i₁) (chartSwap i₂) (jMod i₂ v))))

end ProjectiveTwistorEinsteinGerms.Cards

end
