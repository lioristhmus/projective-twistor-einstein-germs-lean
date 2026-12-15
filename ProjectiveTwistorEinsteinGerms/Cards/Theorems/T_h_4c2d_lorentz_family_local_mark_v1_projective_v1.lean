module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3b2a2b2: Holomorphic Nonvanishing Basepoint Mark `mark(p)`
(`T_h_4c2d_lorentz_family_local_mark_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`):

Given paired straightenings `(phi_st, straight, iso, isoInv)` / `(phi_st_bar, straight_bar,
iso_bar, isoInv_bar)` anchored to original root-atlas charts `(c_t, c_s)` of `F.base.rootAtlas`,
together with the paired fiberwise comparison `(jMod, comp, C_p, Cbar_p, K_ep, K_epBar, old_p,
oldBar_p)` and sky-incidence/unit identification at `q₀_tgt`:
constructs a shrunk open neighborhood `Ω'' ⊆ Ω'` (`p₀ ∈ Ω''`) and a jointly holomorphic
nonvanishing `mark : H1PassiveParameterV1 k → ℂ` on `Ω''` such that
`opModPrincipal 0 (B p opModGen0) (q₀_tgt 0, q₀_tgt 1) 1 = mark p` for all `p ∈ Ω''`,
where `B p v := iso p (jMod p i (opModSecConj (isoInv_bar (h4ConjParamV1 p) (opModSecConj v))))`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3b2a2b2: shrunk open neighborhood `Ω'' ⊆ Ω'` and holomorphic nonvanishing
basepoint mark `mark(p)` matching `opModPrincipal 0 (B p opModGen0) (q₀_tgt 0, q₀_tgt 1) 1`. -/
def T_h_4c2d_lorentz_family_local_mark_v1_projective_v1 : Prop :=
  let conjAng : H3ModQ → H3ModQ := fun q => ![star (q 1), star (q 0)]
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (p₀ : H1PassiveParameterV1 k) (Ω' : Set (H1PassiveParameterV1 k))
    (n : ℕ) (i j : Fin n) (ref refBar : Fin n → ι)
    (c_t c_s : α)
    (R R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
    (J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
    (jMod : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
    (V_t' V_s' : Set H3ModQ) (q₀_tgt q₀_src_raw : H3ModQ)
    (rZ_t' rTh_t' rZ_s' rTh_s' : ℝ) (U_J_tgt : Set F1PhasePt)
    (phi_st : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt)
    (straight : H1PassiveParameterV1 k → F1ZSym → F1ZSym)
    (iso isoInv : H1PassiveParameterV1 k → OpModSec → OpModSec)
    (phi_st_bar : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt)
    (straight_bar : H1PassiveParameterV1 k → F1ZSym → F1ZSym)
    (iso_bar isoInv_bar : H1PassiveParameterV1 k → OpModSec → OpModSec)
    (χ : H1PassiveParameterV1 k → H3ModQ → H3ModQ),
    let Rbar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n) :=
      fun p => conjOpTuple (R_bar (h4ConjParamV1 p))
    let J_rev : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n) :=
      fun p => conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))
    let Φ_J : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
      fun p => opCompPhaseMap (Rbar p) (J_rev p) i j
    let B : H1PassiveParameterV1 k → OpModSec → OpModSec :=
      fun p v => iso p (jMod p i (opModSecConj (isoInv_bar (h4ConjParamV1 p) (opModSecConj v))))
    IsOpen Ω' → p₀ ∈ Ω' →
    (∀ p ∈ Ω', p ∈ F.param ∧ h4ConjParamV1 p ∈ F.param ∧
      (p, (0 : MPt)) ∈ F.base.pointParent ∧ (h4ConjParamV1 p, (0 : MPt)) ∈ F.base.pointParent) →
    F.base.rootAtlas.index c_t = ref j → (p₀, (0 : MPt)) ∈ F.base.rootAtlas.X c_t →
    q₀_tgt ∈ F.base.rootAtlas.V c_t →
    F.base.rootAtlas.index c_s = refBar i → (h4ConjParamV1 p₀, (0 : MPt)) ∈ F.base.rootAtlas.X c_s →
    conjAng (χ p₀ q₀_tgt) ∈ F.base.rootAtlas.V c_s →
    IsOpen V_t' → q₀_tgt ∈ V_t' → IsOpen V_s' →
    0 < rZ_t' → 0 < rTh_t' → 0 < rZ_s' → 0 < rTh_s' →
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phi_st x.1 x.2)
      (Ω' ×ˢ h3Tube V_t' rZ_t' rTh_t') →
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_J x.1 x.2) (Ω' ×ˢ U_J_tgt) →
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χ x.1 x.2) (Ω' ×ˢ V_t') →
    (∀ p ∈ Ω',
      let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
      let σ := (Rbar p).modPatch i
      let τ := (R p).modPatch j
      let y_s := atlasCoord (Rbar p).phiY ((Rbar p).Q 0 σ.1 σ.2 (χ p q₀_tgt 0, χ p q₀_tgt 1)) i
      IsIndependentOperatorObjectV2 (L p.1 p.2) (O p.1 p.2) ∧
      IsIndependentOperatorObjectV2 (L pbar.1 pbar.2) (O pbar.1 pbar.2) ∧
      IsIndependentOperatorObjectV2 (L p.1 p.2) (R p) ∧
      IsIndependentOperatorObjectV2 (L p.1 p.2) (Rbar p) ∧
      IsIndependentOperatorObjectV2 (L pbar.1 pbar.2) (R_bar pbar) ∧
      IsOpFiniteRefinementV2 (O p.1 p.2) (R p) ref ∧
      IsOpFiniteRefinementV2 (O pbar.1 pbar.2) (R_bar pbar) refBar ∧
      IsCalibratedAffineComparison (opToCalibratedAffine (Rbar p)) (opToCalibratedAffine (R p)) (J_rev p) ∧
      (J_rev p).base 0 = 0 ∧
      Set.MapsTo (phi_st p) (h3Tube V_t' rZ_t' rTh_t') U_J_tgt ∧
      Φ_J p (phi_st p (![0, q₀_tgt 0, q₀_tgt 1], ![1, 0, 0])) ∈ (Rbar p).UOp i ∧
      h1SymbolCone V_t' ⊆ opCompModDtgtV2 (Rbar p) (R p) (J_rev p) i j ∧
      h1SymbolCone V_s' ⊆ opCompModDsrcV2 (Rbar p) (R p) (J_rev p) i j ∧
      χ p q₀_tgt ∈ V_s' ∧
      AtlasMapsTo (Rbar p).OY (Rbar p).phiY (R p).OY (R p).phiY (J_rev p).Vsrc (J_rev p).f
        ((Rbar p).Q 0 σ.1 σ.2 (χ p q₀_tgt 0, χ p q₀_tgt 1))
        ((R p).Q 0 τ.1 τ.2 (q₀_tgt 0, q₀_tgt 1)) ∧
      (Φ_J p (phi_st p (![0, q₀_tgt 0, q₀_tgt 1], ![1, 0, 0]))).2 0 =
        (J_rev p).unit i j y_s * (phi_st p (![0, q₀_tgt 0, q₀_tgt 1], ![1, 0, 0])).2 0 ∧
      H1ChosenStraighteningV1 (R p) 0 j (q₀_tgt 0, q₀_tgt 1) V_t' rZ_t' rTh_t'
        (phi_st p) (straight p) (iso p) (isoInv p) ∧
      (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ V_t' → V' ⊆ F.base.rootAtlas.V c_t →
        ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') w →
          ∀ pt ∈ h1SymbolCone V',
            opModPrincipal 0 (iso p w) pt.1 pt.2 =
              opModPrincipal 0 (F.base.rootAtlas.standard c_t (p, (0 : MPt)) w) pt.1 pt.2) ∧
      H1ChosenStraighteningV1 (R_bar pbar) 0 i (q₀_src_raw 0, q₀_src_raw 1) (conjAng ⁻¹' V_s') rZ_s' rTh_s'
        (phi_st_bar pbar) (straight_bar pbar) (iso_bar pbar) (isoInv_bar pbar) ∧
      (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ conjAng ⁻¹' V_s' → V' ⊆ F.base.rootAtlas.V c_s →
        ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') w →
          ∀ pt ∈ h1SymbolCone V',
            opModPrincipal 0 (F.base.rootAtlas.standard c_s (pbar, (0 : MPt)) (isoInv_bar pbar w)) pt.1 pt.2 =
              opModPrincipal 0 w pt.1 pt.2) ∧
      (∀ W_src W_tgt, OpCompModPair (Rbar p) (R p) (J_rev p) i j W_src W_tgt →
        (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
          opModEqOn W_tgt (jMod p i (opModSmul c v)) (opModSmul c (jMod p i v))) ∧
        (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (jMod p i v))) ∧
      (∃ (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
        (K_epBar : H4OriginalRootAtEndpointV1 (α := α) (O pbar.1 pbar.2) 0)
        (γ γBar : Type) (fγ : Fintype γ) (fγBar : Fintype γBar),
        letI := fγ
        letI := fγBar
        let keepP : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (R p).modDom 0 c
        let keepPBar : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (Rbar p).modDom 0 c
        ∃ (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
            (fun _ : MPt => (J_rev p).base 0) keepP)
          (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => Rbar p)
            (fun _ : MPt => (0 : MPt)) keepPBar)
          (old_p : γ → α) (oldBar_p : γBar → α)
          (comp : OpPhysicalComparison (Fin n) (Fin n)),
          comp.affHom = J_rev p ∧ comp.FMod i j = jMod p i ∧
          h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep ∧
          h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (pbar, (0 : MPt)) K_epBar ∧
          (∀ c : γ, F.base.rootAtlas.index (old_p c) = ref (C_p.index c) ∧
            (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)) ∧
          h4SameOriginalRootSliceV1 K_ep.atlas C_p old_p ∧
          (∀ c : γBar, F.base.rootAtlas.index (oldBar_p c) = refBar (Cbar_p.index c) ∧
            (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X (oldBar_p c) ∧
            Cbar_p.V c ⊆ {q : H3ModQ | conjAng q ∈ K_epBar.atlas.V (oldBar_p c)}) ∧
          (∀ (c : γBar) (s : MPt) (hs : s ∈ Cbar_p.X c) (pt : (ℂ × ℂ) × ℂ)
            (hp : pt ∈ h1SymbolCone (Cbar_p.V c))
            (v : H1RootGermRepV1 (Rbar p) 0 (Cbar_p.index c) pt),
            v.W ⊆ h1SymbolCone (Cbar_p.V c) →
            h1GermAngularReadV1 (Cbar_p.line c) s hs pt hp (Quot.mk _ v) =
              star ((K_epBar.atlas.line (oldBar_p c)).frame.line
                (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
                opModPrincipal 0 (K_epBar.atlas.standard (oldBar_p c) 0 (opModSecConj v.rep.val))
                  (conjAngular pt.1) (star pt.2))) ∧
          (∃ Rw : H4RootedPhysicalSliceWindowV1 (h := J_rev p) (k := comp.kOp) Cbar_p C_p,
            Rw.P.i = i ∧ Rw.P.j = j ∧ Rw.center = q₀_tgt ∧
            h4GluedSliceWindowSlitMarkComparisonV1 Rw comp.FMod))) →
    ∃ (Ω'' : Set (H1PassiveParameterV1 k)) (mark : H1PassiveParameterV1 k → ℂ),
      IsOpen Ω'' ∧ p₀ ∈ Ω'' ∧ Ω'' ⊆ Ω' ∧
      AnalyticOnNhd ℂ mark Ω'' ∧
      (∀ p ∈ Ω'', mark p ≠ 0) ∧
      (∀ p ∈ Ω'', opModPrincipal 0 (B p opModGen0) (q₀_tgt 0, q₀_tgt 1) 1 = mark p)

end ProjectiveTwistorEinsteinGerms.Cards

end
