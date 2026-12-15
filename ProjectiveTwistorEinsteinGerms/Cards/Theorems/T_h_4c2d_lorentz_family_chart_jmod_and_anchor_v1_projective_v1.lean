module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3b2c1: Paired Chart Intrinsic `jMod`, Full Root-Atlas Anchoring,
Global Paired Module Real Square, and Real-Slice Rigidity
(`T_h_4c2d_lorentz_family_chart_jmod_and_anchor_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`):

Given a paired refined operator chart `(R, R_bar, J_aff, J_aff_bar, JOp, JOp_bar, TOp, TOp_bar,
ZOp, ZOp_bar)` over `Ω'` with `(R-root)` root-atlas coverage, `J_rev.Vsrc = Rbar.UY`,
`J_rev.Vtgt = R.UY`, `opCompDtgt i (chartSwap i) = R.UOp (chartSwap i)`, `opCompDtgt i j ⊆ R.OOp j (chartSwap i)`,
and any whole-parameter normalized cone flat `f₁` (`h4HasNormalizedConeFlatV1`):
shrinks to a paired open subchart `Ω_ep ⊆ Ω'` (`p₀ ∈ Ω_ep`, symmetric when `h4ConjParamV1 p₀ = p₀`)
and constructs `(jMod, jMod_bar, comp, comp_bar)` (with literal equality `jMod_bar = jMod ∧ comp_bar = comp`
when `h4ConjParamV1 p₀ = p₀ ∧ J_aff_orig_bar = J_aff_orig`) satisfying:
1. Intrinsic `jMod` linearity, analyticity, `JOp`-semilinearity, all-degree paired module real
   square on every open conic `W_sq ⊆ opPairedRealDmodSqV1`, and `TOp`-overlap descent on BOTH
   `Ω_ep` and `Ω_ep_bar`;
2. Clause (5) of `IsRootedOpRealFamilyChartV1` verbatim on BOTH `Ω_ep` and `Ω_ep_bar` (full B3
   anchoring of BOTH `C_p` to `K_ep.atlas` and `Cbar_p` to `K_epBar.atlas`, `f₁` matching,
   `IsRootedOpPhysicalComparisonV1`, universal `h4GluedSliceWindowSlitMarkComparisonV1` window
   witnesses for `local_mark`, and verbatim real-slice `IsRootedOpRealStructureV1` + `s ≠ 1`
   framing rigidity).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3b2c1: paired chart intrinsic `(jMod, comp)` with full B3 root-atlas anchoring,
all-degree paired module real square, glued slice-window mark comparison, and real-slice rigidity. -/
def T_h_4c2d_lorentz_family_chart_jmod_and_anchor_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (Ω' : Set (H1PassiveParameterV1 k)) (p₀ : H1PassiveParameterV1 k)
    (n : ℕ) (ref refBar : Fin n → ι) (chartSwap chartSwapBar : Fin n → Fin n)
    (R R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
    (J_aff J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
    (JOp JOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
    (TOp TOp_bar : H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
    (ZOp ZOp_bar : H1PassiveParameterV1 k → Fin n → F1ZSym),
    let g₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ :=
      fun w => (O w.1.1 w.1.2).coneLocSys w.2
    let e₁ : H1PassivePointV1 k → ℂ := fun w => (O w.1.1 w.1.2).coneFrame w.2
    let S₁ : Set (H1PassivePointV1 k) := h4ConeFrameParentV1 F.base.pointParent e₁
    let Ω'bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω'
    let p₀bar : H1PassiveParameterV1 k := h4ConjParamV1 p₀
    let Rbar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n) :=
      fun p => conjOpTuple (R_bar (h4ConjParamV1 p))
    let Rbar_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n) :=
      fun pbar => conjOpTuple (R (h4ConjParamV1 pbar))
    let J_rev : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n) :=
      fun p => conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))
    let J_rev_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n) :=
      fun pbar => conjCalibratedAffineHom (J_aff (h4ConjParamV1 pbar))
    h4HasNormalizedConeFlatV1 S₁ g₁ e₁ f₁ →
    IsOpen Ω' → p₀ ∈ Ω' → Ω' ⊆ F.param → Ω'bar ⊆ F.param →
    (p₀, (0 : MPt)) ∈ F.base.pointCore → (p₀bar, (0 : MPt)) ∈ F.base.pointCore →
    (p₀bar = p₀ → Ω'bar = Ω') →
    (∀ p ∈ Ω', L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2)) →
    (∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i) →
    -- Operator, refinement, linking, `(R-root)`, and `(JOp, TOp, ZOp)` hypotheses on `Ω'`
    (∀ p ∈ Ω',
      let pbar := h4ConjParamV1 p
      let Dsq : Fin n → Set F1PhasePt :=
        fun j => opPairedRealDsqV1 (R p) (R_bar pbar) (J_aff p) (J_aff_bar pbar) chartSwapBar j
      IsIndependentOperatorObjectV2 (L p.1 p.2) (R p) ∧
      IsIndependentOperatorObjectV2 (L p.1 p.2) (Rbar p) ∧
      IsOpFiniteRefinementV2 (O p.1 p.2) (R p) ref ∧
      IsCalibratedAffineComparison (opToCalibratedAffine (R p)) (opToCalibratedAffine (Rbar p)) (J_aff p) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine (Rbar p)) (opToCalibratedAffine (R p)) (J_rev p) ∧
      (J_rev p).base 0 = 0 ∧
      (∀ i : Fin n, (J_rev p).Vsrc i = (Rbar p).UY i) ∧
      (∀ j : Fin n, (J_rev p).Vtgt j = (R p).UY j) ∧
      (∀ i : Fin n, opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i) = (R p).UOp (chartSwap i)) ∧
      (∀ i j : Fin n, opCompDtgt (Rbar p) (R p) (J_rev p) i j ⊆ (R p).OOp j (chartSwap i)) ∧
      (∀ a : Fin n, ∀ q : H3ModQ, ((q 0, q 1), (1 : ℂ)) ∈ (R p).modDom 0 a →
        ∃ c : α, F.base.rootAtlas.index c = ref a ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X c ∧
          q ∈ F.base.rootAtlas.V c) ∧
      (∀ i : Fin n,
        f1IsSheafLocalOpMap ((Rbar p).UOp i) (opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i))
          (JOp p i) (opCompPhaseMap (Rbar p) (J_rev p) i (chartSwap i)) ∧
        f1ZEqOn (Dsq (chartSwap i)) (JOp p i (f1ZConj (ZOp_bar pbar i))) (ZOp p (chartSwap i))) ∧
      (∀ j : Fin n,
        g5IsNormalizedUnitary (Dsq j) (ZOp p j) ∧
        ∀ (V_src V_tgt : Set F1PhasePt),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ (R p).UOp j →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dsq j → V_tgt ⊆ V_src →
          ∀ m P, f1ZIsAnalytic m V_src P →
            f1ZEqOn V_tgt
              (JOp p (chartSwapBar j) (f1ZConj (JOp_bar pbar j (f1ZConj P))))
              (g5Ad (ZOp p j) m P)) ∧
      (∀ i₁ i₂ : Fin n,
        let Dov := opCompDov (Rbar p) (R p) (J_rev p) i₁ i₂ (chartSwap i₁) (chartSwap i₂)
        g5IsNormalizedUnitary Dov (TOp p i₁ i₂) ∧
        ∀ (V_src V_tgt : Set F1PhasePt),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar p).UOp i₂ →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
          Set.MapsTo (fun q : F1PhasePt =>
            opCompPhaseMap (Rbar p) (J_rev p) i₂ (chartSwap i₂)
              (f1ContactSymplect ((R p).phiY (chartSwap i₁) (chartSwap i₂))
                ((R p).cY (chartSwap i₁) (chartSwap i₂)) q)) V_tgt V_src →
          ∀ m P, f1ZIsAnalytic m V_src P →
            f1ZEqOn V_tgt (JOp p i₁ ((Rbar p).phiOp i₁ i₂ P))
              (g5Ad (TOp p i₁ i₂) m ((R p).phiOp (chartSwap i₁) (chartSwap i₂) (JOp p i₂ P)))) ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        ∃ j : Fin n, AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) j ∧
          f1ContactToPhase (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j) t ∈ Dsq j) ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ i : Fin n,
        let σ := (R p).modPatch (chartSwap i)
        (ab1 ≠ σ.1 → z.1 ≠ 0) ∧ (ab2 ≠ σ.2 → z.2 ≠ 0) ∧
        (p1p1Coord (ab1, ab2) σ z, (1 : ℂ)) ∈ h4ModTgtAtV1 (Rbar p) (R p) (J_rev p) 0 i (chartSwap i))) →
    -- Symmetric hypotheses on `Ω'bar`
    (∀ pbar ∈ Ω'bar,
      let p := h4ConjParamV1 pbar
      let Dsq_bar : Fin n → Set F1PhasePt :=
        fun j => opPairedRealDsqV1 (R_bar pbar) (R p) (J_aff_bar pbar) (J_aff p) chartSwap j
      IsIndependentOperatorObjectV2 (L pbar.1 pbar.2) (R_bar pbar) ∧
      IsIndependentOperatorObjectV2 (L pbar.1 pbar.2) (Rbar_bar pbar) ∧
      IsOpFiniteRefinementV2 (O pbar.1 pbar.2) (R_bar pbar) refBar ∧
      IsCalibratedAffineComparison (opToCalibratedAffine (R_bar pbar)) (opToCalibratedAffine (Rbar_bar pbar)) (J_aff_bar pbar) ∧
      IsCalibratedAffineComparison (opToCalibratedAffine (Rbar_bar pbar)) (opToCalibratedAffine (R_bar pbar)) (J_rev_bar pbar) ∧
      (J_rev_bar pbar).base 0 = 0 ∧
      (∀ i : Fin n, (J_rev_bar pbar).Vsrc i = (Rbar_bar pbar).UY i) ∧
      (∀ j : Fin n, (J_rev_bar pbar).Vtgt j = (R_bar pbar).UY j) ∧
      (∀ i : Fin n, opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i) = (R_bar pbar).UOp (chartSwapBar i)) ∧
      (∀ i j : Fin n, opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i j ⊆ (R_bar pbar).OOp j (chartSwapBar i)) ∧
      (∀ a : Fin n, ∀ q : H3ModQ, ((q 0, q 1), (1 : ℂ)) ∈ (R_bar pbar).modDom 0 a →
        ∃ c : α, F.base.rootAtlas.index c = refBar a ∧ (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X c ∧
          q ∈ F.base.rootAtlas.V c) ∧
      (∀ i : Fin n,
        f1IsSheafLocalOpMap ((Rbar_bar pbar).UOp i) (opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i))
          (JOp_bar pbar i) (opCompPhaseMap (Rbar_bar pbar) (J_rev_bar pbar) i (chartSwapBar i)) ∧
        f1ZEqOn (Dsq_bar (chartSwapBar i)) (JOp_bar pbar i (f1ZConj (ZOp p i))) (ZOp_bar pbar (chartSwapBar i))) ∧
      (∀ j : Fin n,
        g5IsNormalizedUnitary (Dsq_bar j) (ZOp_bar pbar j) ∧
        ∀ (V_src V_tgt : Set F1PhasePt),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ (R_bar pbar).UOp j →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dsq_bar j → V_tgt ⊆ V_src →
          ∀ m P, f1ZIsAnalytic m V_src P →
            f1ZEqOn V_tgt
              (JOp_bar pbar (chartSwap j) (f1ZConj (JOp p j (f1ZConj P))))
              (g5Ad (ZOp_bar pbar j) m P)) ∧
      (∀ i₁ i₂ : Fin n,
        let Dov := opCompDov (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i₁ i₂ (chartSwapBar i₁) (chartSwapBar i₂)
        g5IsNormalizedUnitary Dov (TOp_bar pbar i₁ i₂) ∧
        ∀ (V_src V_tgt : Set F1PhasePt),
          IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar_bar pbar).UOp i₂ →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ Dov →
          Set.MapsTo (fun q : F1PhasePt =>
            opCompPhaseMap (Rbar_bar pbar) (J_rev_bar pbar) i₂ (chartSwapBar i₂)
              (f1ContactSymplect ((R_bar pbar).phiY (chartSwapBar i₁) (chartSwapBar i₂))
                ((R_bar pbar).cY (chartSwapBar i₁) (chartSwapBar i₂)) q)) V_tgt V_src →
          ∀ m P, f1ZIsAnalytic m V_src P →
            f1ZEqOn V_tgt (JOp_bar pbar i₁ ((Rbar_bar pbar).phiOp i₁ i₂ P))
              (g5Ad (TOp_bar pbar i₁ i₂) m ((R_bar pbar).phiOp (chartSwapBar i₁) (chartSwapBar i₂) (JOp_bar pbar i₂ P)))) ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        ∃ j : Fin n, AtlasInChart (R_bar pbar).OY ((R_bar pbar).Q 0 ab1 ab2 z) j ∧
          f1ContactToPhase (atlasCoord (R_bar pbar).phiY ((R_bar pbar).Q 0 ab1 ab2 z) j) t ∈ Dsq_bar j) ∧
      (∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ i : Fin n,
        let σ := (R_bar pbar).modPatch (chartSwapBar i)
        (ab1 ≠ σ.1 → z.1 ≠ 0) ∧ (ab2 ≠ σ.2 → z.2 ≠ 0) ∧
        (p1p1Coord (ab1, ab2) σ z, (1 : ℂ)) ∈ h4ModTgtAtV1 (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) 0 i (chartSwapBar i))) →
    -- Paired real-slice involution hypothesis (for real-slice rigidity)
    (∀ p ∈ Ω', h4ConjParamV1 p = p → R_bar (h4ConjParamV1 p) = R p → J_aff_bar (h4ConjParamV1 p) = J_aff p →
      IsCalibratedAffineRealityInvolution (opToCalibratedAffine (R p)) (J_aff p)) →
    (∀ pbar ∈ Ω'bar, h4ConjParamV1 pbar = pbar → R (h4ConjParamV1 pbar) = R_bar pbar → J_aff (h4ConjParamV1 pbar) = J_aff_bar pbar →
      IsCalibratedAffineRealityInvolution (opToCalibratedAffine (R_bar pbar)) (J_aff_bar pbar)) →
    ∃ (Ω_ep : Set (H1PassiveParameterV1 k))
      (jMod jMod_bar : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
      (comp comp_bar : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n)),
      let Ω_ep_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_ep
      IsOpen Ω_ep ∧ p₀ ∈ Ω_ep ∧ Ω_ep ⊆ Ω' ∧
      (∀ p ∈ Ω_ep, (p, (0 : MPt)) ∈ S₁ ∧ (h4ConjParamV1 p, (0 : MPt)) ∈ S₁) ∧
      (p₀bar = p₀ → Ω_ep_bar = Ω_ep) ∧
      (p₀bar = p₀ → refBar = ref → chartSwapBar = chartSwap → R_bar = R → J_aff_bar = J_aff →
        JOp_bar = JOp → TOp_bar = TOp → ZOp_bar = ZOp →
        jMod_bar = jMod ∧ comp_bar = comp) ∧
      -- (1) Intrinsic `jMod` properties on `Ω_ep`
      (∀ p ∈ Ω_ep,
        let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
        let DmodSq : Fin n → Set ((ℂ × ℂ) × ℂ) :=
          fun j => opPairedRealDmodSqV1 (R p) (R_bar pbar) (J_aff p) (J_aff_bar pbar) chartSwapBar j
        (∀ i : Fin n,
          (∀ W_src W_tgt, OpCompModPair (Rbar p) (R p) (J_rev p) i (chartSwap i) W_src W_tgt →
            (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
              opModEqOn W_src m1 m2 → opModEqOn W_tgt (jMod p i m1) (jMod p i m2)) ∧
            (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
              opModEqOn W_tgt (jMod p i (opModAdd m1 m2)) (opModAdd (jMod p i m1) (jMod p i m2))) ∧
            (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
              opModEqOn W_tgt (jMod p i (opModSmul c v)) (opModSmul c (jMod p i v))) ∧
            (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (jMod p i v))) ∧
          (∀ U_src U_tgt W_src W_tgt,
            OpCompModPair (Rbar p) (R p) (J_rev p) i (chartSwap i) W_src W_tgt →
            OpModDomLiftsInto (Rbar p) 0 i U_src W_src →
            OpModDomLiftsInto (R p) 0 (chartSwap i) U_tgt W_tgt →
            U_tgt ⊆ opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i) →
            Set.MapsTo (opCompPhaseMap (Rbar p) (J_rev p) i (chartSwap i)) U_tgt U_src →
            ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
              opModEqOn W_tgt (jMod p i ((Rbar p).modAct 0 i P v))
                ((R p).modAct 0 (chartSwap i) (JOp p i P) (jMod p i v)))) ∧
        (∀ j : Fin n, ∀ W_sq,
          IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq) →
          W_sq ⊆ DmodSq j →
          ∀ d v, opModIsAnalytic d W_sq v →
            opModEqOn W_sq (jMod p (chartSwapBar j) (opModSecConj (jMod_bar pbar j (opModSecConj v))))
              ((R p).modAct 0 j (ZOp p j) v)) ∧
        (∀ i₁ i₂ W_src W_ov,
          IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
          W_src ⊆ opCompModDsrcV2 (Rbar p) (R p) (J_rev p) i₂ (chartSwap i₂) ∩ opModDomOv (Rbar p) 0 i₂ i₁ →
          IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
          W_ov ⊆ opCompModDovV2 (Rbar p) (R p) (J_rev p) i₁ i₂ (chartSwap i₁) (chartSwap i₂) →
          (∀ pt' ∈ W_ov, ∀ q1 : ℂ × ℂ,
            AtlasMapsTo (Rbar p).OY (Rbar p).phiY (R p).OY (R p).phiY (J_rev p).Vsrc (J_rev p).f
              ((Rbar p).Q 0 ((Rbar p).modPatch i₁).1 ((Rbar p).modPatch i₁).2 q1)
              ((R p).Q 0 ((R p).modPatch (chartSwap i₁)).1 ((R p).modPatch (chartSwap i₁)).2 pt'.1) →
            (p1p1Coord ((Rbar p).modPatch i₁) ((Rbar p).modPatch i₂) q1, pt'.2) ∈ W_src) →
          ∀ d v, opModIsAnalytic d W_src v →
            opModEqOn W_ov (jMod p i₁ ((Rbar p).tauMod 0 i₁ i₂ v))
              ((R p).modAct 0 (chartSwap i₁) (TOp p i₁ i₂)
                ((R p).tauMod 0 (chartSwap i₁) (chartSwap i₂) (jMod p i₂ v))))) ∧
      -- (2) Symmetric intrinsic `jMod_bar` properties on `Ω_ep_bar`
      (∀ pbar ∈ Ω_ep_bar,
        let p : H1PassiveParameterV1 k := h4ConjParamV1 pbar
        let DmodSq_bar : Fin n → Set ((ℂ × ℂ) × ℂ) :=
          fun j => opPairedRealDmodSqV1 (R_bar pbar) (R p) (J_aff_bar pbar) (J_aff p) chartSwap j
        (∀ i : Fin n,
          (∀ W_src W_tgt, OpCompModPair (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i) W_src W_tgt →
            (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
              opModEqOn W_src m1 m2 → opModEqOn W_tgt (jMod_bar pbar i m1) (jMod_bar pbar i m2)) ∧
            (∀ d m1 m2, opModIsAnalytic d W_src m1 → opModIsAnalytic d W_src m2 →
              opModEqOn W_tgt (jMod_bar pbar i (opModAdd m1 m2)) (opModAdd (jMod_bar pbar i m1) (jMod_bar pbar i m2))) ∧
            (∀ d (c : ℂ) v, opModIsAnalytic d W_src v →
              opModEqOn W_tgt (jMod_bar pbar i (opModSmul c v)) (opModSmul c (jMod_bar pbar i v))) ∧
            (∀ d v, opModIsAnalytic d W_src v → opModIsAnalytic d W_tgt (jMod_bar pbar i v))) ∧
          (∀ U_src U_tgt W_src W_tgt,
            OpCompModPair (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i) W_src W_tgt →
            OpModDomLiftsInto (Rbar_bar pbar) 0 i U_src W_src →
            OpModDomLiftsInto (R_bar pbar) 0 (chartSwapBar i) U_tgt W_tgt →
            U_tgt ⊆ opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i) →
            Set.MapsTo (opCompPhaseMap (Rbar_bar pbar) (J_rev_bar pbar) i (chartSwapBar i)) U_tgt U_src →
            ∀ m d P v, f1ZIsAnalytic m U_src P → opModIsAnalytic d W_src v →
              opModEqOn W_tgt (jMod_bar pbar i ((Rbar_bar pbar).modAct 0 i P v))
                ((R_bar pbar).modAct 0 (chartSwapBar i) (JOp_bar pbar i P) (jMod_bar pbar i v)))) ∧
        (∀ j : Fin n, ∀ W_sq,
          IsOpen W_sq ∧ (∀ pt ∈ W_sq, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_sq) →
          W_sq ⊆ DmodSq_bar j →
          ∀ d v, opModIsAnalytic d W_sq v →
            opModEqOn W_sq (jMod_bar pbar (chartSwap j) (opModSecConj (jMod p j (opModSecConj v))))
              ((R_bar pbar).modAct 0 j (ZOp_bar pbar j) v)) ∧
        (∀ i₁ i₂ W_src W_ov,
          IsOpen W_src ∧ (∀ pt ∈ W_src, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_src) →
          W_src ⊆ opCompModDsrcV2 (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i₂ (chartSwapBar i₂) ∩ opModDomOv (Rbar_bar pbar) 0 i₂ i₁ →
          IsOpen W_ov ∧ (∀ pt ∈ W_ov, pt.2 ≠ 0 ∧ ∀ c : ℂ, c ≠ 0 → (pt.1, c * pt.2) ∈ W_ov) →
          W_ov ⊆ opCompModDovV2 (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i₁ i₂ (chartSwapBar i₁) (chartSwapBar i₂) →
          (∀ pt' ∈ W_ov, ∀ q1 : ℂ × ℂ,
            AtlasMapsTo (Rbar_bar pbar).OY (Rbar_bar pbar).phiY (R_bar pbar).OY (R_bar pbar).phiY (J_rev_bar pbar).Vsrc (J_rev_bar pbar).f
              ((Rbar_bar pbar).Q 0 ((Rbar_bar pbar).modPatch i₁).1 ((Rbar_bar pbar).modPatch i₁).2 q1)
              ((R_bar pbar).Q 0 ((R_bar pbar).modPatch (chartSwapBar i₁)).1 ((R_bar pbar).modPatch (chartSwapBar i₁)).2 pt'.1) →
            (p1p1Coord ((Rbar_bar pbar).modPatch i₁) ((Rbar_bar pbar).modPatch i₂) q1, pt'.2) ∈ W_src) →
          ∀ d v, opModIsAnalytic d W_src v →
            opModEqOn W_ov (jMod_bar pbar i₁ ((Rbar_bar pbar).tauMod 0 i₁ i₂ v))
              ((R_bar pbar).modAct 0 (chartSwapBar i₁) (TOp_bar pbar i₁ i₂)
                ((R_bar pbar).tauMod 0 (chartSwapBar i₁) (chartSwapBar i₂) (jMod_bar pbar i₂ v))))) ∧
      -- (3) Clause (5) of `IsRootedOpRealFamilyChartV1Projective` + slice-window mark comparison on `Ω_ep`
      (∀ p ∈ Ω_ep,
        let pbar : H1PassiveParameterV1 k := h4ConjParamV1 p
        let keepP : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (R p).modDom 0 c
        let keepPBar : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (Rbar p).modDom 0 c
        ∃ (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
          (K_epBar : H4OriginalRootAtEndpointV1 (α := α) (O pbar.1 pbar.2) 0)
          (γ γBar : Type) (fγ : Fintype γ) (fγBar : Fintype γBar),
          letI := fγ
          letI := fγBar
          ∃ (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
              (fun _ : MPt => (J_rev p).base 0) keepP)
            (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => Rbar p)
              (fun _ : MPt => (0 : MPt)) keepPBar)
            (old_p : γ → α) (oldBar_p : γBar → α),
            h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_ep ∧
            h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (pbar, (0 : MPt)) K_epBar ∧
            h4RootSliceStandardAtV1 C_p ∧ h4RootSliceStandardAtV1 Cbar_p ∧
            (∀ c : γ, F.base.rootAtlas.index (old_p c) = ref (C_p.index c) ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)) ∧
            h4SameOriginalRootSliceV1 K_ep.atlas C_p old_p ∧
            (∀ (c : γ) (s : MPt) (q : H3ModQ), (C_p.line c).frame.line (s, q) = (K_ep.atlas.line (old_p c)).frame.line (0, q)) ∧
            (∀ c : γBar, F.base.rootAtlas.index (oldBar_p c) = refBar (Cbar_p.index c) ∧
              (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X (oldBar_p c) ∧ (0 : MPt) ∈ Cbar_p.X c ∧
              Cbar_p.V c ⊆ {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ K_epBar.atlas.V (oldBar_p c)}) ∧
            (∀ (c : γBar) (q : H3ModQ),
              (Cbar_p.line c).frame.line (0, q) 1 = star ((K_epBar.atlas.line (oldBar_p c)).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
            (∀ (c : γBar) (s : MPt) (v : OpModSec),
              Cbar_p.standard c s v = opModSecConj (K_epBar.atlas.standard (oldBar_p c) 0 (opModSecConj v))) ∧
            (∀ (c : γBar) (s : MPt) (hs : s ∈ Cbar_p.X c) (pt : (ℂ × ℂ) × ℂ)
              (hp : pt ∈ h1SymbolCone (Cbar_p.V c)) (v : H1RootGermRepV1 (Rbar p) 0 (Cbar_p.index c) pt),
              v.W ⊆ h1SymbolCone (Cbar_p.V c) →
              h1GermAngularReadV1 (Cbar_p.line c) s hs pt hp (Quot.mk _ v) =
                star ((K_epBar.atlas.line (oldBar_p c)).frame.line
                  (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
                  opModPrincipal 0 (K_epBar.atlas.standard (oldBar_p c) 0 (opModSecConj v.rep.val))
                    (conjAngular pt.1) (star pt.2))) ∧
            (∀ (s : MPt) (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I →
              C_p.flat s I z = f₁ (p, (0 : MPt)) I z) ∧
            (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I →
              Cbar_p.flat 0 I z = star (f₁ (pbar, (0 : MPt)) (conjConeCoverIdx I) (conjQuadricPt z))) ∧
            (comp p).affHom = J_rev p ∧ (comp p).spin = 1 ∧
            (∀ i : Fin n, (comp p).kOp i (chartSwap i) = JOp p i ∧ (comp p).FMod i (chartSwap i) = jMod p i) ∧
            (∀ i₁ i₂ : Fin n, (comp p).TOp i₁ i₂ (chartSwap i₁) (chartSwap i₂) = TOp p i₁ i₂) ∧
            (∀ (i j : Fin n) (q : ℂ × ℂ), (q, (1 : ℂ)) ∈ h4ModTgtAtV1 (Rbar p) (R p) (J_rev p) 0 i j →
              ∃ Rw : H4RootedPhysicalSliceWindowV1 (h := J_rev p) (k := (comp p).kOp) Cbar_p C_p,
                Rw.P.i = i ∧ Rw.P.j = j ∧ Rw.center = ![q.1, q.2] ∧
                h4GluedSliceWindowSlitMarkComparisonV1 Rw (comp p).FMod) ∧
            (∀ h_eq : (comp p).affHom.base 0 = (J_rev p).base 0,
              let C_comp : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
                  (fun _ : MPt => (comp p).affHom.base 0) keepP :=
                Eq.rec (motive := fun (x0 : MPt) _ =>
                  H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
                    (fun _ : MPt => x0) keepP) C_p h_eq.symm
              IsRootedOpPhysicalComparisonV1 (Rbar p) (R p) 1
                (fun _ : Point => (1 : Matrix Index Index ℂ)) id id (comp p) Cbar_p C_comp) ∧
            (h4ConjParamV1 p = p →
             ∀ (h_R : R_bar (h4ConjParamV1 p) = R p) (h_J : J_aff_bar (h4ConjParamV1 p) = J_aff p),
              chartSwapBar = chartSwap → JOp_bar p = JOp p → ZOp_bar p = ZOp p → jMod_bar p = jMod p →
              let Cbar_r : H1SlitProjectiveCalibrationAtlasV1 (α := γBar)
                  (fun _ : MPt => conjOpTuple (R p)) (fun _ : MPt => (0 : MPt))
                  (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple (R p)).modDom 0 c) :=
                Eq.rec (motive := fun (T : IndependentOperatorTuple (Fin n)) _ =>
                  H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => conjOpTuple T)
                    (fun _ : MPt => (0 : MPt)) (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple T).modDom 0 c))
                  Cbar_p h_R
              let C_r : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
                  (fun _ : MPt => (conjCalibratedAffineHom (J_aff p)).base 0) keepP :=
                Eq.rec (motive := fun (H : CalibratedAffineHom (Fin n) (Fin n)) _ =>
                  H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R p)
                    (fun _ : MPt => (conjCalibratedAffineHom H).base 0) keepP)
                  C_p h_J
              IsRootedOpRealStructureV1 (R p) (J_aff p) chartSwap (JOp p) (TOp p) (ZOp p) (jMod p) Cbar_r C_r ∧
              ∀ s : ℂ, s ≠ 1 →
                ¬ IsRootedOpRealStructureV1 (R p) (J_aff p) chartSwap (JOp p) (TOp p) (ZOp p)
                  (fun i v => opModSmul s (jMod p i v)) Cbar_r C_r)) ∧
      -- (4) Symmetric Clause (5) + slice-window mark comparison on `Ω_ep_bar`
      (∀ pbar ∈ Ω_ep_bar,
        let p : H1PassiveParameterV1 k := h4ConjParamV1 pbar
        let keepP_bar : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (R_bar pbar).modDom 0 c
        let keepPBar_bar : MPt → Fin n → H3ModQ → Prop := fun _ c q => ((q 0, q 1), (1 : ℂ)) ∈ (Rbar_bar pbar).modDom 0 c
        ∃ (K_ep : H4OriginalRootAtEndpointV1 (α := α) (O pbar.1 pbar.2) 0)
          (K_epBar : H4OriginalRootAtEndpointV1 (α := α) (O p.1 p.2) 0)
          (γ γBar : Type) (fγ : Fintype γ) (fγBar : Fintype γBar),
          letI := fγ
          letI := fγBar
          ∃ (C_p : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R_bar pbar)
              (fun _ : MPt => (J_rev_bar pbar).base 0) keepP_bar)
            (Cbar_p : H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => Rbar_bar pbar)
              (fun _ : MPt => (0 : MPt)) keepPBar_bar)
            (old_p : γ → α) (oldBar_p : γBar → α),
            h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (pbar, (0 : MPt)) K_ep ∧
            h4EndpointKeepsRootAtlasV1 F.base.rootAtlas (p, (0 : MPt)) K_epBar ∧
            h4RootSliceStandardAtV1 C_p ∧ h4RootSliceStandardAtV1 Cbar_p ∧
            (∀ c : γ, F.base.rootAtlas.index (old_p c) = refBar (C_p.index c) ∧ (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X (old_p c)) ∧
            h4SameOriginalRootSliceV1 K_ep.atlas C_p old_p ∧
            (∀ (c : γ) (s : MPt) (q : H3ModQ), (C_p.line c).frame.line (s, q) = (K_ep.atlas.line (old_p c)).frame.line (0, q)) ∧
            (∀ c : γBar, F.base.rootAtlas.index (oldBar_p c) = ref (Cbar_p.index c) ∧
              (p, (0 : MPt)) ∈ F.base.rootAtlas.X (oldBar_p c) ∧ (0 : MPt) ∈ Cbar_p.X c ∧
              Cbar_p.V c ⊆ {q : H3ModQ | (![star (q 1), star (q 0)] : H3ModQ) ∈ K_epBar.atlas.V (oldBar_p c)}) ∧
            (∀ (c : γBar) (q : H3ModQ),
              (Cbar_p.line c).frame.line (0, q) 1 = star ((K_epBar.atlas.line (oldBar_p c)).frame.line (0, ![star (q 1), star (q 0)]) 1)) ∧
            (∀ (c : γBar) (s : MPt) (v : OpModSec),
              Cbar_p.standard c s v = opModSecConj (K_epBar.atlas.standard (oldBar_p c) 0 (opModSecConj v))) ∧
            (∀ (c : γBar) (s : MPt) (hs : s ∈ Cbar_p.X c) (pt : (ℂ × ℂ) × ℂ)
              (hp : pt ∈ h1SymbolCone (Cbar_p.V c)) (v : H1RootGermRepV1 (Rbar_bar pbar) 0 (Cbar_p.index c) pt),
              v.W ⊆ h1SymbolCone (Cbar_p.V c) →
              h1GermAngularReadV1 (Cbar_p.line c) s hs pt hp (Quot.mk _ v) =
                star ((K_epBar.atlas.line (oldBar_p c)).frame.line
                  (0, ![star ((h1ProjectiveAngleV1 pt) 1), star ((h1ProjectiveAngleV1 pt) 0)]) 1 *
                  opModPrincipal 0 (K_epBar.atlas.standard (oldBar_p c) 0 (opModSecConj v.rep.val))
                    (conjAngular pt.1) (star pt.2))) ∧
            (∀ (s : MPt) (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I →
              C_p.flat s I z = f₁ (pbar, (0 : MPt)) I z) ∧
            (∀ (I : F1ConeCoverIdx) (z : F1QuadricPt), z ∈ f1SkyConeSlitDom I →
              Cbar_p.flat 0 I z = star (f₁ (p, (0 : MPt)) (conjConeCoverIdx I) (conjQuadricPt z))) ∧
            (comp_bar pbar).affHom = J_rev_bar pbar ∧ (comp_bar pbar).spin = 1 ∧
            (∀ i : Fin n, (comp_bar pbar).kOp i (chartSwapBar i) = JOp_bar pbar i ∧ (comp_bar pbar).FMod i (chartSwapBar i) = jMod_bar pbar i) ∧
            (∀ i₁ i₂ : Fin n, (comp_bar pbar).TOp i₁ i₂ (chartSwapBar i₁) (chartSwapBar i₂) = TOp_bar pbar i₁ i₂) ∧
            (∀ (i j : Fin n) (q : ℂ × ℂ), (q, (1 : ℂ)) ∈ h4ModTgtAtV1 (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) 0 i j →
              ∃ Rw : H4RootedPhysicalSliceWindowV1 (h := J_rev_bar pbar) (k := (comp_bar pbar).kOp) Cbar_p C_p,
                Rw.P.i = i ∧ Rw.P.j = j ∧ Rw.center = ![q.1, q.2] ∧
                h4GluedSliceWindowSlitMarkComparisonV1 Rw (comp_bar pbar).FMod) ∧
            (∀ h_eq : (comp_bar pbar).affHom.base 0 = (J_rev_bar pbar).base 0,
              let C_comp : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R_bar pbar)
                  (fun _ : MPt => (comp_bar pbar).affHom.base 0) keepP_bar :=
                Eq.rec (motive := fun (x0 : MPt) _ =>
                  H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R_bar pbar)
                    (fun _ : MPt => x0) keepP_bar) C_p h_eq.symm
              IsRootedOpPhysicalComparisonV1 (Rbar_bar pbar) (R_bar pbar) 1
                (fun _ : Point => (1 : Matrix Index Index ℂ)) id id (comp_bar pbar) Cbar_p C_comp) ∧
            (h4ConjParamV1 pbar = pbar →
             ∀ (h_R : R (h4ConjParamV1 pbar) = R_bar pbar) (h_J : J_aff (h4ConjParamV1 pbar) = J_aff_bar pbar),
              chartSwap = chartSwapBar → JOp pbar = JOp_bar pbar → ZOp pbar = ZOp_bar pbar → jMod pbar = jMod_bar pbar →
              let Cbar_r : H1SlitProjectiveCalibrationAtlasV1 (α := γBar)
                  (fun _ : MPt => conjOpTuple (R_bar pbar)) (fun _ : MPt => (0 : MPt))
                  (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple (R_bar pbar)).modDom 0 c) :=
                Eq.rec (motive := fun (T : IndependentOperatorTuple (Fin n)) _ =>
                  H1SlitProjectiveCalibrationAtlasV1 (α := γBar) (fun _ : MPt => conjOpTuple T)
                    (fun _ : MPt => (0 : MPt)) (fun _ c u => ((u 0, u 1), (1 : ℂ)) ∈ (conjOpTuple T).modDom 0 c))
                  Cbar_p h_R
              let C_r : H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R_bar pbar)
                  (fun _ : MPt => (conjCalibratedAffineHom (J_aff_bar pbar)).base 0) keepP_bar :=
                Eq.rec (motive := fun (H : CalibratedAffineHom (Fin n) (Fin n)) _ =>
                  H1SlitProjectiveCalibrationAtlasV1 (α := γ) (fun _ : MPt => R_bar pbar)
                    (fun _ : MPt => (conjCalibratedAffineHom H).base 0) keepP_bar)
                  C_p h_J
              IsRootedOpRealStructureV1 (R_bar pbar) (J_aff_bar pbar) chartSwapBar (JOp_bar pbar) (TOp_bar pbar) (ZOp_bar pbar) (jMod_bar pbar) Cbar_r C_r ∧
              ∀ s : ℂ, s ≠ 1 →
                ¬ IsRootedOpRealStructureV1 (R_bar pbar) (J_aff_bar pbar) chartSwapBar (JOp_bar pbar) (TOp_bar pbar) (ZOp_bar pbar)
                  (fun i v => opModSmul s (jMod_bar pbar i v)) Cbar_r C_r))

end ProjectiveTwistorEinsteinGerms.Cards

end
