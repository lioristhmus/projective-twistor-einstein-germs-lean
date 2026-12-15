module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3b2b2a: Parameterized Paired Cell Cover to Exact Operator Refinement, Fixed Tubes, `JOp / JOpInv`, and S3.3 Linking Identities
(`T_h_4c2d_lorentz_family_cover_to_ref_jop_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division by `Λ`;
zero legacy V2/order-0 predicates) providing the parameterized version of S3.2b:

Given ANY paired cell cover `(Ω_c, n, ref, refBar, chartSwap, chartSwapBar, y_c, u_c, r_0..r_sq,
Φ, c, U_src_q..U_inv_q, kQ, kInv)` together with the `r_0` overlap-into-`OOp` property on `Ω_c` and
`Ω_c_bar`, constructs an open paired subchart `Ω' ⊆ Ω_c`, exact operator refinements `(R, R_bar)`,
restricted comparisons `(h_to, h_from, J_aff)`, fixed tubes `(U_tgt, U_sq, U_ov)` with B1 coverage
and `opParent` witnesses, jointly holomorphic mutually inverse `(JOp, JOpInv)`, and the S3.3
linking identities:
- `Metric.ball (y_c j) (r_tgt j) ⊆ (R p).UY j ⊆ Metric.ball (y_c j) (r_0 j)`,
- `h2ConicTube (p9ToH2Pt (y_c j)) (r_tgt j) ⊆ (R p).UOp j ⊆ h2ConicTube (p9ToH2Pt (y_c j)) (r_0 j)`,
- `(R p).OY a b`, `(R p).phiY a b`, `JOp p i = kQ (chartSwap i) p`, `opCompPhaseMap = f1ContactSymplect`,
- `(J_rev p).Vsrc i = (Rbar p).UY i`, `(J_rev p).Vtgt j = (R p).UY j`, and
  `opCompDtgt (Rbar p) (R p) (J_rev p) i j ⊆ (R p).OOp j (chartSwap i)` (and barred counterparts).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3b2b2a: parameterized paired cell cover to exact operator refinement, fixed tubes,
`JOp / JOpInv`, and S3.3 linking identities (`Vsrc`, `Vtgt`, `opCompDtgt ⊆ OOp`, ball/tube bounds). -/
def T_h_4c2d_lorentz_family_cover_to_ref_jop_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (Ω_m : Set (H1PassiveParameterV1 k)) (ρ_base : ℝ)
    (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
    (p₀ : H1PassiveParameterV1 k)
    (Ω_c : Set (H1PassiveParameterV1 k)) (n : ℕ)
    (ref refBar : Fin n → ι) (chartSwap chartSwapBar : Fin n → Fin n)
    (y_c u_c : Fin n → P9Pt)
    (r_0 r_0_bar r_tgt r_tgt_bar r_ov r_ov_bar r_ov2 r_ov2_bar r_sq r_sq_bar : Fin n → ℝ)
    (Φ Φ_bar : Fin n → H1PassiveParameterV1 k → P9Pt → P9Pt)
    (c c_bar : Fin n → H1PassiveParameterV1 k → P9Pt → ℂ)
    (U_src_q U_tgt_q U_rev_q U_inv_q U_src_q_bar U_tgt_q_bar U_rev_q_bar U_inv_q_bar : Fin n → Set F1PhasePt)
    (kQ kInv kQ_bar kInv_bar : Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym),
    let Ωbar_m : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_m
    let Ω_c_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_c
    let p₀bar : H1PassiveParameterV1 k := h4ConjParamV1 p₀
    let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι :=
      fun p => opToCalibratedAffine (O p.1 p.2)
    let CfBar : H1PassiveParameterV1 k → CalibratedAffineTuple ι :=
      fun p => conjCalibratedAffineTuple (Cf (h4ConjParamV1 p))
    Ω_m ⊆ F.param → Ωbar_m ⊆ F.param → p₀ ∈ Ω_m →
    (∀ p ∈ Ω_m ∪ Ωbar_m, L (h4ConjParamV1 p).1 (h4ConjParamV1 p).2 = star (L p.1 p.2)) →
    IsPairedCalibratedAffineRealFamilyV1 O Ω_m ρ_base J_aff_orig J_aff_orig_bar →
    IsPairedCalibratedAffineRealFamilyV1 O Ωbar_m ρ_base J_aff_orig_bar J_aff_orig →
    -- Paired cell cover hypotheses (matching `T_h_4c2d_lorentz_family_paired_cell_cover_v1`)
    IsOpen Ω_c → p₀ ∈ Ω_c → Ω_c ⊆ Ω_m → 0 < n →
    (p₀bar = p₀ → Ω_c_bar = Ω_c) →
    (p₀bar = p₀ → J_aff_orig_bar = J_aff_orig →
      refBar = ref ∧ chartSwapBar = chartSwap ∧ u_c = y_c ∧
      r_0_bar = r_0 ∧ r_tgt_bar = r_tgt ∧ r_ov_bar = r_ov ∧ r_ov2_bar = r_ov2 ∧ r_sq_bar = r_sq ∧
      Φ_bar = Φ ∧ c_bar = c ∧
      U_src_q_bar = U_src_q ∧ U_tgt_q_bar = U_tgt_q ∧
      U_rev_q_bar = U_rev_q ∧ U_inv_q_bar = U_inv_q ∧
      kQ_bar = kQ ∧ kInv_bar = kInv) →
    (∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i) →
    (∀ j, 0 < r_sq j ∧ r_sq j = r_ov2 j / 2 ∧ r_ov2 j = r_ov j / 2 ∧ r_ov j < r_tgt j ∧ r_tgt j < r_0 j) →
    (∀ i, 0 < r_sq_bar i ∧ r_sq_bar i = r_ov2_bar i / 2 ∧ r_ov2_bar i = r_ov_bar i / 2 ∧
      r_ov_bar i < r_tgt_bar i ∧ r_tgt_bar i < r_0_bar i) →
    (∀ j : Fin n,
      let i := chartSwapBar j
      let Φ_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p => f1ContactSymplect (Φ j p) (c j p)
      let ΦInv_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p =>
        f1ContactSymplect (fun w => conjVec (Φ_bar i (h4ConjParamV1 p) (conjVec w)))
          (fun w => (c j p (conjVec (Φ_bar i (h4ConjParamV1 p) (conjVec w))))⁻¹)
      AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Φ j q.1 q.2)
        (Ω_c ×ˢ Metric.ball (y_c j) (r_0 j)) ∧
      (∀ p ∈ Ω_c,
        let pbar := h4ConjParamV1 p
        let J_rev_orig := conjCalibratedAffineHom (J_aff_orig_bar pbar)
        Metric.ball (y_c j) (r_0 j) ⊆ (O p.1 p.2).UY (ref j) ∧
        h2ConicTube (p9ToH2Pt (y_c j)) (r_0 j) ⊆ (O p.1 p.2).UOp (ref j) ∧
        (∀ y ∈ Metric.closedBall (y_c j) (r_tgt j), conjVec (Φ j p y) ∈ Metric.ball (u_c i) (r_0_bar i)) ∧
        (∀ y ∈ Metric.closedBall (y_c j) (r_ov j), conjVec (Φ j p y) ∈ Metric.ball (u_c i) (r_tgt_bar i)) ∧
        (∀ y ∈ Metric.ball (y_c j) (r_0 j),
          AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi
            (J_aff_orig p).Vsrc (J_aff_orig p).f (ref j, y) (refBar i, Φ j p y) ∧
          AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi
            J_rev_orig.Vtgt J_rev_orig.fInv (ref j, y) (refBar i, Φ j p y) ∧
          c j p y ≠ 0 ∧
          (∀ v : P9Pt, p81ContactForm (Φ j p y) (fderiv ℂ (Φ j p) y v) = c j p y * p81ContactForm y v) ∧
          conjVec (Φ_bar i pbar (conjVec (Φ j p y))) = y ∧
          star (c_bar i pbar (conjVec (Φ j p y))) * c j p y = 1)) ∧
      IsOpen (U_src_q j) ∧ f1IsConic (U_src_q j) ∧ U_src_q j ⊆ f1ConicSector ∧
      IsOpen (U_tgt_q j) ∧ f1IsConic (U_tgt_q j) ∧ U_tgt_q j ⊆ f1ConicSector ∧
      IsOpen (U_rev_q j) ∧ f1IsConic (U_rev_q j) ∧ U_rev_q j ⊆ U_src_q j ∧
      IsOpen (U_inv_q j) ∧ f1IsConic (U_inv_q j) ∧ U_inv_q j ⊆ U_tgt_q j ∧
      h2ConicTube (p9ToH2Pt (y_c j)) (r_0 j) ⊆ U_inv_q j ∧
      h2ConicTube (p9ToH2Pt (conjVec (u_c i))) (r_0_bar i) ⊆ U_rev_q j ∧
      (∀ p ∈ Ω_c,
        Set.MapsTo (Φ_sym p) (U_tgt_q j) (U_src_q j) ∧
        Set.MapsTo (ΦInv_sym p) (U_rev_q j) (U_tgt_q j) ∧
        Set.MapsTo (Φ_sym p) (U_inv_q j) (U_rev_q j) ∧
        (∀ q ∈ U_tgt_q j, ΦInv_sym p (Φ_sym p q) = q) ∧
        (∀ w ∈ U_rev_q j, Φ_sym p (ΦInv_sym p w) = w) ∧
        f1IsSheafLocalOpMap (U_src_q j) (U_tgt_q j) (kQ j p) (Φ_sym p) ∧
        f1IsSheafLocalOpMap (U_tgt_q j) (U_rev_q j) (kInv j p) (ΦInv_sym p) ∧
        (∀ V_src V_tgt V_rev : Set F1PhasePt,
          IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src_q j →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q j →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q j → V_rev ⊆ V_src →
          Set.MapsTo (Φ_sym p) V_tgt V_src → Set.MapsTo (ΦInv_sym p) V_rev V_tgt →
          ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (kInv j p (kQ j p P)) P) ∧
        (∀ V_tgt V_rev V_inv : Set F1PhasePt,
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q j →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q j →
          IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ U_inv_q j → V_inv ⊆ V_tgt →
          Set.MapsTo (ΦInv_sym p) V_rev V_tgt → Set.MapsTo (Φ_sym p) V_inv V_rev →
          ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (kQ j p (kInv j p P)) P)) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ)
          (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_c →
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src_q j →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q j →
        (∀ p ∈ Ω'', Set.MapsTo (Φ_sym p) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω'' V_src P →
        f4FamilyIsAnalytic m Ω'' V_tgt (fun p => kQ j p (P p))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt) (m : ℤ)
          (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_c →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q j →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q j →
        (∀ p ∈ Ω'', Set.MapsTo (ΦInv_sym p) V_rev V_tgt) →
        f4FamilyIsAnalytic m Ω'' V_tgt P →
        f4FamilyIsAnalytic m Ω'' V_rev (fun p => kInv j p (P p))) ∧
      (∃ c_rt : α, F.base.rootAtlas.index c_rt = ref j ∧
        ∀ p ∈ Ω_c, (p, (0 : MPt)) ∈ F.base.rootAtlas.X c_rt ∧
          ∀ q : H3ModQ,
            AtlasInChart (O p.1 p.2).OY
              ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch (ref j)).1 ((O p.1 p.2).modPatch (ref j)).2 (q 0, q 1)) (ref j) →
            atlasCoord (O p.1 p.2).phiY
              ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch (ref j)).1 ((O p.1 p.2).modPatch (ref j)).2 (q 0, q 1)) (ref j) ∈
              Metric.ball (y_c j) (r_0 j) →
            q ∈ F.base.rootAtlas.V c_rt)) →
    (∀ i : Fin n,
      let j := chartSwap i
      let Φ_bar_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun pbar => f1ContactSymplect (Φ_bar i pbar) (c_bar i pbar)
      let ΦInv_bar_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun pbar =>
        f1ContactSymplect (fun w => conjVec (Φ j (h4ConjParamV1 pbar) (conjVec w)))
          (fun w => (c_bar i pbar (conjVec (Φ j (h4ConjParamV1 pbar) (conjVec w))))⁻¹)
      AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Φ_bar i q.1 q.2)
        (Ω_c_bar ×ˢ Metric.ball (u_c i) (r_0_bar i)) ∧
      (∀ pbar ∈ Ω_c_bar,
        let p := h4ConjParamV1 pbar
        let J_rev_orig_bar := conjCalibratedAffineHom (J_aff_orig p)
        Metric.ball (u_c i) (r_0_bar i) ⊆ (O pbar.1 pbar.2).UY (refBar i) ∧
        h2ConicTube (p9ToH2Pt (u_c i)) (r_0_bar i) ⊆ (O pbar.1 pbar.2).UOp (refBar i) ∧
        (∀ u ∈ Metric.closedBall (u_c i) (r_tgt_bar i), conjVec (Φ_bar i pbar u) ∈ Metric.ball (y_c j) (r_0 j)) ∧
        (∀ u ∈ Metric.closedBall (u_c i) (r_ov_bar i), conjVec (Φ_bar i pbar u) ∈ Metric.ball (y_c j) (r_tgt j)) ∧
        (∀ u ∈ Metric.ball (u_c i) (r_0_bar i),
          AtlasMapsTo (Cf pbar).O (Cf pbar).phi (CfBar pbar).O (CfBar pbar).phi
            (J_aff_orig_bar pbar).Vsrc (J_aff_orig_bar pbar).f (refBar i, u) (ref j, Φ_bar i pbar u) ∧
          AtlasMapsTo (Cf pbar).O (Cf pbar).phi (CfBar pbar).O (CfBar pbar).phi
            J_rev_orig_bar.Vtgt J_rev_orig_bar.fInv (refBar i, u) (ref j, Φ_bar i pbar u) ∧
          c_bar i pbar u ≠ 0 ∧
          (∀ w : P9Pt, p81ContactForm (Φ_bar i pbar u) (fderiv ℂ (Φ_bar i pbar) u w) = c_bar i pbar u * p81ContactForm u w) ∧
          conjVec (Φ j p (conjVec (Φ_bar i pbar u))) = u ∧
          star (c j p (conjVec (Φ_bar i pbar u))) * c_bar i pbar u = 1)) ∧
      IsOpen (U_src_q_bar i) ∧ f1IsConic (U_src_q_bar i) ∧ U_src_q_bar i ⊆ f1ConicSector ∧
      IsOpen (U_tgt_q_bar i) ∧ f1IsConic (U_tgt_q_bar i) ∧ U_tgt_q_bar i ⊆ f1ConicSector ∧
      IsOpen (U_rev_q_bar i) ∧ f1IsConic (U_rev_q_bar i) ∧ U_rev_q_bar i ⊆ U_src_q_bar i ∧
      IsOpen (U_inv_q_bar i) ∧ f1IsConic (U_inv_q_bar i) ∧ U_inv_q_bar i ⊆ U_tgt_q_bar i ∧
      h2ConicTube (p9ToH2Pt (u_c i)) (r_0_bar i) ⊆ U_inv_q_bar i ∧
      h2ConicTube (p9ToH2Pt (conjVec (y_c j))) (r_0 j) ⊆ U_rev_q_bar i ∧
      (∀ pbar ∈ Ω_c_bar,
        Set.MapsTo (Φ_bar_sym pbar) (U_tgt_q_bar i) (U_src_q_bar i) ∧
        Set.MapsTo (ΦInv_bar_sym pbar) (U_rev_q_bar i) (U_tgt_q_bar i) ∧
        Set.MapsTo (Φ_bar_sym pbar) (U_inv_q_bar i) (U_rev_q_bar i) ∧
        (∀ q ∈ U_tgt_q_bar i, ΦInv_bar_sym pbar (Φ_bar_sym pbar q) = q) ∧
        (∀ w ∈ U_rev_q_bar i, Φ_bar_sym pbar (ΦInv_bar_sym pbar w) = w) ∧
        f1IsSheafLocalOpMap (U_src_q_bar i) (U_tgt_q_bar i) (kQ_bar i pbar) (Φ_bar_sym pbar) ∧
        f1IsSheafLocalOpMap (U_tgt_q_bar i) (U_rev_q_bar i) (kInv_bar i pbar) (ΦInv_bar_sym pbar) ∧
        (∀ V_src V_tgt V_rev : Set F1PhasePt,
          IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src_q_bar i →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q_bar i →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q_bar i → V_rev ⊆ V_src →
          Set.MapsTo (Φ_bar_sym pbar) V_tgt V_src → Set.MapsTo (ΦInv_bar_sym pbar) V_rev V_tgt →
          ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (kInv_bar i pbar (kQ_bar i pbar P)) P) ∧
        (∀ V_tgt V_rev V_inv : Set F1PhasePt,
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q_bar i →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q_bar i →
          IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ U_inv_q_bar i → V_inv ⊆ V_tgt →
          Set.MapsTo (ΦInv_bar_sym pbar) V_rev V_tgt → Set.MapsTo (Φ_bar_sym pbar) V_inv V_rev →
          ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (kQ_bar i pbar (kInv_bar i pbar P)) P)) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ)
          (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_c_bar →
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src_q_bar i →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q_bar i →
        (∀ pbar ∈ Ω'', Set.MapsTo (Φ_bar_sym pbar) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω'' V_src P →
        f4FamilyIsAnalytic m Ω'' V_tgt (fun pbar => kQ_bar i pbar (P pbar))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt) (m : ℤ)
          (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_c_bar →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q_bar i →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q_bar i →
        (∀ pbar ∈ Ω'', Set.MapsTo (ΦInv_bar_sym pbar) V_rev V_tgt) →
        f4FamilyIsAnalytic m Ω'' V_tgt P →
        f4FamilyIsAnalytic m Ω'' V_rev (fun pbar => kInv_bar i pbar (P pbar))) ∧
      (∃ c_rt : α, F.base.rootAtlas.index c_rt = refBar i ∧
        ∀ pbar ∈ Ω_c_bar, (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X c_rt ∧
          ∀ q : H3ModQ,
            AtlasInChart (O pbar.1 pbar.2).OY
              ((O pbar.1 pbar.2).Q 0 ((O pbar.1 pbar.2).modPatch (refBar i)).1 ((O pbar.1 pbar.2).modPatch (refBar i)).2 (q 0, q 1)) (refBar i) →
            atlasCoord (O pbar.1 pbar.2).phiY
              ((O pbar.1 pbar.2).Q 0 ((O pbar.1 pbar.2).modPatch (refBar i)).1 ((O pbar.1 pbar.2).modPatch (refBar i)).2 (q 0, q 1)) (refBar i) ∈
              Metric.ball (u_c i) (r_0_bar i) →
            q ∈ F.base.rootAtlas.V c_rt)) →
    (∀ p ∈ Ω_c, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ j : Fin n,
      let τ := (O p.1 p.2).modPatch (ref j)
      (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref j) ∧
      AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j) ∧
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref j) =
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j) ∧
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j) ∈ Metric.ball (y_c j) (r_sq j) ∧
      conjVec (Φ j p (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j))) ∈
        Metric.ball (u_c (chartSwapBar j)) (r_sq_bar (chartSwapBar j))) →
    (∀ pbar ∈ Ω_c_bar, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ i : Fin n,
      let τ := (O pbar.1 pbar.2).modPatch (refBar i)
      (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
      AtlasInChart (O pbar.1 pbar.2).OY ((O pbar.1 pbar.2).Q 0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (refBar i) ∧
      AtlasInChart (O pbar.1 pbar.2).OY ((O pbar.1 pbar.2).Q 0 ab1 ab2 z) (refBar i) ∧
      atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (refBar i) =
        atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 ab1 ab2 z) (refBar i) ∧
      atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 ab1 ab2 z) (refBar i) ∈ Metric.ball (u_c i) (r_sq_bar i) ∧
      conjVec (Φ_bar i pbar (atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 ab1 ab2 z) (refBar i))) ∈
        Metric.ball (y_c (chartSwap i)) (r_sq (chartSwap i))) →
    (∀ i₁ i₂ : Fin n,
      let j₁ := chartSwap i₁; let j₂ := chartSwap i₂
      let Hit : Prop := ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        AtlasInChart (O p₀.1 p₀.2).OY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z) (ref j₁) ∧
        AtlasInChart (O p₀.1 p₀.2).OY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z) (ref j₂) ∧
        atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z) (ref j₁) ∈ Metric.closedBall (y_c j₁) (r_sq j₁) ∧
        atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z) (ref j₂) ∈ Metric.closedBall (y_c j₂) (r_sq j₂)
      (Hit → ∃ b_R b_L : β,
        (F.base.opParent b_R).i = ref j₁ ∧ (F.base.opParent b_R).j = ref j₂ ∧
        Ω_c ⊆ (F.base.opParent b_R).param ∧
        Metric.ball (y_c j₁) (r_0 j₁) ⊆ (O p₀.1 p₀.2).OY (ref j₁) (ref j₂) ∧
        h2ConicTube (p9ToH2Pt (y_c j₁)) (r_0 j₁) ⊆ (F.base.opParent b_R).U_i ∧
        (F.base.opParent b_L).i = refBar i₁ ∧ (F.base.opParent b_L).j = refBar i₂ ∧
        Ω_c_bar ⊆ (F.base.opParent b_L).param ∧
        h2ConicTube (p9ToH2Pt (u_c i₁)) (r_0_bar i₁) ⊆ (F.base.opParent b_L).U_i) ∧
      (¬ Hit → ∀ p ∈ Ω_c, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j₁) →
        AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j₂) →
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j₁) ∈ Metric.closedBall (y_c j₁) (r_sq j₁) →
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j₂) ∉ Metric.closedBall (y_c j₂) (r_sq j₂))) →
    (∀ i₁ i₂ : Fin n,
      let j₁ := chartSwapBar i₁; let j₂ := chartSwapBar i₂
      let HitBar : Prop := ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        AtlasInChart (O p₀bar.1 p₀bar.2).OY ((O p₀bar.1 p₀bar.2).Q 0 ab1 ab2 z) (refBar j₁) ∧
        AtlasInChart (O p₀bar.1 p₀bar.2).OY ((O p₀bar.1 p₀bar.2).Q 0 ab1 ab2 z) (refBar j₂) ∧
        atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 ab1 ab2 z) (refBar j₁) ∈ Metric.closedBall (u_c j₁) (r_sq_bar j₁) ∧
        atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 ab1 ab2 z) (refBar j₂) ∈ Metric.closedBall (u_c j₂) (r_sq_bar j₂)
      (HitBar → ∃ b_R b_L : β,
        (F.base.opParent b_R).i = refBar j₁ ∧ (F.base.opParent b_R).j = refBar j₂ ∧
        Ω_c_bar ⊆ (F.base.opParent b_R).param ∧
        Metric.ball (u_c j₁) (r_0_bar j₁) ⊆ (O p₀bar.1 p₀bar.2).OY (refBar j₁) (refBar j₂) ∧
        h2ConicTube (p9ToH2Pt (u_c j₁)) (r_0_bar j₁) ⊆ (F.base.opParent b_R).U_i ∧
        (F.base.opParent b_L).i = ref i₁ ∧ (F.base.opParent b_L).j = ref i₂ ∧
        Ω_c ⊆ (F.base.opParent b_L).param ∧
        h2ConicTube (p9ToH2Pt (y_c i₁)) (r_0 i₁) ⊆ (F.base.opParent b_L).U_i) ∧
      (¬ HitBar → ∀ pbar ∈ Ω_c_bar, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ),
        AtlasInChart (O pbar.1 pbar.2).OY ((O pbar.1 pbar.2).Q 0 ab1 ab2 z) (refBar j₁) →
        AtlasInChart (O pbar.1 pbar.2).OY ((O pbar.1 pbar.2).Q 0 ab1 ab2 z) (refBar j₂) →
        atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 ab1 ab2 z) (refBar j₁) ∈ Metric.closedBall (u_c j₁) (r_sq_bar j₁) →
        atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 ab1 ab2 z) (refBar j₂) ∉ Metric.closedBall (u_c j₂) (r_sq_bar j₂))) →
    -- Additional `r_0` overlap-into-`OOp` property (yields `opCompDtgt i j ⊆ R.OOp j (chartSwap i)`)
    (∀ p ∈ Ω_c, ∀ j₁ j₂ : Fin n,
      (∃ y ∈ Metric.ball (y_c j₁) (r_0 j₁), y ∈ (O p.1 p.2).OY (ref j₁) (ref j₂) ∧
        (O p.1 p.2).phiY (ref j₁) (ref j₂) y ∈ Metric.ball (y_c j₂) (r_0 j₂)) →
      h2ConicTube (p9ToH2Pt (y_c j₁)) (r_0 j₁) ⊆ (O p.1 p.2).OOp (ref j₁) (ref j₂)) →
    (∀ pbar ∈ Ω_c_bar, ∀ i₁ i₂ : Fin n,
      (∃ u ∈ Metric.ball (u_c i₁) (r_0_bar i₁), u ∈ (O pbar.1 pbar.2).OY (refBar i₁) (refBar i₂) ∧
        (O pbar.1 pbar.2).phiY (refBar i₁) (refBar i₂) u ∈ Metric.ball (u_c i₂) (r_0_bar i₂)) →
      h2ConicTube (p9ToH2Pt (u_c i₁)) (r_0_bar i₁) ⊆ (O pbar.1 pbar.2).OOp (refBar i₁) (refBar i₂)) →
    ∃ (Ω' : Set (H1PassiveParameterV1 k))
      (R R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
      (h_to h_to_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n))
      (h_from h_from_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι)
      (J_aff J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
      (U_tgt U_tgt_bar U_sq U_sq_bar : Fin n → Set F1PhasePt)
      (U_ov U_ov_bar : Fin n → Fin n → Set F1PhasePt)
      (JOp JOpInv JOp_bar JOpInv_bar : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym),
      let Ω'bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω'
      let Rbar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n) :=
        fun p => conjOpTuple (R_bar (h4ConjParamV1 p))
      let Rbar_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n) :=
        fun pbar => conjOpTuple (R (h4ConjParamV1 pbar))
      let J_rev : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n) :=
        fun p => conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))
      let J_rev_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n) :=
        fun pbar => conjCalibratedAffineHom (J_aff (h4ConjParamV1 pbar))
      -- (0a) Open paired subchart `Ω' ⊆ Ω_c`, symmetry, and self-conjugate equality
      IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ω_c ∧
      (p₀bar = p₀ → Ω'bar = Ω') ∧
      (p₀bar = p₀ → J_aff_orig_bar = J_aff_orig →
        R_bar = R ∧ h_to_bar = h_to ∧ h_from_bar = h_from ∧ J_aff_bar = J_aff ∧
        U_tgt_bar = U_tgt ∧ U_sq_bar = U_sq ∧ U_ov_bar = U_ov ∧
        JOp_bar = JOp ∧ JOpInv_bar = JOpInv) ∧
      -- (0b) Clause (0) of `IsRootedOpRealFamilyChartV1Projective` on `Ω'`
      (∀ p ∈ Ω',
        let pbar := h4ConjParamV1 p
        let O_p := O p.1 p.2
        let Λ_p := L p.1 p.2
        IsIndependentOperatorObjectV2 Λ_p (R p) ∧
        IsIndependentOperatorObjectV2 Λ_p (Rbar p) ∧
        IsOpFiniteRefinementV2 O_p (R p) ref ∧
        IsOpFiniteRefinementV2 (O pbar.1 pbar.2) (R_bar pbar) refBar ∧
        (∀ a b, (R p).phiOp a b = O_p.phiOp (ref a) (ref b)) ∧
        (∀ a b c, (R p).COp a b c = O_p.COp (ref a) (ref b) (ref c)) ∧
        (h_to p).base = id ∧ (h_from p).base = id ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O_p) (opToCalibratedAffine (R p)) (h_to p) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine (R p)) (opToCalibratedAffine O_p) (h_from p) ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine O_p) (opToCalibratedAffine O_p)
          (h4CompAffHom (opToCalibratedAffine (R p)) (h_to p) (h_from p))
          (idCalibratedAffineHom (opToCalibratedAffine O_p)) ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine (R p)) (opToCalibratedAffine (R p))
          (h4CompAffHom (opToCalibratedAffine O_p) (h_from p) (h_to p))
          (idCalibratedAffineHom (opToCalibratedAffine (R p))) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine (R p)) (opToCalibratedAffine (Rbar p)) (J_aff p) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine (Rbar p)) (opToCalibratedAffine (R p)) (J_rev p) ∧
        (J_rev p).base 0 = 0 ∧
        (fun x : MPt => (J_rev p).base ((J_aff p).base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
        (fun x : MPt => (J_aff p).base ((J_rev p).base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine (R p)) (opToCalibratedAffine (Rbar p))
          (J_aff p)
          (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O pbar.1 pbar.2)))
            (h4CompAffHom (opToCalibratedAffine O_p) (h_from p) (J_aff_orig p))
            (conjCalibratedAffineHom (h_to_bar pbar))) ∧
        (∀ i : Fin n, opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i) = (R p).UOp (chartSwap i)) ∧
        (∀ j : Fin n, opPairedRealDsqV1 (R p) (R_bar pbar) (J_aff p) (J_aff_bar pbar) chartSwapBar j = (R p).UOp j)) ∧
      -- (0c) Symmetric Clause (0) on `Ω'bar`
      (∀ pbar ∈ Ω'bar,
        let p := h4ConjParamV1 pbar
        let O_pbar := O pbar.1 pbar.2
        let Λ_pbar := L pbar.1 pbar.2
        IsIndependentOperatorObjectV2 Λ_pbar (R_bar pbar) ∧
        IsIndependentOperatorObjectV2 Λ_pbar (Rbar_bar pbar) ∧
        IsOpFiniteRefinementV2 O_pbar (R_bar pbar) refBar ∧
        IsOpFiniteRefinementV2 (O p.1 p.2) (R p) ref ∧
        (∀ a b, (R_bar pbar).phiOp a b = O_pbar.phiOp (refBar a) (refBar b)) ∧
        (∀ a b c, (R_bar pbar).COp a b c = O_pbar.COp (refBar a) (refBar b) (refBar c)) ∧
        (h_to_bar pbar).base = id ∧ (h_from_bar pbar).base = id ∧
        IsCalibratedAffineComparison (opToCalibratedAffine O_pbar) (opToCalibratedAffine (R_bar pbar)) (h_to_bar pbar) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine (R_bar pbar)) (opToCalibratedAffine O_pbar) (h_from_bar pbar) ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine O_pbar) (opToCalibratedAffine O_pbar)
          (h4CompAffHom (opToCalibratedAffine (R_bar pbar)) (h_to_bar pbar) (h_from_bar pbar))
          (idCalibratedAffineHom (opToCalibratedAffine O_pbar)) ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine (R_bar pbar)) (opToCalibratedAffine (R_bar pbar))
          (h4CompAffHom (opToCalibratedAffine O_pbar) (h_from_bar pbar) (h_to_bar pbar))
          (idCalibratedAffineHom (opToCalibratedAffine (R_bar pbar))) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine (R_bar pbar)) (opToCalibratedAffine (Rbar_bar pbar)) (J_aff_bar pbar) ∧
        IsCalibratedAffineComparison (opToCalibratedAffine (Rbar_bar pbar)) (opToCalibratedAffine (R_bar pbar)) (J_rev_bar pbar) ∧
        (J_rev_bar pbar).base 0 = 0 ∧
        (fun x : MPt => (J_rev_bar pbar).base ((J_aff_bar pbar).base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
        (fun x : MPt => (J_aff_bar pbar).base ((J_rev_bar pbar).base x)) =ᶠ[𝓝 (0 : MPt)] id ∧
        CalibratedAffineComparisonGermEq (opToCalibratedAffine (R_bar pbar)) (opToCalibratedAffine (Rbar_bar pbar))
          (J_aff_bar pbar)
          (h4CompAffHom (conjCalibratedAffineTuple (opToCalibratedAffine (O p.1 p.2)))
            (h4CompAffHom (opToCalibratedAffine O_pbar) (h_from_bar pbar) (J_aff_orig_bar pbar))
            (conjCalibratedAffineHom (h_to p))) ∧
        (∀ i : Fin n, opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i) =
          (R_bar pbar).UOp (chartSwapBar i)) ∧
        (∀ j : Fin n, opPairedRealDsqV1 (R_bar pbar) (R p) (J_aff_bar pbar) (J_aff p) chartSwap j =
          (R_bar pbar).UOp j)) ∧
      -- (0d) Root-atlas coverage of `(R p).modDom 0 a` and `(R_bar pbar).modDom 0 a`
      (∀ p ∈ Ω', ∀ a : Fin n, ∀ q : H3ModQ,
        ((q 0, q 1), (1 : ℂ)) ∈ (R p).modDom 0 a →
        ∃ c : α, F.base.rootAtlas.index c = ref a ∧ (p, (0 : MPt)) ∈ F.base.rootAtlas.X c ∧ q ∈ F.base.rootAtlas.V c) ∧
      (∀ pbar ∈ Ω'bar, ∀ a : Fin n, ∀ q : H3ModQ,
        ((q 0, q 1), (1 : ℂ)) ∈ (R_bar pbar).modDom 0 a →
        ∃ c : α, F.base.rootAtlas.index c = refBar a ∧ (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X c ∧ q ∈ F.base.rootAtlas.V c) ∧
      -- (1a) Clause (1) fixed tubes & B1 sky coverage on `Ω'`
      (∀ i : Fin n, IsOpen (U_tgt i) ∧ f1IsConic (U_tgt i) ∧ U_tgt i ⊆ f1ConicSector ∧
        ∀ p ∈ Ω', U_tgt i ⊆ opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i)) ∧
      (∀ j : Fin n, IsOpen (U_sq j) ∧ f1IsConic (U_sq j) ∧ U_sq j ⊆ f1ConicSector ∧
        U_sq j ⊆ U_tgt (chartSwapBar j) ∧
        ∀ p ∈ Ω',
          U_sq j ⊆ opPairedRealDsqV1 (R p) (R_bar (h4ConjParamV1 p))
            (J_aff p) (J_aff_bar (h4ConjParamV1 p)) chartSwapBar j ∧
          Set.MapsTo (opCompPhaseMap (Rbar p) (J_rev p) (chartSwapBar j) j)
            (U_sq j) (f1ConjPhaseSet (U_tgt_bar j))) ∧
      (∀ p ∈ Ω', ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        ∃ j : Fin n,
          AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) j ∧
          let q : F1PhasePt := f1ContactToPhase (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j) t
          q ∈ U_sq j ∧ q ∈ U_tgt (chartSwapBar j) ∧
          opCompPhaseMap (Rbar p) (J_rev p) (chartSwapBar j) j q ∈
            f1ConjPhaseSet (U_sq_bar (chartSwapBar j) ∩ U_tgt_bar j)) ∧
      (∀ i₁ i₂ : Fin n, IsOpen (U_ov i₁ i₂) ∧ f1IsConic (U_ov i₁ i₂) ∧ U_ov i₁ i₂ ⊆ f1ConicSector ∧
        U_ov i₁ i₂ ⊆ U_tgt i₁ ∧
        (∀ p ∈ Ω', U_ov i₁ i₂ ⊆ opCompDov (Rbar p) (R p) (J_rev p) i₁ i₂ (chartSwap i₁) (chartSwap i₂) ∧
          Set.MapsTo (f1ContactSymplect ((R p).phiY (chartSwap i₁) (chartSwap i₂))
            ((R p).cY (chartSwap i₁) (chartSwap i₂))) (U_ov i₁ i₂) (U_tgt i₂) ∧
          Set.MapsTo (opCompPhaseMap (Rbar p) (J_rev p) i₁ (chartSwap i₁))
            (U_ov i₁ i₂) (f1ConjPhaseSet (U_tgt_bar (chartSwap i₁))) ∧
          Set.MapsTo (fun q => opCompPhaseMap (Rbar p) (J_rev p) i₂ (chartSwap i₂)
            (f1ContactSymplect ((R p).phiY (chartSwap i₁) (chartSwap i₂))
              ((R p).cY (chartSwap i₁) (chartSwap i₂)) q))
            (U_ov i₁ i₂) (f1ConjPhaseSet (U_tgt_bar (chartSwap i₂)))) ∧
        ((U_ov i₁ i₂).Nonempty → ∃ b_R b_L : β,
          (F.base.opParent b_R).i = ref (chartSwap i₁) ∧ (F.base.opParent b_R).j = ref (chartSwap i₂) ∧
          Ω' ⊆ (F.base.opParent b_R).param ∧ U_ov i₁ i₂ ⊆ (F.base.opParent b_R).U_i ∧
          (F.base.opParent b_L).i = refBar i₁ ∧ (F.base.opParent b_L).j = refBar i₂ ∧
          Ω'bar ⊆ (F.base.opParent b_L).param ∧
          ∀ p ∈ Ω', Set.MapsTo (opCompPhaseMap (Rbar p) (J_rev p) i₁ (chartSwap i₁))
            (U_ov i₁ i₂) (f1ConjPhaseSet (F.base.opParent b_L).U_i))) ∧
      (∀ p ∈ Ω', ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        ∀ i₁ i₂ : Fin n,
          AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) (chartSwap i₁) →
          AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) (chartSwap i₂) →
          let q : F1PhasePt :=
            f1ContactToPhase (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) (chartSwap i₁)) t
          q ∈ U_sq (chartSwap i₁) →
          f1ContactSymplect ((R p).phiY (chartSwap i₁) (chartSwap i₂))
            ((R p).cY (chartSwap i₁) (chartSwap i₂)) q ∈ U_sq (chartSwap i₂) →
          q ∈ U_ov i₁ i₂) ∧
      -- (1b) Symmetric Clause (1) on `Ω'bar`
      (∀ i : Fin n, IsOpen (U_tgt_bar i) ∧ f1IsConic (U_tgt_bar i) ∧ U_tgt_bar i ⊆ f1ConicSector ∧
        ∀ pbar ∈ Ω'bar, U_tgt_bar i ⊆ opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i)) ∧
      (∀ j : Fin n, IsOpen (U_sq_bar j) ∧ f1IsConic (U_sq_bar j) ∧ U_sq_bar j ⊆ f1ConicSector ∧
        U_sq_bar j ⊆ U_tgt_bar (chartSwap j) ∧
        ∀ pbar ∈ Ω'bar,
          U_sq_bar j ⊆ opPairedRealDsqV1 (R_bar pbar) (R (h4ConjParamV1 pbar))
            (J_aff_bar pbar) (J_aff (h4ConjParamV1 pbar)) chartSwap j ∧
          Set.MapsTo (opCompPhaseMap (Rbar_bar pbar) (J_rev_bar pbar) (chartSwap j) j)
            (U_sq_bar j) (f1ConjPhaseSet (U_tgt j))) ∧
      (∀ pbar ∈ Ω'bar, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        ∃ j : Fin n,
          AtlasInChart (R_bar pbar).OY ((R_bar pbar).Q 0 ab1 ab2 z) j ∧
          let q : F1PhasePt := f1ContactToPhase (atlasCoord (R_bar pbar).phiY ((R_bar pbar).Q 0 ab1 ab2 z) j) t
          q ∈ U_sq_bar j ∧ q ∈ U_tgt_bar (chartSwap j) ∧
          opCompPhaseMap (Rbar_bar pbar) (J_rev_bar pbar) (chartSwap j) j q ∈
            f1ConjPhaseSet (U_sq (chartSwap j) ∩ U_tgt j)) ∧
      (∀ i₁ i₂ : Fin n, IsOpen (U_ov_bar i₁ i₂) ∧ f1IsConic (U_ov_bar i₁ i₂) ∧ U_ov_bar i₁ i₂ ⊆ f1ConicSector ∧
        U_ov_bar i₁ i₂ ⊆ U_tgt_bar i₁ ∧
        (∀ pbar ∈ Ω'bar,
          U_ov_bar i₁ i₂ ⊆ opCompDov (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i₁ i₂ (chartSwapBar i₁) (chartSwapBar i₂) ∧
          Set.MapsTo (f1ContactSymplect ((R_bar pbar).phiY (chartSwapBar i₁) (chartSwapBar i₂))
            ((R_bar pbar).cY (chartSwapBar i₁) (chartSwapBar i₂))) (U_ov_bar i₁ i₂) (U_tgt_bar i₂) ∧
          Set.MapsTo (opCompPhaseMap (Rbar_bar pbar) (J_rev_bar pbar) i₁ (chartSwapBar i₁))
            (U_ov_bar i₁ i₂) (f1ConjPhaseSet (U_tgt (chartSwapBar i₁))) ∧
          Set.MapsTo (fun q => opCompPhaseMap (Rbar_bar pbar) (J_rev_bar pbar) i₂ (chartSwapBar i₂)
            (f1ContactSymplect ((R_bar pbar).phiY (chartSwapBar i₁) (chartSwapBar i₂))
              ((R_bar pbar).cY (chartSwapBar i₁) (chartSwapBar i₂)) q))
            (U_ov_bar i₁ i₂) (f1ConjPhaseSet (U_tgt (chartSwapBar i₂)))) ∧
        ((U_ov_bar i₁ i₂).Nonempty → ∃ b_R b_L : β,
          (F.base.opParent b_R).i = refBar (chartSwapBar i₁) ∧ (F.base.opParent b_R).j = refBar (chartSwapBar i₂) ∧
          Ω'bar ⊆ (F.base.opParent b_R).param ∧ U_ov_bar i₁ i₂ ⊆ (F.base.opParent b_R).U_i ∧
          (F.base.opParent b_L).i = ref i₁ ∧ (F.base.opParent b_L).j = ref i₂ ∧
          Ω' ⊆ (F.base.opParent b_L).param ∧
          ∀ pbar ∈ Ω'bar, Set.MapsTo (opCompPhaseMap (Rbar_bar pbar) (J_rev_bar pbar) i₁ (chartSwapBar i₁))
            (U_ov_bar i₁ i₂) (f1ConjPhaseSet (F.base.opParent b_L).U_i))) ∧
      (∀ pbar ∈ Ω'bar, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 →
        ∀ i₁ i₂ : Fin n,
          AtlasInChart (R_bar pbar).OY ((R_bar pbar).Q 0 ab1 ab2 z) (chartSwapBar i₁) →
          AtlasInChart (R_bar pbar).OY ((R_bar pbar).Q 0 ab1 ab2 z) (chartSwapBar i₂) →
          let q : F1PhasePt :=
            f1ContactToPhase (atlasCoord (R_bar pbar).phiY ((R_bar pbar).Q 0 ab1 ab2 z) (chartSwapBar i₁)) t
          q ∈ U_sq_bar (chartSwapBar i₁) →
          f1ContactSymplect ((R_bar pbar).phiY (chartSwapBar i₁) (chartSwapBar i₂))
            ((R_bar pbar).cY (chartSwapBar i₁) (chartSwapBar i₂)) q ∈ U_sq_bar (chartSwapBar i₂) →
          q ∈ U_ov_bar i₁ i₂) ∧
      -- (2a) Jointly holomorphic mutually inverse sheaf-local quantizations `JOp, JOpInv` on `Ω'`
      (∀ i : Fin n,
        let Φp : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
          fun p => opCompPhaseMap (Rbar p) (J_rev p) i (chartSwap i)
        let ΦInvp : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
          fun p q =>
            let r := opCompPhaseMap (Rbar_bar (h4ConjParamV1 p)) (J_rev_bar (h4ConjParamV1 p))
              (chartSwap i) i (conjVec q.1, conjVec q.2)
            (conjVec r.1, conjVec r.2)
        (∀ p ∈ Ω',
          f1IsSheafLocalOpMap ((Rbar p).UOp i) (opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i))
            (JOp p i) (Φp p) ∧
          f1IsSheafLocalOpMap (opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i)) ((Rbar p).UOp i)
            (JOpInv p i) (ΦInvp p) ∧
          Set.MapsTo (Φp p) (opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i)) ((Rbar p).UOp i) ∧
          Set.MapsTo (ΦInvp p) ((Rbar p).UOp i) (opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i)) ∧
          (∀ q ∈ opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i), ΦInvp p (Φp p q) = q) ∧
          (∀ w ∈ (Rbar p).UOp i, Φp p (ΦInvp p w) = w) ∧
          (∀ V_src V_tgt V_rev : Set F1PhasePt,
            IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar p).UOp i →
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i) →
            IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ (Rbar p).UOp i → V_rev ⊆ V_src →
            Set.MapsTo (Φp p) V_tgt V_src → Set.MapsTo (ΦInvp p) V_rev V_tgt →
            ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (JOpInv p i (JOp p i P)) P) ∧
          (∀ V_tgt V_rev V_inv : Set F1PhasePt,
            IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i) →
            IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ (Rbar p).UOp i →
            IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ opCompDtgt (Rbar p) (R p) (J_rev p) i (chartSwap i) →
            V_inv ⊆ V_tgt →
            Set.MapsTo (ΦInvp p) V_rev V_tgt → Set.MapsTo (Φp p) V_inv V_rev →
            ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (JOp p i (JOpInv p i P)) P)) ∧
        (∀ c_idx : Fin 3,
          f4FamilyIsAnalytic 0 Ω' (U_tgt i) (fun p => JOp p i (f1ZCoordY c_idx)) ∧
          f4FamilyIsAnalytic 1 Ω' (U_tgt i) (fun p => JOp p i (f1ZCoordP c_idx))) ∧
        (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ)
            (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen Ω'' → Ω'' ⊆ Ω' →
          IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω'', V_src ⊆ (Rbar p).UOp i) →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt i →
          (∀ p ∈ Ω'', Set.MapsTo (Φp p) V_tgt V_src) →
          f4FamilyIsAnalytic m Ω'' V_src P →
          f4FamilyIsAnalytic m Ω'' V_tgt (fun p => JOp p i (P p))) ∧
        (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt) (m : ℤ)
            (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen Ω'' → Ω'' ⊆ Ω' →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt i →
          IsOpen V_rev → f1IsConic V_rev → (∀ p ∈ Ω'', V_rev ⊆ (Rbar p).UOp i) →
          (∀ p ∈ Ω'', Set.MapsTo (ΦInvp p) V_rev V_tgt) →
          f4FamilyIsAnalytic m Ω'' V_tgt P →
          f4FamilyIsAnalytic m Ω'' V_rev (fun p => JOpInv p i (P p)))) ∧
      -- (2b) Symmetric `JOp_bar, JOpInv_bar` on `Ω'bar`
      (∀ i : Fin n,
        let Φ_bar_p : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
          fun pbar => opCompPhaseMap (Rbar_bar pbar) (J_rev_bar pbar) i (chartSwapBar i)
        let ΦInv_bar_p : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
          fun pbar q =>
            let r := opCompPhaseMap (Rbar (h4ConjParamV1 pbar)) (J_rev (h4ConjParamV1 pbar))
              (chartSwapBar i) i (conjVec q.1, conjVec q.2)
            (conjVec r.1, conjVec r.2)
        (∀ pbar ∈ Ω'bar,
          f1IsSheafLocalOpMap ((Rbar_bar pbar).UOp i)
            (opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i))
            (JOp_bar pbar i) (Φ_bar_p pbar) ∧
          f1IsSheafLocalOpMap
            (opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i))
            ((Rbar_bar pbar).UOp i)
            (JOpInv_bar pbar i) (ΦInv_bar_p pbar) ∧
          Set.MapsTo (Φ_bar_p pbar)
            (opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i))
            ((Rbar_bar pbar).UOp i) ∧
          Set.MapsTo (ΦInv_bar_p pbar) ((Rbar_bar pbar).UOp i)
            (opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i)) ∧
          (∀ q ∈ opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i),
            ΦInv_bar_p pbar (Φ_bar_p pbar q) = q) ∧
          (∀ w ∈ (Rbar_bar pbar).UOp i, Φ_bar_p pbar (ΦInv_bar_p pbar w) = w) ∧
          (∀ V_src V_tgt V_rev : Set F1PhasePt,
            IsOpen V_src → f1IsConic V_src → V_src ⊆ (Rbar_bar pbar).UOp i →
            IsOpen V_tgt → f1IsConic V_tgt →
            V_tgt ⊆ opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i) →
            IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ (Rbar_bar pbar).UOp i → V_rev ⊆ V_src →
            Set.MapsTo (Φ_bar_p pbar) V_tgt V_src → Set.MapsTo (ΦInv_bar_p pbar) V_rev V_tgt →
            ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (JOpInv_bar pbar i (JOp_bar pbar i P)) P) ∧
          (∀ V_tgt V_rev V_inv : Set F1PhasePt,
            IsOpen V_tgt → f1IsConic V_tgt →
            V_tgt ⊆ opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i) →
            IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ (Rbar_bar pbar).UOp i →
            IsOpen V_inv → f1IsConic V_inv →
            V_inv ⊆ opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i (chartSwapBar i) →
            V_inv ⊆ V_tgt →
            Set.MapsTo (ΦInv_bar_p pbar) V_rev V_tgt → Set.MapsTo (Φ_bar_p pbar) V_inv V_rev →
            ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (JOp_bar pbar i (JOpInv_bar pbar i P)) P)) ∧
        (∀ c_idx : Fin 3,
          f4FamilyIsAnalytic 0 Ω'bar (U_tgt_bar i) (fun pbar => JOp_bar pbar i (f1ZCoordY c_idx)) ∧
          f4FamilyIsAnalytic 1 Ω'bar (U_tgt_bar i) (fun pbar => JOp_bar pbar i (f1ZCoordP c_idx))) ∧
        (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ)
            (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen Ω'' → Ω'' ⊆ Ω'bar →
          IsOpen V_src → f1IsConic V_src → (∀ pbar ∈ Ω'', V_src ⊆ (Rbar_bar pbar).UOp i) →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_bar i →
          (∀ pbar ∈ Ω'', Set.MapsTo (Φ_bar_p pbar) V_tgt V_src) →
          f4FamilyIsAnalytic m Ω'' V_src P →
          f4FamilyIsAnalytic m Ω'' V_tgt (fun pbar => JOp_bar pbar i (P pbar))) ∧
        (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt) (m : ℤ)
            (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen Ω'' → Ω'' ⊆ Ω'bar →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_bar i →
          IsOpen V_rev → f1IsConic V_rev → (∀ pbar ∈ Ω'', V_rev ⊆ (Rbar_bar pbar).UOp i) →
          (∀ pbar ∈ Ω'', Set.MapsTo (ΦInv_bar_p pbar) V_rev V_tgt) →
          f4FamilyIsAnalytic m Ω'' V_tgt P →
          f4FamilyIsAnalytic m Ω'' V_rev (fun pbar => JOpInv_bar pbar i (P pbar)))) ∧
      -- (3a) S3.3 linking identities on `Ω'`
      (∀ p ∈ Ω',
        (∀ a b : Fin n,
          (R p).OY a b = {y ∈ (O p.1 p.2).OY (ref a) (ref b) |
            y ∈ (R p).UY a ∧ (O p.1 p.2).phiY (ref a) (ref b) y ∈ (R p).UY b} ∧
          (R p).phiY a b = (O p.1 p.2).phiY (ref a) (ref b)) ∧
        (∀ j : Fin n,
          Metric.ball (y_c j) (r_tgt j) ⊆ (R p).UY j ∧ (R p).UY j ⊆ Metric.ball (y_c j) (r_0 j) ∧
          h2ConicTube (p9ToH2Pt (y_c j)) (r_tgt j) ⊆ (R p).UOp j ∧
          (R p).UOp j ⊆ h2ConicTube (p9ToH2Pt (y_c j)) (r_0 j)) ∧
        (∀ i : Fin n,
          JOp p i = kQ (chartSwap i) p ∧ JOpInv p i = kInv (chartSwap i) p ∧
          (J_rev p).Vsrc i = (Rbar p).UY i ∧
          (∀ q ∈ (R p).UOp (chartSwap i),
            opCompPhaseMap (Rbar p) (J_rev p) i (chartSwap i) q =
              f1ContactSymplect (Φ (chartSwap i) p) (c (chartSwap i) p) q)) ∧
        (∀ j : Fin n, (J_rev p).Vtgt j = (R p).UY j) ∧
        (∀ i j : Fin n, opCompDtgt (Rbar p) (R p) (J_rev p) i j ⊆ (R p).OOp j (chartSwap i))) ∧
      -- (3b) Symmetric S3.3 linking identities on `Ω'bar`
      (∀ pbar ∈ Ω'bar,
        (∀ a b : Fin n,
          (R_bar pbar).OY a b = {y ∈ (O pbar.1 pbar.2).OY (refBar a) (refBar b) |
            y ∈ (R_bar pbar).UY a ∧ (O pbar.1 pbar.2).phiY (refBar a) (refBar b) y ∈ (R_bar pbar).UY b} ∧
          (R_bar pbar).phiY a b = (O pbar.1 pbar.2).phiY (refBar a) (refBar b)) ∧
        (∀ i : Fin n,
          Metric.ball (u_c i) (r_tgt_bar i) ⊆ (R_bar pbar).UY i ∧ (R_bar pbar).UY i ⊆ Metric.ball (u_c i) (r_0_bar i) ∧
          h2ConicTube (p9ToH2Pt (u_c i)) (r_tgt_bar i) ⊆ (R_bar pbar).UOp i ∧
          (R_bar pbar).UOp i ⊆ h2ConicTube (p9ToH2Pt (u_c i)) (r_0_bar i)) ∧
        (∀ i : Fin n,
          JOp_bar pbar i = kQ_bar (chartSwapBar i) pbar ∧ JOpInv_bar pbar i = kInv_bar (chartSwapBar i) pbar ∧
          (J_rev_bar pbar).Vsrc i = (Rbar_bar pbar).UY i ∧
          (∀ q ∈ (R_bar pbar).UOp (chartSwapBar i),
            opCompPhaseMap (Rbar_bar pbar) (J_rev_bar pbar) i (chartSwapBar i) q =
              f1ContactSymplect (Φ_bar (chartSwapBar i) pbar) (c_bar (chartSwapBar i) pbar) q)) ∧
        (∀ j : Fin n, (J_rev_bar pbar).Vtgt j = (R_bar pbar).UY j) ∧
        (∀ i j : Fin n, opCompDtgt (Rbar_bar pbar) (R_bar pbar) (J_rev_bar pbar) i j ⊆
          (R_bar pbar).OOp j (chartSwapBar i)))

end ProjectiveTwistorEinsteinGerms.Cards

end
