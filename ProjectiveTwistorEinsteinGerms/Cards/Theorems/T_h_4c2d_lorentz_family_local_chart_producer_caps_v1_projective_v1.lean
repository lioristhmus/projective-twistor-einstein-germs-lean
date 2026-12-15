module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_actual_hausdorff_open_germ_v1

/-!
# Appendix H.4 / S3 Helper Card S3.3x: Local Paired Rooted Real-Structure Chart Producer with Restriction Stability, Sky Cores, and Labelled-Core Proximity
(`T_h_4c2d_lorentz_family_local_chart_producer_caps_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division by `Λ`).

Bridge between S3.1/S3.3 and S3.4 (`T_h_4c2d_lorentz_family_chart_gluing_v1` Clause (1)): the
conclusion is, verbatim, the "local paired rooted real-structure chart producer" hypothesis of
S3.4 Clause (1) (with its `Ω₀` renamed `Ω₁`).  Inputs are exactly the data produced by S3.1
(`T_h_4c2d_lorentz_family_normal_metric_and_aff_v1` Clause (2)): paired Lorentz compatibility of
`F` on `(K_sym, Ω₀)`, relative contact-overlap Hausdorffness on `Ω₀` (Def. H.1 L4559), the
whole-parameter normalized cone flat `f₁` matching `F.base.rootAtlas.flat`, and, on a
`h4ConjParamV1`-symmetric open `Ω_c ⊆ Ω₀`, the derived holomorphic paired calibrated-affine
comparison families `J_aff_orig` with base germ `conjBaseMap (φ_exp p̄) ∘ ψ_exp p` around every
point (S3.1 Clause (2c) verbatim).  For every `h4ConjParamV1`-symmetric open `Ω₁` with
`K_sym ⊆ Ω₁ ⊆ Ω_c`, every `p₀ ∈ K_sym` and every `ε > 0` it produces a paired chart
`(Ω_p, h4ConjParamV1 ⁻¹' Ω_p)` inside `Ω₁` such that (Thm. H.4 L4717–4719, closed-star refinement
by metric balls of small radius centred on the compact characteristic):
- all barred/unbarred outputs coincide literally when `h4ConjParamV1 p₀ = p₀`;
- `IsRootedOpRealFamilyChartV1` holds on EVERY open `Ω'' ⊆ Ω_p` (resp. `Ω'' ⊆ Ω_pb`);
- the base-map identity and B8 induced sky-chart membership hold on both sides;
- closed sky cores `InCore`, `InCore_bar` cover the closed unit bidisc of every sky, lie in the
  buffered tubes `U_sq`, and are `ε`-close (in contact coordinates) to the labelled compact core
  `F.base.labelledCore` at `p₀` and at `h4ConjParamV1 p₀`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3x: local paired rooted real-structure chart producer (restriction-stable
`IsRootedOpRealFamilyChartV1Projective`, base-map identity, B8, and `ε`-fine closed sky cores near
`F.base.labelledCore`) around every point of `K_sym`, from the S3.1 output data. -/
def T_h_4c2d_lorentz_family_local_chart_producer_caps_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (K_sym Ω₀ Ω_c Ω₁ : Set (H1PassiveParameterV1 k))
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (φ_exp ψ_exp : H1PassiveParameterV1 k × Point → Point),
    let g₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1ConeCoverIdx → F1QuadricPt → ℂ :=
      fun w => (O w.1.1 w.1.2).coneLocSys w.2
    let e₁ : H1PassivePointV1 k → ℂ := fun w => (O w.1.1 w.1.2).coneFrame w.2
    let S₁ : Set (H1PassivePointV1 k) := h4ConeFrameParentV1 F.base.pointParent e₁
    IsPairedLorentzCompatibleOpFamilyV1Projective F K_sym Ω₀ →
    -- One exact ambient over Ω₀, with cap-only graph closure and
    -- coverage of the same actual central skies in retained pointCore.
    ∀ (r_g : Setoid (Sigma fun i : ι => ↥(h4c2dActualGermChartV1 O Ω₀ i)))
      (W_g : Set (Quotient r_g)),
    (∀ i, IsOpen (h4c2dActualGermCapV1 O Ω₀ r_g W_g i)) →
    let cap (p : H1PassiveParameterV1 k) (i : ι) : Set P9Pt :=
      {x | (p, x) ∈ h4c2dActualGermCapV1 O Ω₀ r_g W_g i}
    (∀ p ∈ Ω₀, (p, (0 : MPt)) ∈ F.base.pointCore →
      ∀ (i : ι) (b c : Bool) (w : ℂ × ℂ),
        let q := (O p.1 p.2).Q 0 b c w
        AtlasInChart (O p.1 p.2).OY q i →
        atlasCoord (O p.1 p.2).phiY q i ∈ cap p i) →
    (∀ (i j : ι) (p : H1PassiveParameterV1 k), p ∈ Ω₀ →
      ∀ (y₁ : P9Pt), y₁ ∈ cap p i →
      ∀ (y₂ : P9Pt), y₂ ∈ cap p j →
      (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
        (∀ m, ps m ∈ Ω₀ ∧ s m ∈ (O (ps m).1 (ps m).2).OY i j) ∧
        Filter.Tendsto ps Filter.atTop (nhds p) ∧
        Filter.Tendsto s Filter.atTop (nhds y₁) ∧
        Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i j (s m)) Filter.atTop (nhds y₂)) →
      y₁ ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j y₁ = y₂) →
    -- Whole-parameter normalized cone flat `f₁` matching `F.base.rootAtlas.flat` (S3.1 (2a))
    h4HasNormalizedConeFlatV1 S₁ g₁ e₁ f₁ →
    (∀ w ∈ S₁, (∃ c : α, w ∈ F.base.rootAtlas.X c) →
      ∀ I z, z ∈ f1SkyConeSlitDom I →
        (e₁ w / F.base.rootAtlas.flat w ((false, false), false) f1CalibratedConePt) *
          F.base.rootAtlas.flat w I z = f₁ w I z) →
    -- Symmetric open `Ω_c ⊆ Ω₀` carrying the derived comparison families (S3.1 (2c) at the retained centers)
    IsOpen Ω_c → Ω_c ⊆ Ω₀ → (∀ p ∈ Ω_c, h4ConjParamV1 p ∈ Ω_c) →
    (∀ p₀ ∈ K_sym,
      ∃ (Ω_m : Set (H1PassiveParameterV1 k)) (ρ_base : ℝ)
        (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι),
        let Ωbar_m : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_m
        IsOpen Ω_m ∧ p₀ ∈ Ω_m ∧ Ω_m ⊆ Ω_c ∧
        (h4ConjParamV1 p₀ = p₀ → Ωbar_m = Ω_m ∧ J_aff_orig_bar = J_aff_orig) ∧
        (h4ConjParamV1 p₀ ≠ p₀ → Disjoint Ω_m Ωbar_m) ∧
        IsPairedCalibratedAffineRealFamilyV1 O Ω_m ρ_base J_aff_orig J_aff_orig_bar ∧
        IsPairedCalibratedAffineRealFamilyV1 O Ωbar_m ρ_base J_aff_orig_bar J_aff_orig ∧
        (∀ p ∈ Ω_m,
          (J_aff_orig p).base =ᶠ[𝓝 (0 : MPt)]
            (fun x : MPt => conjBaseMap (fun y : MPt => φ_exp (h4ConjParamV1 p, y)) (ψ_exp (p, x)))) ∧
        (∀ p ∈ Ωbar_m,
          (J_aff_orig_bar p).base =ᶠ[𝓝 (0 : MPt)]
            (fun x : MPt => conjBaseMap (fun y : MPt => φ_exp (h4ConjParamV1 p, y)) (ψ_exp (p, x))))) →
    -- Target symmetric open neighbourhood `Ω₁` of `K_sym` inside `Ω_c`
    IsOpen Ω₁ → K_sym ⊆ Ω₁ → Ω₁ ⊆ Ω_c → (∀ p ∈ Ω₁, h4ConjParamV1 p ∈ Ω₁) →
    -- Local paired rooted real-structure chart producer around every `p₀ ∈ K_sym` for any `ε > 0`
    -- (verbatim the hypothesis of `T_h_4c2d_lorentz_family_chart_gluing_v1` Clause (1) on `Ω₁`)
    (∀ (p₀ : H1PassiveParameterV1 k), p₀ ∈ K_sym → ∀ ε : ℝ, 0 < ε →
      ∃ (Ω_p : Set (H1PassiveParameterV1 k)) (ρ_p ρ_bar : ℝ) (n₀ : ℕ)
        (ref refBar : Fin n₀ → ι) (chartSwap chartSwapBar : Fin n₀ → Fin n₀)
        (R R_bar : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n₀))
        (h_to h_to_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n₀))
        (h_from h_from_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₀) ι)
        (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
        (J_aff J_aff_bar : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n₀) (Fin n₀))
        (U_tgt U_tgt_bar U_sq U_sq_bar : Fin n₀ → Set F1PhasePt)
        (U_ov U_ov_bar : Fin n₀ → Fin n₀ → Set F1PhasePt)
        (JOp JOp_bar : H1PassiveParameterV1 k → Fin n₀ → F1ZSym → F1ZSym)
        (TOp TOp_bar : H1PassiveParameterV1 k → Fin n₀ → Fin n₀ → F1ZSym)
        (ZOp ZOp_bar : H1PassiveParameterV1 k → Fin n₀ → F1ZSym)
        (jMod jMod_bar : H1PassiveParameterV1 k → Fin n₀ → OpModSec → OpModSec)
        (comp comp_bar : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n₀) (Fin n₀))
        (V_mod V_mod_bar V_mid V_mid_bar V_sq V_sq_bar : Fin n₀ → Set H3ModQ)
        (q0 q0_bar : Fin n₀ → ℂ × ℂ) (rZ rTh rZ_bar rTh_bar : ℝ)
        (phi_st phi_st_bar : H1PassiveParameterV1 k → Fin n₀ → F1PhasePt → F1PhasePt)
        (straight straight_bar : H1PassiveParameterV1 k → Fin n₀ → F1ZSym → F1ZSym)
        (iso isoInv iso_bar isoInv_bar τ_J τ_J_bar :
          H1PassiveParameterV1 k → Fin n₀ → OpModSec → OpModSec)
        (InCore InCore_bar : H1PassiveParameterV1 k → Fin n₀ → Bool → Bool → ℂ × ℂ → Prop),
        let Ω_pb := h4ConjParamV1 ⁻¹' Ω_p
        let p₀bar := h4ConjParamV1 p₀
        IsOpen Ω_p ∧ p₀ ∈ Ω_p ∧ Ω_p ⊆ Ω₁ ∧ 0 < n₀ ∧
        (p₀bar = p₀ → Ω_pb = Ω_p ∧
          refBar = ref ∧ chartSwapBar = chartSwap ∧
          R_bar = R ∧ h_to_bar = h_to ∧ h_from_bar = h_from ∧
          J_aff_orig_bar = J_aff_orig ∧ J_aff_bar = J_aff ∧
          U_tgt_bar = U_tgt ∧ U_sq_bar = U_sq ∧ U_ov_bar = U_ov ∧
          JOp_bar = JOp ∧ TOp_bar = TOp ∧ ZOp_bar = ZOp ∧ jMod_bar = jMod ∧ comp_bar = comp ∧
          V_mod_bar = V_mod ∧ V_mid_bar = V_mid ∧ V_sq_bar = V_sq ∧ q0_bar = q0 ∧
          rZ_bar = rZ ∧ rTh_bar = rTh ∧ ρ_bar = ρ_p ∧
          phi_st_bar = phi_st ∧ straight_bar = straight ∧
          iso_bar = iso ∧ isoInv_bar = isoInv ∧ τ_J_bar = τ_J ∧ InCore_bar = InCore) ∧
        (∀ Ω'' : Set (H1PassiveParameterV1 k), IsOpen Ω'' → Ω'' ⊆ Ω_p →
          IsRootedOpRealFamilyChartV1Projective F f₁ Ω'' ρ_p n₀ ref refBar chartSwap chartSwapBar R R_bar
            h_to h_to_bar h_from J_aff_orig J_aff_orig_bar J_aff J_aff_bar
            U_tgt U_tgt_bar U_sq U_sq_bar U_ov JOp JOp_bar TOp ZOp ZOp_bar jMod jMod_bar comp
            V_mod V_mod_bar V_mid V_mid_bar V_sq q0 rZ rTh phi_st straight iso isoInv isoInv_bar τ_J τ_J_bar) ∧
        (∀ Ω'' : Set (H1PassiveParameterV1 k), IsOpen Ω'' → Ω'' ⊆ Ω_pb →
          IsRootedOpRealFamilyChartV1Projective F f₁ Ω'' ρ_bar n₀ refBar ref chartSwapBar chartSwap R_bar R
            h_to_bar h_to h_from_bar J_aff_orig_bar J_aff_orig J_aff_bar J_aff
            U_tgt_bar U_tgt U_sq_bar U_sq U_ov_bar JOp_bar JOp TOp_bar ZOp_bar ZOp jMod_bar jMod comp_bar
            V_mod_bar V_mod V_mid_bar V_mid V_sq_bar q0_bar rZ_bar rTh_bar phi_st_bar straight_bar
            iso_bar isoInv_bar isoInv τ_J_bar τ_J) ∧
        (∀ p ∈ Ω_p, (J_aff_orig p).base =ᶠ[𝓝 (0 : MPt)]
          (fun x : MPt => conjBaseMap (fun y : MPt => φ_exp (h4ConjParamV1 p, y)) (ψ_exp (p, x)))) ∧
        (∀ pb ∈ Ω_pb, (J_aff_orig_bar pb).base =ᶠ[𝓝 (0 : MPt)]
          (fun x : MPt => conjBaseMap (fun y : MPt => φ_exp (h4ConjParamV1 pb, y)) (ψ_exp (pb, x)))) ∧
        (∀ p ∈ Ω_p, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n₀) (y : P9Pt),
          AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1' ab2' z') (ref j, y) →
          y ∈ (R p).UY j → AtlasInChart (R p).OY ((R p).Q 0 ab1' ab2' z') j) ∧
        (∀ pb ∈ Ω_pb, ∀ (ab1' ab2' : Bool) (z' : ℂ × ℂ) (j : Fin n₀) (y : P9Pt),
          AtlasSame (O pb.1 pb.2).OY (O pb.1 pb.2).phiY ((O pb.1 pb.2).Q 0 ab1' ab2' z') (refBar j, y) →
          y ∈ (R_bar pb).UY j → AtlasInChart (R_bar pb).OY ((R_bar pb).Q 0 ab1' ab2' z') j) ∧
        (∀ (j : Fin n₀) (ab1 ab2 : Bool),
          IsOpen {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ Ω_p ∧ ¬ InCore x.1 j ab1 ab2 x.2}) ∧
        (∀ (j : Fin n₀) (ab1 ab2 : Bool),
          IsOpen {x : H1PassiveParameterV1 k × (ℂ × ℂ) | x.1 ∈ Ω_pb ∧ ¬ InCore_bar x.1 j ab1 ab2 x.2}) ∧
        (∀ p ∈ Ω_p, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
          ∃ j : Fin n₀, InCore p j ab1 ab2 z) ∧
        (∀ pb ∈ Ω_pb, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ‖z.1‖ ≤ 1 → ‖z.2‖ ≤ 1 →
          ∃ j : Fin n₀, InCore_bar pb j ab1 ab2 z) ∧
        (∀ p ∈ Ω_p, ∀ (j : Fin n₀) (ab1 ab2 : Bool) (z : ℂ × ℂ), InCore p j ab1 ab2 z →
          let i := chartSwapBar j
          let q₁ := f1ContactToPhase (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j) 1
          let qbar₁ := opCompPhaseMap (conjOpTuple (R_bar (h4ConjParamV1 p)))
            (conjCalibratedAffineHom (J_aff_bar (h4ConjParamV1 p))) i j q₁
          AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) j ∧
          q₁ ∈ U_sq j ∧
          qbar₁ ∈ f1ConjPhaseSet (U_sq_bar i ∩ U_tgt_bar j) ∧
          (∃ v₁ : H3ModQ, ((p₀, (0 : MPt)), v₁) ∈ F.base.labelledCore (ref j) ∧
            dist (atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) j)
              (atlasCoord (O p₀.1 p₀.2).phiY
                ((O p₀.1 p₀.2).Q 0 ((O p₀.1 p₀.2).modPatch (ref j)).1
                  ((O p₀.1 p₀.2).modPatch (ref j)).2 (v₁ 0, v₁ 1)) (ref j)) < ε) ∧
          (∃ v₂ : H3ModQ, ((p₀bar, (0 : MPt)), v₂) ∈ F.base.labelledCore (refBar i) ∧
            dist (conjVec (f1PhaseToContact qbar₁))
              (atlasCoord (O p₀bar.1 p₀bar.2).phiY
                ((O p₀bar.1 p₀bar.2).Q 0 ((O p₀bar.1 p₀bar.2).modPatch (refBar i)).1
                  ((O p₀bar.1 p₀bar.2).modPatch (refBar i)).2 (v₂ 0, v₂ 1)) (refBar i)) < ε)) ∧
        (∀ pb ∈ Ω_pb, ∀ (i : Fin n₀) (ab1 ab2 : Bool) (z : ℂ × ℂ), InCore_bar pb i ab1 ab2 z →
          let j := chartSwap i
          let r₁ := f1ContactToPhase (atlasCoord (R_bar pb).phiY ((R_bar pb).Q 0 ab1 ab2 z) i) 1
          let rbar₁ := opCompPhaseMap (conjOpTuple (R (h4ConjParamV1 pb)))
            (conjCalibratedAffineHom (J_aff (h4ConjParamV1 pb))) j i r₁
          AtlasInChart (R_bar pb).OY ((R_bar pb).Q 0 ab1 ab2 z) i ∧
          r₁ ∈ U_sq_bar i ∧
          rbar₁ ∈ f1ConjPhaseSet (U_sq j ∩ U_tgt i) ∧
          (∃ v₁ : H3ModQ, ((p₀bar, (0 : MPt)), v₁) ∈ F.base.labelledCore (refBar i) ∧
            dist (atlasCoord (R_bar pb).phiY ((R_bar pb).Q 0 ab1 ab2 z) i)
              (atlasCoord (O p₀bar.1 p₀bar.2).phiY
                ((O p₀bar.1 p₀bar.2).Q 0 ((O p₀bar.1 p₀bar.2).modPatch (refBar i)).1
                  ((O p₀bar.1 p₀bar.2).modPatch (refBar i)).2 (v₁ 0, v₁ 1)) (refBar i)) < ε) ∧
          (∃ v₂ : H3ModQ, ((p₀, (0 : MPt)), v₂) ∈ F.base.labelledCore (ref j) ∧
            dist (conjVec (f1PhaseToContact rbar₁))
              (atlasCoord (O p₀.1 p₀.2).phiY
                ((O p₀.1 p₀.2).Q 0 ((O p₀.1 p₀.2).modPatch (ref j)).1
                  ((O p₀.1 p₀.2).modPatch (ref j)).2 (v₂ 0, v₂ 1)) (ref j)) < ε)))

end ProjectiveTwistorEinsteinGerms.Cards

end
