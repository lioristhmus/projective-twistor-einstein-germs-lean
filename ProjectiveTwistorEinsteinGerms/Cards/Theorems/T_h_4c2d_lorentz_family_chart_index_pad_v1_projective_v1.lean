module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4_projective_real_families_v1

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# S3.4b1b: Divisibility Chart-Index Padding for Paired Rooted Real-Structure Charts
(`T_h_4c2d_lorentz_family_chart_index_pad_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public `Prop`; `set_option autoImplicit false`): given any paired rooted
real-structure family `(Ω_m, h4ConjParamV1 ⁻¹' Ω_m)` with `n₀ > 0` refinement charts and any
uniform multiple `n > 0` (`n₀ ∣ n`), constructs a padded paired chart family indexed by `Fin n`
together with a surjection `π : Fin n → Fin n₀` preserving:
1. Both `IsRootedOpRealFamilyChartV1` predicates (including full B3 root-atlas anchoring,
   real-slice `IsRootedOpRealStructureV1`, and `s ≠ 1` framing rigidity);
2. Exact pullback along `π` for `ref`, `U_sq`, `U_tgt`, `chartSwap`, `AtlasInChart`, `atlasCoord`,
   and `(comp p).spin` (hence B8, `labelledCore` distance bounds, and `J6LorentzDualityNaturality`);
3. Literal self-conjugacy (all 23 `_bar = forward` equalities preserved on the nose).
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3.4b1b: divisibility chart-index padding `n₀ ∣ n` for paired rooted real-structure family charts,
preserving both `IsRootedOpRealFamilyChartV1Projective` predicates, pullback along `π : Fin n → Fin n₀`,
`J6LorentzDualityNaturality`, and literal self-conjugacy. -/
def T_h_4c2d_lorentz_family_chart_index_pad_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (f₁ : H1PassivePointV1 k → F1ConeCoverIdx → F1QuadricPt → ℂ)
    (Ω_m : Set (H1PassiveParameterV1 k)) (ρ_base ρ_bar : ℝ)
    (n₀ n : ℕ)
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
    (iso isoInv iso_bar isoInv_bar τ_J τ_J_bar : H1PassiveParameterV1 k → Fin n₀ → OpModSec → OpModSec),
    0 < n₀ → 0 < n → n₀ ∣ n →
    IsRootedOpRealFamilyChartV1Projective F f₁ Ω_m ρ_base n₀ ref refBar chartSwap chartSwapBar
      R R_bar h_to h_to_bar h_from J_aff_orig J_aff_orig_bar J_aff J_aff_bar
      U_tgt U_tgt_bar U_sq U_sq_bar U_ov JOp JOp_bar TOp ZOp ZOp_bar jMod jMod_bar comp
      V_mod V_mod_bar V_mid V_mid_bar V_sq q0 rZ rTh phi_st straight iso isoInv isoInv_bar
      τ_J τ_J_bar →
    IsRootedOpRealFamilyChartV1Projective F f₁ (h4ConjParamV1 ⁻¹' Ω_m) ρ_bar n₀ refBar ref
      chartSwapBar chartSwap R_bar R h_to_bar h_to h_from_bar J_aff_orig_bar J_aff_orig
      J_aff_bar J_aff U_tgt_bar U_tgt U_sq_bar U_sq U_ov_bar JOp_bar JOp TOp_bar
      ZOp_bar ZOp jMod_bar jMod comp_bar V_mod_bar V_mod V_mid_bar V_mid V_sq_bar
      q0_bar rZ_bar rTh_bar phi_st_bar straight_bar iso_bar isoInv_bar isoInv
      τ_J_bar τ_J →
    ∃ (ref_p refBar_p : Fin n → ι) (chartSwap_p chartSwapBar_p : Fin n → Fin n)
      (R_p R_bar_p : H1PassiveParameterV1 k → IndependentOperatorTuple (Fin n))
      (h_to_p h_to_bar_p : H1PassiveParameterV1 k → CalibratedAffineHom ι (Fin n))
      (h_from_p h_from_bar_p : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) ι)
      (J_aff_p J_aff_bar_p : H1PassiveParameterV1 k → CalibratedAffineHom (Fin n) (Fin n))
      (U_tgt_p U_tgt_bar_p U_sq_p U_sq_bar_p : Fin n → Set F1PhasePt)
      (U_ov_p U_ov_bar_p : Fin n → Fin n → Set F1PhasePt)
      (JOp_p JOp_bar_p : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
      (TOp_p TOp_bar_p : H1PassiveParameterV1 k → Fin n → Fin n → F1ZSym)
      (ZOp_p ZOp_bar_p : H1PassiveParameterV1 k → Fin n → F1ZSym)
      (jMod_p jMod_bar_p : H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
      (comp_p comp_bar_p : H1PassiveParameterV1 k → OpPhysicalComparison (Fin n) (Fin n))
      (V_mod_p V_mod_bar_p V_mid_p V_mid_bar_p V_sq_p V_sq_bar_p : Fin n → Set H3ModQ)
      (q0_p q0_bar_p : Fin n → ℂ × ℂ)
      (phi_st_p phi_st_bar_p : H1PassiveParameterV1 k → Fin n → F1PhasePt → F1PhasePt)
      (straight_p straight_bar_p : H1PassiveParameterV1 k → Fin n → F1ZSym → F1ZSym)
      (iso_p isoInv_p iso_bar_p isoInv_bar_p τ_J_p τ_J_bar_p :
        H1PassiveParameterV1 k → Fin n → OpModSec → OpModSec)
      (π : Fin n → Fin n₀),
      Function.Surjective π ∧
      IsRootedOpRealFamilyChartV1Projective F f₁ Ω_m ρ_base n ref_p refBar_p chartSwap_p chartSwapBar_p
        R_p R_bar_p h_to_p h_to_bar_p h_from_p J_aff_orig J_aff_orig_bar J_aff_p J_aff_bar_p
        U_tgt_p U_tgt_bar_p U_sq_p U_sq_bar_p U_ov_p JOp_p JOp_bar_p TOp_p ZOp_p ZOp_bar_p
        jMod_p jMod_bar_p comp_p V_mod_p V_mod_bar_p V_mid_p V_mid_bar_p V_sq_p q0_p rZ rTh
        phi_st_p straight_p iso_p isoInv_p isoInv_bar_p τ_J_p τ_J_bar_p ∧
      IsRootedOpRealFamilyChartV1Projective F f₁ (h4ConjParamV1 ⁻¹' Ω_m) ρ_bar n refBar_p ref_p
        chartSwapBar_p chartSwap_p R_bar_p R_p h_to_bar_p h_to_p h_from_bar_p J_aff_orig_bar
        J_aff_orig J_aff_bar_p J_aff_p U_tgt_bar_p U_tgt_p U_sq_bar_p U_sq_p U_ov_bar_p
        JOp_bar_p JOp_p TOp_bar_p ZOp_bar_p ZOp_p jMod_bar_p jMod_p comp_bar_p
        V_mod_bar_p V_mod_p V_mid_bar_p V_mid_p V_sq_bar_p q0_bar_p rZ_bar rTh_bar
        phi_st_bar_p straight_bar_p iso_bar_p isoInv_bar_p isoInv_p τ_J_bar_p τ_J_p ∧
      (∀ i : Fin n,
        ref_p i = ref (π i) ∧ refBar_p i = refBar (π i) ∧
        U_sq_p i = U_sq (π i) ∧ U_sq_bar_p i = U_sq_bar (π i) ∧
        U_tgt_p i = U_tgt (π i) ∧ U_tgt_bar_p i = U_tgt_bar (π i) ∧
        π (chartSwap_p i) = chartSwap (π i) ∧ π (chartSwapBar_p i) = chartSwapBar (π i)) ∧
      (∀ p (ab1 ab2 : Bool) (z : ℂ × ℂ) (i : Fin n),
        (AtlasInChart (R_p p).OY ((R_p p).Q 0 ab1 ab2 z) i ↔
          AtlasInChart (R p).OY ((R p).Q 0 ab1 ab2 z) (π i)) ∧
        atlasCoord (R_p p).phiY ((R_p p).Q 0 ab1 ab2 z) i =
          atlasCoord (R p).phiY ((R p).Q 0 ab1 ab2 z) (π i) ∧
        (AtlasInChart (R_bar_p p).OY ((R_bar_p p).Q 0 ab1 ab2 z) i ↔
          AtlasInChart (R_bar p).OY ((R_bar p).Q 0 ab1 ab2 z) (π i)) ∧
        atlasCoord (R_bar_p p).phiY ((R_bar_p p).Q 0 ab1 ab2 z) i =
          atlasCoord (R_bar p).phiY ((R_bar p).Q 0 ab1 ab2 z) (π i)) ∧
      (∀ p,
        (comp_p p).spin = (comp p).spin ∧ (comp_bar_p p).spin = (comp_bar p).spin ∧
        (J6LorentzDualityNaturality (L p.1 p.2) (comp p) →
          J6LorentzDualityNaturality (L p.1 p.2) (comp_p p)) ∧
        (J6LorentzDualityNaturality (L p.1 p.2) (comp_bar p) →
          J6LorentzDualityNaturality (L p.1 p.2) (comp_bar_p p))) ∧
      (∀ p (i : Fin n), (R_p p).UY i = (R p).UY (π i) ∧ (R_bar_p p).UY i = (R_bar p).UY (π i)) ∧
      (∀ p (i j : Fin n),
        opCompPhaseMap (conjOpTuple (R_bar_p p)) (conjCalibratedAffineHom (J_aff_bar_p p)) i j =
          opCompPhaseMap (conjOpTuple (R_bar p)) (conjCalibratedAffineHom (J_aff_bar p)) (π i) (π j) ∧
        opCompPhaseMap (conjOpTuple (R_p p)) (conjCalibratedAffineHom (J_aff_p p)) i j =
          opCompPhaseMap (conjOpTuple (R p)) (conjCalibratedAffineHom (J_aff p)) (π i) (π j)) ∧
      (∀ Ω'' : Set (H1PassiveParameterV1 k),
        IsRootedOpRealFamilyChartV1Projective F f₁ Ω'' ρ_base n₀ ref refBar chartSwap chartSwapBar
          R R_bar h_to h_to_bar h_from J_aff_orig J_aff_orig_bar J_aff J_aff_bar
          U_tgt U_tgt_bar U_sq U_sq_bar U_ov JOp JOp_bar TOp ZOp ZOp_bar jMod jMod_bar comp
          V_mod V_mod_bar V_mid V_mid_bar V_sq q0 rZ rTh phi_st straight iso isoInv isoInv_bar
          τ_J τ_J_bar →
        IsRootedOpRealFamilyChartV1Projective F f₁ Ω'' ρ_base n ref_p refBar_p chartSwap_p chartSwapBar_p
          R_p R_bar_p h_to_p h_to_bar_p h_from_p J_aff_orig J_aff_orig_bar J_aff_p J_aff_bar_p
          U_tgt_p U_tgt_bar_p U_sq_p U_sq_bar_p U_ov_p JOp_p JOp_bar_p TOp_p ZOp_p ZOp_bar_p
          jMod_p jMod_bar_p comp_p V_mod_p V_mod_bar_p V_mid_p V_mid_bar_p V_sq_p q0_p rZ rTh
          phi_st_p straight_p iso_p isoInv_p isoInv_bar_p τ_J_p τ_J_bar_p) ∧
      (∀ Ω'' : Set (H1PassiveParameterV1 k),
        IsRootedOpRealFamilyChartV1Projective F f₁ Ω'' ρ_bar n₀ refBar ref
          chartSwapBar chartSwap R_bar R h_to_bar h_to h_from_bar J_aff_orig_bar J_aff_orig
          J_aff_bar J_aff U_tgt_bar U_tgt U_sq_bar U_sq U_ov_bar JOp_bar JOp TOp_bar
          ZOp_bar ZOp jMod_bar jMod comp_bar V_mod_bar V_mod V_mid_bar V_mid V_sq_bar
          q0_bar rZ_bar rTh_bar phi_st_bar straight_bar iso_bar isoInv_bar isoInv
          τ_J_bar τ_J →
        IsRootedOpRealFamilyChartV1Projective F f₁ Ω'' ρ_bar n refBar_p ref_p
          chartSwapBar_p chartSwap_p R_bar_p R_p h_to_bar_p h_to_p h_from_bar_p J_aff_orig_bar
          J_aff_orig J_aff_bar_p J_aff_p U_tgt_bar_p U_tgt_p U_sq_bar_p U_sq_p U_ov_bar_p
          JOp_bar_p JOp_p TOp_bar_p ZOp_bar_p ZOp_p jMod_bar_p jMod_p comp_bar_p
          V_mod_bar_p V_mod_p V_mid_bar_p V_mid_p V_sq_bar_p q0_bar_p rZ_bar rTh_bar
          phi_st_bar_p straight_bar_p iso_bar_p isoInv_bar_p isoInv_p τ_J_bar_p τ_J_p) ∧
      ((refBar = ref ∧ chartSwapBar = chartSwap ∧ R_bar = R ∧ h_to_bar = h_to ∧
        h_from_bar = h_from ∧ J_aff_bar = J_aff ∧ U_tgt_bar = U_tgt ∧ U_sq_bar = U_sq ∧
        U_ov_bar = U_ov ∧ JOp_bar = JOp ∧ TOp_bar = TOp ∧ ZOp_bar = ZOp ∧ jMod_bar = jMod ∧
        comp_bar = comp ∧ V_mod_bar = V_mod ∧ V_mid_bar = V_mid ∧ V_sq_bar = V_sq ∧
        q0_bar = q0 ∧ phi_st_bar = phi_st ∧ straight_bar = straight ∧ iso_bar = iso ∧
        isoInv_bar = isoInv ∧ τ_J_bar = τ_J) →
       (refBar_p = ref_p ∧ chartSwapBar_p = chartSwap_p ∧ R_bar_p = R_p ∧ h_to_bar_p = h_to_p ∧
        h_from_bar_p = h_from_p ∧ J_aff_bar_p = J_aff_p ∧ U_tgt_bar_p = U_tgt_p ∧
        U_sq_bar_p = U_sq_p ∧ U_ov_bar_p = U_ov_p ∧ JOp_bar_p = JOp_p ∧ TOp_bar_p = TOp_p ∧
        ZOp_bar_p = ZOp_p ∧ jMod_bar_p = jMod_p ∧ comp_bar_p = comp_p ∧ V_mod_bar_p = V_mod_p ∧
        V_mid_bar_p = V_mid_p ∧ V_sq_bar_p = V_sq_p ∧ q0_bar_p = q0_p ∧
        phi_st_bar_p = phi_st_p ∧ straight_bar_p = straight_p ∧ iso_bar_p = iso_p ∧
        isoInv_bar_p = isoInv_p ∧ τ_J_bar_p = τ_J_p))

end ProjectiveTwistorEinsteinGerms.Cards

end
