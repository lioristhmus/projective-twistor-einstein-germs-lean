module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.2b1: Local Paired Darboux Coordinates, Mutual Inversion, and 4-Tube Contact Quantization Around Any Sky Point
(`T_h_4c2d_lorentz_family_local_paired_darboux_quant_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`, `C_*`,
or `S_*` imports; single public proposition; `set_option autoImplicit false`; zero division by `Λ`;
zero legacy V2/order-0 predicates) providing the local paired Darboux-coordinate and 4-tube
quantization engine for S3 Helper S3.2b:

Given a paired calibrated-affine real family `(J_aff_orig, J_aff_orig_bar)` on `(Ω_m, Ωbar_m)`,
a sky point `Q 0 ab1 ab2 z` in chart `i` at `p₀` mapped to `conjAtlasPt (Q 0 ab1' ab2' z')` in
chart `j` at `p₀bar`, constructs a paired parameter neighborhood `(Ω_loc, Ω_loc_bar)`, positive
radii `(r_big, r_big_bar)`, jointly holomorphic Darboux maps `(Φ, c)` and `(Φ_bar, c_bar)`
representing BOTH `J_aff_orig.f` AND `J_rev_orig.fInv` (via `AtlasMapsTo` and the Identity Theorem
along the moving sky point), mutually inverse on `(ball y_s r_big, ball u_s r_big_bar)`, together
with 4-tube nested sheaf-local contact quantizations `(kQ, kInv)` and `(kQ_bar, kInv_bar)`
preserving `f4FamilyIsAnalytic` on every open subchart `Ω''`. In the self-conjugate fixed-point
case (`p₀bar = p₀`, `J_aff_orig_bar = J_aff_orig`, `(ab1', ab2', z') = (ab1, ab2, z)`, `i = j`),
the bar data equals the unbarred data definitionally.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.2b1: local paired Darboux coordinates, Identity-Theorem mutual inversion,
`J_rev_orig.fInv` matching, `UOp` conic tube containment, and 4-tube family sheaf-local contact
quantization around any paired sky point `(ab1, ab2, z) ↔ (ab1', ab2', z')`. -/
def T_h_4c2d_lorentz_family_local_paired_darboux_quant_v1_projective_v1 : Prop :=
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (Ω_m : Set (H1PassiveParameterV1 k)) (ρ_base : ℝ)
    (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
    (p₀ : H1PassiveParameterV1 k)
    (ab1 ab2 : Bool) (z : ℂ × ℂ) (ab1' ab2' : Bool) (z' : ℂ × ℂ) (i j : ι),
    let Ωbar_m : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_m
    let p₀bar : H1PassiveParameterV1 k := h4ConjParamV1 p₀
    let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι :=
      fun p => opToCalibratedAffine (O p.1 p.2)
    let CfBar : H1PassiveParameterV1 k → CalibratedAffineTuple ι :=
      fun p => conjCalibratedAffineTuple (Cf (h4ConjParamV1 p))
    Ω_m ⊆ F.param → Ωbar_m ⊆ F.param →
    p₀ ∈ Ω_m → (p₀, (0 : MPt)) ∈ F.base.pointCore →
    (p₀bar, (0 : MPt)) ∈ F.base.pointCore →
    IsPairedCalibratedAffineRealFamilyV1 O Ω_m ρ_base J_aff_orig J_aff_orig_bar →
    IsPairedCalibratedAffineRealFamilyV1 O Ωbar_m ρ_base J_aff_orig_bar J_aff_orig →
    AtlasInChart (O p₀.1 p₀.2).OY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z) i →
    AtlasInChart (O p₀bar.1 p₀bar.2).OY ((O p₀bar.1 p₀bar.2).Q 0 ab1' ab2' z') j →
    AtlasMapsTo (Cf p₀).O (Cf p₀).phi (CfBar p₀).O (CfBar p₀).phi
      (J_aff_orig p₀).Vsrc (J_aff_orig p₀).f
      ((O p₀.1 p₀.2).Q 0 ab1 ab2 z)
      (conjAtlasPt ((O p₀bar.1 p₀bar.2).Q 0 ab1' ab2' z')) →
    AtlasMapsTo (Cf p₀bar).O (Cf p₀bar).phi (CfBar p₀bar).O (CfBar p₀bar).phi
      (J_aff_orig_bar p₀bar).Vsrc (J_aff_orig_bar p₀bar).f
      ((O p₀bar.1 p₀bar.2).Q 0 ab1' ab2' z')
      (conjAtlasPt ((O p₀.1 p₀.2).Q 0 ab1 ab2 z)) →
    let y_s : P9Pt := atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z) i
    let u_s : P9Pt := atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 ab1' ab2' z') j
    ∃ (Ω_loc : Set (H1PassiveParameterV1 k)) (r_big r_big_bar : ℝ)
      (Φ Φ_bar : H1PassiveParameterV1 k → P9Pt → P9Pt)
      (c c_bar : H1PassiveParameterV1 k → P9Pt → ℂ)
      (U_src_q U_tgt_q U_rev_q U_inv_q U_src_q_bar U_tgt_q_bar U_rev_q_bar U_inv_q_bar : Set F1PhasePt)
      (kQ kInv kQ_bar kInv_bar : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
      let Ω_loc_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_loc
      let Φ_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
        fun p => f1ContactSymplect (Φ p) (c p)
      let ΦInv_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
        fun p => f1ContactSymplect (fun w => conjVec (Φ_bar (h4ConjParamV1 p) (conjVec w)))
          (fun w => (c p (conjVec (Φ_bar (h4ConjParamV1 p) (conjVec w))))⁻¹)
      let Φ_bar_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
        fun pbar => f1ContactSymplect (Φ_bar pbar) (c_bar pbar)
      let ΦInv_bar_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
        fun pbar => f1ContactSymplect (fun w => conjVec (Φ (h4ConjParamV1 pbar) (conjVec w)))
          (fun w => (c_bar pbar (conjVec (Φ (h4ConjParamV1 pbar) (conjVec w))))⁻¹)
      IsOpen Ω_loc ∧ p₀ ∈ Ω_loc ∧ Ω_loc ⊆ Ω_m ∧
      (p₀bar = p₀ → Ω_loc_bar = Ω_loc) ∧
      (p₀bar = p₀ → J_aff_orig_bar = J_aff_orig →
        ab1' = ab1 → ab2' = ab2 → z' = z → i = j →
        r_big_bar = r_big ∧ Φ_bar = Φ ∧ c_bar = c ∧
        U_src_q_bar = U_src_q ∧ U_tgt_q_bar = U_tgt_q ∧
        U_rev_q_bar = U_rev_q ∧ U_inv_q_bar = U_inv_q ∧
        kQ_bar = kQ ∧ kInv_bar = kInv) ∧
      0 < r_big ∧ 0 < r_big_bar ∧
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => Φ p.1 p.2)
        (Ω_loc ×ˢ Metric.ball y_s r_big) ∧
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => Φ_bar p.1 p.2)
        (Ω_loc_bar ×ˢ Metric.ball u_s r_big_bar) ∧
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => c p.1 p.2)
        (Ω_loc ×ˢ Metric.ball y_s r_big) ∧
      AnalyticOnNhd ℂ (fun p : H1PassiveParameterV1 k × P9Pt => c_bar p.1 p.2)
        (Ω_loc_bar ×ˢ Metric.ball u_s r_big_bar) ∧
      Φ p₀ y_s = conjVec u_s ∧ Φ_bar p₀bar u_s = conjVec y_s ∧
      (∀ p ∈ Ω_loc,
        let pbar := h4ConjParamV1 p
        let J_rev_orig := conjCalibratedAffineHom (J_aff_orig_bar pbar)
        Metric.ball y_s r_big ⊆ (O p.1 p.2).UY i ∧
        h2ConicTube (p9ToH2Pt y_s) r_big ⊆ (O p.1 p.2).UOp i ∧
        (∀ y ∈ Metric.ball y_s r_big,
          AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi
            (J_aff_orig p).Vsrc (J_aff_orig p).f (i, y) (j, Φ p y) ∧
          AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi
            J_rev_orig.Vtgt J_rev_orig.fInv (i, y) (j, Φ p y) ∧
          c p y ≠ 0 ∧
          (∀ v : P9Pt, p81ContactForm (Φ p y) (fderiv ℂ (Φ p) y v) = c p y * p81ContactForm y v) ∧
          conjVec (Φ_bar pbar (conjVec (Φ p y))) = y ∧
          star (c_bar pbar (conjVec (Φ p y))) * c p y = 1)) ∧
      (∀ pbar ∈ Ω_loc_bar,
        let p := h4ConjParamV1 pbar
        let J_rev_orig_bar := conjCalibratedAffineHom (J_aff_orig p)
        Metric.ball u_s r_big_bar ⊆ (O pbar.1 pbar.2).UY j ∧
        h2ConicTube (p9ToH2Pt u_s) r_big_bar ⊆ (O pbar.1 pbar.2).UOp j ∧
        (∀ u ∈ Metric.ball u_s r_big_bar,
          AtlasMapsTo (Cf pbar).O (Cf pbar).phi (CfBar pbar).O (CfBar pbar).phi
            (J_aff_orig_bar pbar).Vsrc (J_aff_orig_bar pbar).f (j, u) (i, Φ_bar pbar u) ∧
          AtlasMapsTo (Cf pbar).O (Cf pbar).phi (CfBar pbar).O (CfBar pbar).phi
            J_rev_orig_bar.Vtgt J_rev_orig_bar.fInv (j, u) (i, Φ_bar pbar u) ∧
          c_bar pbar u ≠ 0 ∧
          (∀ v : P9Pt, p81ContactForm (Φ_bar pbar u) (fderiv ℂ (Φ_bar pbar) u v) =
            c_bar pbar u * p81ContactForm u v) ∧
          conjVec (Φ p (conjVec (Φ_bar pbar u))) = u ∧
          star (c p (conjVec (Φ_bar pbar u))) * c_bar pbar u = 1)) ∧
      IsOpen U_src_q ∧ f1IsConic U_src_q ∧ U_src_q ⊆ f1ConicSector ∧
      IsOpen U_tgt_q ∧ f1IsConic U_tgt_q ∧ U_tgt_q ⊆ f1ConicSector ∧
      IsOpen U_rev_q ∧ f1IsConic U_rev_q ∧ U_rev_q ⊆ U_src_q ∧
      IsOpen U_inv_q ∧ f1IsConic U_inv_q ∧ U_inv_q ⊆ U_tgt_q ∧
      h2ConicTube (p9ToH2Pt y_s) r_big ⊆ U_inv_q ∧
      h2ConicTube (p9ToH2Pt (conjVec u_s)) r_big_bar ⊆ U_rev_q ∧
      IsOpen U_src_q_bar ∧ f1IsConic U_src_q_bar ∧ U_src_q_bar ⊆ f1ConicSector ∧
      IsOpen U_tgt_q_bar ∧ f1IsConic U_tgt_q_bar ∧ U_tgt_q_bar ⊆ f1ConicSector ∧
      IsOpen U_rev_q_bar ∧ f1IsConic U_rev_q_bar ∧ U_rev_q_bar ⊆ U_src_q_bar ∧
      IsOpen U_inv_q_bar ∧ f1IsConic U_inv_q_bar ∧ U_inv_q_bar ⊆ U_tgt_q_bar ∧
      h2ConicTube (p9ToH2Pt u_s) r_big_bar ⊆ U_inv_q_bar ∧
      h2ConicTube (p9ToH2Pt (conjVec y_s)) r_big ⊆ U_rev_q_bar ∧
      (∀ p ∈ Ω_loc,
        Set.MapsTo (Φ_sym p) U_tgt_q U_src_q ∧ Set.MapsTo (ΦInv_sym p) U_rev_q U_tgt_q ∧
        Set.MapsTo (Φ_sym p) U_inv_q U_rev_q ∧
        (∀ q ∈ U_tgt_q, ΦInv_sym p (Φ_sym p q) = q) ∧
        (∀ w ∈ U_rev_q, Φ_sym p (ΦInv_sym p w) = w) ∧
        f1IsSheafLocalOpMap U_src_q U_tgt_q (kQ p) (Φ_sym p) ∧
        f1IsSheafLocalOpMap U_tgt_q U_rev_q (kInv p) (ΦInv_sym p) ∧
        (∀ V_src V_tgt V_rev : Set F1PhasePt,
          IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src_q →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q → V_rev ⊆ V_src →
          Set.MapsTo (Φ_sym p) V_tgt V_src → Set.MapsTo (ΦInv_sym p) V_rev V_tgt →
          ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (kInv p (kQ p P)) P) ∧
        (∀ V_tgt V_rev V_inv : Set F1PhasePt,
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q →
          IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ U_inv_q → V_inv ⊆ V_tgt →
          Set.MapsTo (ΦInv_sym p) V_rev V_tgt → Set.MapsTo (Φ_sym p) V_inv V_rev →
          ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (kQ p (kInv p P)) P)) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt)
        (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_loc →
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src_q →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q →
        (∀ p ∈ Ω'', Set.MapsTo (Φ_sym p) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω'' V_src P →
        f4FamilyIsAnalytic m Ω'' V_tgt (fun p => kQ p (P p))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt)
        (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_loc →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q →
        (∀ p ∈ Ω'', Set.MapsTo (ΦInv_sym p) V_rev V_tgt) →
        f4FamilyIsAnalytic m Ω'' V_tgt P →
        f4FamilyIsAnalytic m Ω'' V_rev (fun p => kInv p (P p))) ∧
      (∀ pbar ∈ Ω_loc_bar,
        Set.MapsTo (Φ_bar_sym pbar) U_tgt_q_bar U_src_q_bar ∧
        Set.MapsTo (ΦInv_bar_sym pbar) U_rev_q_bar U_tgt_q_bar ∧
        Set.MapsTo (Φ_bar_sym pbar) U_inv_q_bar U_rev_q_bar ∧
        (∀ q ∈ U_tgt_q_bar, ΦInv_bar_sym pbar (Φ_bar_sym pbar q) = q) ∧
        (∀ w ∈ U_rev_q_bar, Φ_bar_sym pbar (ΦInv_bar_sym pbar w) = w) ∧
        f1IsSheafLocalOpMap U_src_q_bar U_tgt_q_bar (kQ_bar pbar) (Φ_bar_sym pbar) ∧
        f1IsSheafLocalOpMap U_tgt_q_bar U_rev_q_bar (kInv_bar pbar) (ΦInv_bar_sym pbar) ∧
        (∀ V_src V_tgt V_rev : Set F1PhasePt,
          IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src_q_bar →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q_bar →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q_bar → V_rev ⊆ V_src →
          Set.MapsTo (Φ_bar_sym pbar) V_tgt V_src → Set.MapsTo (ΦInv_bar_sym pbar) V_rev V_tgt →
          ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (kInv_bar pbar (kQ_bar pbar P)) P) ∧
        (∀ V_tgt V_rev V_inv : Set F1PhasePt,
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q_bar →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q_bar →
          IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ U_inv_q_bar → V_inv ⊆ V_tgt →
          Set.MapsTo (ΦInv_bar_sym pbar) V_rev V_tgt → Set.MapsTo (Φ_bar_sym pbar) V_inv V_rev →
          ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (kQ_bar pbar (kInv_bar pbar P)) P)) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt)
        (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_loc_bar →
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src_q_bar →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q_bar →
        (∀ pbar ∈ Ω'', Set.MapsTo (Φ_bar_sym pbar) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω'' V_src P →
        f4FamilyIsAnalytic m Ω'' V_tgt (fun pbar => kQ_bar pbar (P pbar))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt)
        (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_loc_bar →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q_bar →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q_bar →
        (∀ pbar ∈ Ω'', Set.MapsTo (ΦInv_bar_sym pbar) V_rev V_tgt) →
        f4FamilyIsAnalytic m Ω'' V_tgt P →
        f4FamilyIsAnalytic m Ω'' V_rev (fun pbar => kInv_bar pbar (P pbar)))

end ProjectiveTwistorEinsteinGerms.Cards

end
