module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3b2b1a2: Local Paired Darboux Ladder, Straightenings, & Dual Raw Intertwiners
(`T_h_4c2d_lorentz_family_local_paired_raw_cell_central_b2_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`):

First half of `T_h_4c2d_lorentz_family_local_paired_straight_cell_central_b2_v1`: given root-core points
`((p₀, 0), q_t) ∈ rootCore c_t` and `((p₀bar, 0), q_s_raw) ∈ rootCore c_s` with paired contact
incidence, constructs an open neighborhood `Ω_raw ∋ p₀` carrying:
1. The 5-level contact radius ladder `(r_0, r_tgt, r_ov, r_pre_sq)` and barred counterparts;
2. Local paired contact Darboux maps `(Φ, c)` and `(Φ_bar, c_bar)` with 4-tube quantizations;
3. Jointly holomorphic straightenings `(phi_st, phiInv_st, straight, straightInv)` and barred
   counterparts with universal subchart `f4FamilyIsAnalytic` preservation;
4. Dual-direction raw standard intertwiners `(χ, χInv, lam, J, A, AInv)` on `Ω_raw` and
   `(χ_bar, χInv_bar, lam_bar, J_bar, A_bar, AInv_bar)` on `Ω_raw_bar`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3b2b1a2: local paired Darboux ladder, jointly holomorphic straightenings, and
dual-direction raw standard intertwiners on a common open parameter neighborhood `Ω_raw ∋ p₀`. -/
def T_h_4c2d_lorentz_family_local_paired_raw_cell_central_b2_v1_projective_v1 : Prop :=
  let swapM : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
  let swapConjPhase : F1PhasePt → F1PhasePt :=
    fun q => (![star (q.1 0), star (q.1 2), star (q.1 1)],
              ![star (q.2 0), star (q.2 2), star (q.2 1)])
  let conjAng : H3ModQ → H3ModQ := fun q => ![star (q 1), star (q 0)]
  ∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (Ω_m : Set (H1PassiveParameterV1 k)) (ρ_base : ℝ)
    (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
    (p₀ : H1PassiveParameterV1 k) (c_t c_s : α) (q_t q_s_raw : H3ModQ)
    (r_cap r_cap_bar : ℝ),
    let Ωbar_m : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_m
    let p₀bar : H1PassiveParameterV1 k := h4ConjParamV1 p₀
    let i : ι := F.base.rootAtlas.index c_t
    let j : ι := F.base.rootAtlas.index c_s
    let σ_t : Bool × Bool := (O p₀.1 p₀.2).modPatch i
    let σ_s : Bool × Bool := (O p₀bar.1 p₀bar.2).modPatch j
    let y_s : P9Pt := atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 σ_t.1 σ_t.2 (q_t 0, q_t 1)) i
    let u_s : P9Pt := atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 σ_s.1 σ_s.2 (q_s_raw 0, q_s_raw 1)) j
    let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι := fun p => opToCalibratedAffine (O p.1 p.2)
    let CfBar : H1PassiveParameterV1 k → CalibratedAffineTuple ι := fun p => conjCalibratedAffineTuple (Cf (h4ConjParamV1 p))
    Ω_m ⊆ F.param → Ωbar_m ⊆ F.param →
    p₀ ∈ Ω_m → (p₀, (0 : MPt)) ∈ F.base.pointCore → (p₀bar, (0 : MPt)) ∈ F.base.pointCore →
    IsPairedCalibratedAffineRealFamilyV1 O Ω_m ρ_base J_aff_orig J_aff_orig_bar →
    IsPairedCalibratedAffineRealFamilyV1 O Ωbar_m ρ_base J_aff_orig_bar J_aff_orig →
    (∀ p : H1PassiveParameterV1 k, p = p₀ ∨ p = h4ConjParamV1 p₀ →
        ∀ (i₁ i₂ : ι) (y₁ y₂ : P9Pt),
        (∃ (b c : Bool) (w : ℂ × ℂ),
          AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY (i₁, y₁) ((O p.1 p.2).Q 0 b c w)) →
        (∃ (b c : Bool) (w : ℂ × ℂ),
          AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY (i₂, y₂) ((O p.1 p.2).Q 0 b c w)) →
        (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
        (∀ m, ps m ∈ Ω_m ∪ Ωbar_m ∧ s m ∈ (O (ps m).1 (ps m).2).OY i₁ i₂) ∧
        Filter.Tendsto ps Filter.atTop (nhds p) ∧
        Filter.Tendsto s Filter.atTop (nhds y₁) ∧
        Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i₁ i₂ (s m)) Filter.atTop (nhds y₂)) →
      y₁ ∈ (O p.1 p.2).OY i₁ i₂ ∧ (O p.1 p.2).phiY i₁ i₂ y₁ = y₂) →
    ((p₀, (0 : MPt)), q_t) ∈ F.base.rootCore c_t →
    ((p₀bar, (0 : MPt)), q_s_raw) ∈ F.base.rootCore c_s →
    0 < r_cap → 0 < r_cap_bar →
    AtlasMapsTo (Cf p₀).O (Cf p₀).phi (CfBar p₀).O (CfBar p₀).phi (J_aff_orig p₀).Vsrc (J_aff_orig p₀).f
      ((O p₀.1 p₀.2).Q 0 σ_t.1 σ_t.2 (q_t 0, q_t 1))
      (conjAtlasPt ((O p₀bar.1 p₀bar.2).Q 0 σ_s.1 σ_s.2 (q_s_raw 0, q_s_raw 1))) →
    AtlasMapsTo (Cf p₀bar).O (Cf p₀bar).phi (CfBar p₀bar).O (CfBar p₀bar).phi (J_aff_orig_bar p₀bar).Vsrc (J_aff_orig_bar p₀bar).f
      ((O p₀bar.1 p₀bar.2).Q 0 σ_s.1 σ_s.2 (q_s_raw 0, q_s_raw 1))
      (conjAtlasPt ((O p₀.1 p₀.2).Q 0 σ_t.1 σ_t.2 (q_t 0, q_t 1))) →
    ∃ (Ω_raw : Set (H1PassiveParameterV1 k))
      (r_0 r_tgt r_ov r_pre_sq r_0_bar r_tgt_bar r_ov_bar r_pre_sq_bar : ℝ)
      (Φ Φ_bar : H1PassiveParameterV1 k → P9Pt → P9Pt)
      (c c_bar : H1PassiveParameterV1 k → P9Pt → ℂ)
      (U_src_q U_tgt_q U_rev_q U_inv_q U_src_q_bar U_tgt_q_bar U_rev_q_bar U_inv_q_bar : Set F1PhasePt)
      (kQ kInv kQ_bar kInv_bar : H1PassiveParameterV1 k → F1ZSym → F1ZSym)
      (rV_st rZ_st rTh_st rV_st_bar rZ_st_bar rTh_st_bar : ℝ)
      (U_st_rev U_st_rev_bar : Set F1PhasePt)
      (phi_st phiInv_st phi_st_bar phiInv_st_bar : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt)
      (straight straightInv straight_bar straightInv_bar : H1PassiveParameterV1 k → F1ZSym → F1ZSym)
      (V_t1 V_s1 V_s2 V_t2 : Set H3ModQ)
      (rZ_t1 rTh_t1 rZ_s1 rTh_s1 rZ_s2 rTh_s2 rZ_t2 rTh_t2 : ℝ)
      (χ χInv χ_bar χInv_bar : H1PassiveParameterV1 k → H3ModQ → H3ModQ)
      (lam J lam_bar J_bar : H1PassiveParameterV1 k → H3ModQ → ℂ)
      (A AInv A_bar AInv_bar : H1PassiveParameterV1 k → OpModSec → OpModSec),
      let Ω_raw_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_raw
      let Φ_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p => f1ContactSymplect (Φ p) (c p)
      let ΦInv_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p =>
        f1ContactSymplect (fun w => conjVec (Φ_bar (h4ConjParamV1 p) (conjVec w)))
          (fun w => (c p (conjVec (Φ_bar (h4ConjParamV1 p) (conjVec w))))⁻¹)
      let Φ_bar_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun pbar => f1ContactSymplect (Φ_bar pbar) (c_bar pbar)
      let ΦInv_bar_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun pbar =>
        f1ContactSymplect (fun w => conjVec (Φ (h4ConjParamV1 pbar) (conjVec w)))
          (fun w => (c_bar pbar (conjVec (Φ (h4ConjParamV1 pbar) (conjVec w))))⁻¹)
      let Φ_std : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
        fun p pt => swapConjPhase (phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (Φ_sym p (phi_st p pt))))
      let Φ_stdInv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
        fun p z => phiInv_st p (ΦInv_sym p (g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p) (swapConjPhase z))))
      let ψ_std : H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
        fun p S => straight p (kQ p (f1ZConj (straightInv_bar (h4ConjParamV1 p) (h4LinearBaseOp swapM (f1ZConj S)))))
      let ψ_stdInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
        fun p T => h4LinearBaseOp swapM (f1ZConj (straight_bar (h4ConjParamV1 p) (f1ZConj (kInv p (straightInv p T)))))
      let Φ_std_bar : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
        fun pbar pt => swapConjPhase (phiInv_st (h4ConjParamV1 pbar) (g5ConjPhasePt (Φ_bar_sym pbar (phi_st_bar pbar pt))))
      let Φ_stdInv_bar : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
        fun pbar z => phiInv_st_bar pbar (ΦInv_bar_sym pbar (g5ConjPhasePt (phi_st (h4ConjParamV1 pbar) (swapConjPhase z))))
      let ψ_std_bar : H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
        fun pbar S => straight_bar pbar (kQ_bar pbar (f1ZConj (straightInv (h4ConjParamV1 pbar) (h4LinearBaseOp swapM (f1ZConj S)))))
      let ψ_stdInv_bar : H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
        fun pbar T => h4LinearBaseOp swapM (f1ZConj (straight (h4ConjParamV1 pbar) (f1ZConj (kInv_bar pbar (straightInv_bar pbar T)))))
      -- (1) Open neighborhood, radii, constancy, & pre-sq bounds
      (IsOpen Ω_raw ∧ p₀ ∈ Ω_raw ∧ Ω_raw ⊆ Ω_m ∧
       (∀ p ∈ Ω_raw, (p, (0 : MPt)) ∈ F.base.rootAtlas.X c_t ∧ (O p.1 p.2).modPatch i = σ_t) ∧
       (∀ pbar ∈ Ω_raw_bar, (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X c_s ∧ (O pbar.1 pbar.2).modPatch j = σ_s) ∧
       (0 < r_pre_sq ∧ r_pre_sq < r_ov / 2 / 2 ∧ 0 < r_ov ∧ r_ov < r_tgt ∧ r_tgt < r_0 ∧ r_0 ≤ r_cap) ∧
       (0 < r_pre_sq_bar ∧ r_pre_sq_bar < r_ov_bar / 2 / 2 ∧ 0 < r_ov_bar ∧ r_ov_bar < r_tgt_bar ∧ r_tgt_bar < r_0_bar ∧ r_0_bar ≤ r_cap_bar) ∧
       Φ p₀ y_s = conjVec u_s ∧ Φ_bar p₀bar u_s = conjVec y_s ∧
       AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => c q.1 q.2) (Ω_raw ×ˢ Metric.ball y_s r_0) ∧
       AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => c_bar q.1 q.2) (Ω_raw_bar ×ˢ Metric.ball u_s r_0_bar) ∧
       (∀ p ∈ Ω_raw, ∀ y ∈ Metric.closedBall y_s r_pre_sq, conjVec (Φ p y) ∈ Metric.ball u_s (r_ov_bar / 2 / 2)) ∧
       (∀ pbar ∈ Ω_raw_bar, ∀ u ∈ Metric.closedBall u_s r_pre_sq_bar, conjVec (Φ_bar pbar u) ∈ Metric.ball y_s (r_ov / 2 / 2)) ∧
       (0 < rV_st ∧ Metric.ball q_t rV_st ⊆ F.base.rootAtlas.V c_t ∧ 0 < rZ_st ∧ 0 < rTh_st) ∧
       (0 < rV_st_bar ∧ Metric.ball q_s_raw rV_st_bar ⊆ F.base.rootAtlas.V c_s ∧ 0 < rZ_st_bar ∧ 0 < rTh_st_bar)) ∧
      -- (2) Unbarred Darboux maps & 4-tube quantization on `Ω_raw`
      (AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Φ q.1 q.2) (Ω_raw ×ˢ Metric.ball y_s r_0) ∧
      (∀ p ∈ Ω_raw,
        let pbar := h4ConjParamV1 p; let J_rev_orig := conjCalibratedAffineHom (J_aff_orig_bar pbar)
        Metric.ball y_s r_0 ⊆ (O p.1 p.2).UY i ∧ h2ConicTube (p9ToH2Pt y_s) r_0 ⊆ (O p.1 p.2).UOp i ∧
        (∀ y ∈ Metric.closedBall y_s r_tgt, conjVec (Φ p y) ∈ Metric.ball u_s r_0_bar) ∧
        (∀ y ∈ Metric.closedBall y_s r_ov, conjVec (Φ p y) ∈ Metric.ball u_s r_tgt_bar) ∧
        (∀ y ∈ Metric.ball y_s r_0,
          AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi (J_aff_orig p).Vsrc (J_aff_orig p).f (i, y) (j, Φ p y) ∧
          AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi J_rev_orig.Vtgt J_rev_orig.fInv (i, y) (j, Φ p y) ∧
          c p y ≠ 0 ∧ (∀ v : P9Pt, p81ContactForm (Φ p y) (fderiv ℂ (Φ p) y v) = c p y * p81ContactForm y v) ∧
          conjVec (Φ_bar pbar (conjVec (Φ p y))) = y ∧ star (c_bar pbar (conjVec (Φ p y))) * c p y = 1)) ∧
      IsOpen U_src_q ∧ f1IsConic U_src_q ∧ U_src_q ⊆ f1ConicSector ∧
      IsOpen U_tgt_q ∧ f1IsConic U_tgt_q ∧ U_tgt_q ⊆ f1ConicSector ∧
      IsOpen U_rev_q ∧ f1IsConic U_rev_q ∧ U_rev_q ⊆ U_src_q ∧
      IsOpen U_inv_q ∧ f1IsConic U_inv_q ∧ U_inv_q ⊆ U_tgt_q ∧
      h2ConicTube (p9ToH2Pt y_s) r_0 ⊆ U_inv_q ∧ h2ConicTube (p9ToH2Pt (conjVec u_s)) r_0_bar ⊆ U_rev_q ∧
      (∀ p ∈ Ω_raw,
        Set.MapsTo (Φ_sym p) U_tgt_q U_src_q ∧ Set.MapsTo (ΦInv_sym p) U_rev_q U_tgt_q ∧
        Set.MapsTo (Φ_sym p) U_inv_q U_rev_q ∧
        (∀ q ∈ U_tgt_q, ΦInv_sym p (Φ_sym p q) = q) ∧ (∀ w ∈ U_rev_q, Φ_sym p (ΦInv_sym p w) = w) ∧
        f1IsSheafLocalOpMap U_src_q U_tgt_q (kQ p) (Φ_sym p) ∧ f1IsSheafLocalOpMap U_tgt_q U_rev_q (kInv p) (ΦInv_sym p) ∧
        (∀ V_src V_tgt V_rev : Set F1PhasePt, IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src_q →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q → IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q → V_rev ⊆ V_src →
          Set.MapsTo (Φ_sym p) V_tgt V_src → Set.MapsTo (ΦInv_sym p) V_rev V_tgt →
          ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (kInv p (kQ p P)) P) ∧
        (∀ V_tgt V_rev V_inv : Set F1PhasePt, IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q → IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ U_inv_q → V_inv ⊆ V_tgt →
          Set.MapsTo (ΦInv_sym p) V_rev V_tgt → Set.MapsTo (Φ_sym p) V_inv V_rev →
          ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (kQ p (kInv p P)) P)) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_raw → IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src_q →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q → (∀ p ∈ Ω'', Set.MapsTo (Φ_sym p) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω'' V_src P → f4FamilyIsAnalytic m Ω'' V_tgt (fun p => kQ p (P p))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_raw → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q → (∀ p ∈ Ω'', Set.MapsTo (ΦInv_sym p) V_rev V_tgt) →
        f4FamilyIsAnalytic m Ω'' V_tgt P → f4FamilyIsAnalytic m Ω'' V_rev (fun p => kInv p (P p)))) ∧
      -- (3) Barred Darboux maps & 4-tube quantization on `Ω_raw_bar`
      (AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Φ_bar q.1 q.2) (Ω_raw_bar ×ˢ Metric.ball u_s r_0_bar) ∧
      (∀ pbar ∈ Ω_raw_bar,
        let p := h4ConjParamV1 pbar; let J_rev_orig_bar := conjCalibratedAffineHom (J_aff_orig p)
        Metric.ball u_s r_0_bar ⊆ (O pbar.1 pbar.2).UY j ∧ h2ConicTube (p9ToH2Pt u_s) r_0_bar ⊆ (O pbar.1 pbar.2).UOp j ∧
        (∀ u ∈ Metric.closedBall u_s r_tgt_bar, conjVec (Φ_bar pbar u) ∈ Metric.ball y_s r_0) ∧
        (∀ u ∈ Metric.closedBall u_s r_ov_bar, conjVec (Φ_bar pbar u) ∈ Metric.ball y_s r_tgt) ∧
        (∀ u ∈ Metric.ball u_s r_0_bar,
          AtlasMapsTo (Cf pbar).O (Cf pbar).phi (CfBar pbar).O (CfBar pbar).phi (J_aff_orig_bar pbar).Vsrc (J_aff_orig_bar pbar).f (j, u) (i, Φ_bar pbar u) ∧
          AtlasMapsTo (Cf pbar).O (Cf pbar).phi (CfBar pbar).O (CfBar pbar).phi J_rev_orig_bar.Vtgt J_rev_orig_bar.fInv (j, u) (i, Φ_bar pbar u) ∧
          c_bar pbar u ≠ 0 ∧ (∀ w : P9Pt, p81ContactForm (Φ_bar pbar u) (fderiv ℂ (Φ_bar pbar) u w) = c_bar pbar u * p81ContactForm u w) ∧
          conjVec (Φ p (conjVec (Φ_bar pbar u))) = u ∧ star (c p (conjVec (Φ_bar pbar u))) * c_bar pbar u = 1)) ∧
      IsOpen U_src_q_bar ∧ f1IsConic U_src_q_bar ∧ U_src_q_bar ⊆ f1ConicSector ∧
      IsOpen U_tgt_q_bar ∧ f1IsConic U_tgt_q_bar ∧ U_tgt_q_bar ⊆ f1ConicSector ∧
      IsOpen U_rev_q_bar ∧ f1IsConic U_rev_q_bar ∧ U_rev_q_bar ⊆ U_src_q_bar ∧
      IsOpen U_inv_q_bar ∧ f1IsConic U_inv_q_bar ∧ U_inv_q_bar ⊆ U_tgt_q_bar ∧
      h2ConicTube (p9ToH2Pt u_s) r_0_bar ⊆ U_inv_q_bar ∧ h2ConicTube (p9ToH2Pt (conjVec y_s)) r_0 ⊆ U_rev_q_bar ∧
      (∀ pbar ∈ Ω_raw_bar,
        Set.MapsTo (Φ_bar_sym pbar) U_tgt_q_bar U_src_q_bar ∧ Set.MapsTo (ΦInv_bar_sym pbar) U_rev_q_bar U_tgt_q_bar ∧
        Set.MapsTo (Φ_bar_sym pbar) U_inv_q_bar U_rev_q_bar ∧
        (∀ q ∈ U_tgt_q_bar, ΦInv_bar_sym pbar (Φ_bar_sym pbar q) = q) ∧ (∀ w ∈ U_rev_q_bar, Φ_bar_sym pbar (ΦInv_bar_sym pbar w) = w) ∧
        f1IsSheafLocalOpMap U_src_q_bar U_tgt_q_bar (kQ_bar pbar) (Φ_bar_sym pbar) ∧ f1IsSheafLocalOpMap U_tgt_q_bar U_rev_q_bar (kInv_bar pbar) (ΦInv_bar_sym pbar) ∧
        (∀ V_src V_tgt V_rev : Set F1PhasePt, IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src_q_bar →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q_bar → IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q_bar → V_rev ⊆ V_src →
          Set.MapsTo (Φ_bar_sym pbar) V_tgt V_src → Set.MapsTo (ΦInv_bar_sym pbar) V_rev V_tgt →
          ∀ m P, f1ZIsAnalytic m V_src P → f1ZEqOn V_rev (kInv_bar pbar (kQ_bar pbar P)) P) ∧
        (∀ V_tgt V_rev V_inv : Set F1PhasePt, IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q_bar →
          IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q_bar → IsOpen V_inv → f1IsConic V_inv → V_inv ⊆ U_inv_q_bar → V_inv ⊆ V_tgt →
          Set.MapsTo (ΦInv_bar_sym pbar) V_rev V_tgt → Set.MapsTo (Φ_bar_sym pbar) V_inv V_rev →
          ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (kQ_bar pbar (kInv_bar pbar P)) P)) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_raw_bar → IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src_q_bar →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q_bar → (∀ pbar ∈ Ω'', Set.MapsTo (Φ_bar_sym pbar) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω'' V_src P → f4FamilyIsAnalytic m Ω'' V_tgt (fun pbar => kQ_bar pbar (P pbar))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_raw_bar → IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q_bar →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q_bar → (∀ pbar ∈ Ω'', Set.MapsTo (ΦInv_bar_sym pbar) V_rev V_tgt) →
        f4FamilyIsAnalytic m Ω'' V_tgt P → f4FamilyIsAnalytic m Ω'' V_rev (fun pbar => kInv_bar pbar (P pbar)))) ∧
      -- (4) Unbarred & barred straightenings + universal subchart preservation on `Ω_raw` / `Ω_raw_bar`
      (IsOpen U_st_rev ∧ f1IsConic U_st_rev ∧ U_st_rev ⊆ h2ConicTube (p9ToH2Pt y_s) r_tgt ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phi_st x.1 x.2) (Ω_raw ×ˢ h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phiInv_st x.1 x.2) (Ω_raw ×ˢ U_st_rev) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_raw → IsOpen V_src → f1IsConic V_src → V_src ⊆ U_st_rev →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st →
        (∀ p ∈ Ω'', Set.MapsTo (phi_st p) V_tgt V_src) → f4FamilyIsAnalytic m Ω'' V_src P →
        f4FamilyIsAnalytic m Ω'' V_tgt (fun p => straight p (P p))) ∧
      (∀ p ∈ Ω_raw,
        let T_mod := h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st
        let U_st_p := U_st_rev ∩ phiInv_st p ⁻¹' T_mod
        Set.MapsTo (phi_st p) T_mod U_st_rev ∧
        (∀ pt ∈ T_mod, phiInv_st p (phi_st p pt) = pt) ∧ (∀ z ∈ U_st_rev, phi_st p (phiInv_st p z) = z) ∧
        (∀ pt ∈ T_mod, ∀ c' : ℂ, c' ≠ 0 → phi_st p (pt.1, c' • pt.2) = ((phi_st p pt).1, c' • (phi_st p pt).2)) ∧
        (∀ z ∈ U_st_rev, ∀ c' : ℂ, c' ≠ 0 → phiInv_st p (z.1, c' • z.2) = ((phiInv_st p z).1, c' • (phiInv_st p z).2)) ∧
        (∀ pt ∈ T_mod, ∀ v : F1PhasePt, ∑ a : Fin 3, (phi_st p pt).2 a * (fderiv ℂ (phi_st p) pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a) ∧
        (∀ pt ∈ T_mod ∩ h3Lambda0Set, let q2 : ℂ × ℂ := (h3BaseQ pt 0, h3BaseQ pt 1); ∃ t' : ℂ, t' ≠ 0 ∧
          phi_st p pt = f1ContactToPhase (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch i).1 ((O p.1 p.2).modPatch i).2 q2) i) t') ∧
        f1IsSheafLocalOpMap ((O p.1 p.2).UOp i) T_mod (straight p) (phi_st p) ∧
        f1IsSheafLocalOpMap T_mod U_st_p (straightInv p) (phiInv_st p) ∧
        (∀ V1 : Set F1PhasePt, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_st_p → ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (straightInv p (straight p P)) P) ∧
        (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ T_mod → ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight p (straightInv p Q)) Q)) ∧
      IsOpen U_st_rev_bar ∧ f1IsConic U_st_rev_bar ∧ U_st_rev_bar ⊆ h2ConicTube (p9ToH2Pt u_s) r_tgt_bar ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phi_st_bar x.1 x.2) (Ω_raw_bar ×ˢ h3Tube (Metric.ball q_s_raw rV_st_bar) rZ_st_bar rTh_st_bar) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phiInv_st_bar x.1 x.2) (Ω_raw_bar ×ˢ U_st_rev_bar) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_raw_bar → IsOpen V_src → f1IsConic V_src → V_src ⊆ U_st_rev_bar →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h3Tube (Metric.ball q_s_raw rV_st_bar) rZ_st_bar rTh_st_bar →
        (∀ pbar ∈ Ω'', Set.MapsTo (phi_st_bar pbar) V_tgt V_src) → f4FamilyIsAnalytic m Ω'' V_src P →
        f4FamilyIsAnalytic m Ω'' V_tgt (fun pbar => straight_bar pbar (P pbar))) ∧
      (∀ pbar ∈ Ω_raw_bar,
        let T_mod := h3Tube (Metric.ball q_s_raw rV_st_bar) rZ_st_bar rTh_st_bar
        let U_st_p := U_st_rev_bar ∩ phiInv_st_bar pbar ⁻¹' T_mod
        Set.MapsTo (phi_st_bar pbar) T_mod U_st_rev_bar ∧
        (∀ pt ∈ T_mod, phiInv_st_bar pbar (phi_st_bar pbar pt) = pt) ∧ (∀ z ∈ U_st_rev_bar, phi_st_bar pbar (phiInv_st_bar pbar z) = z) ∧
        (∀ pt ∈ T_mod, ∀ c' : ℂ, c' ≠ 0 → phi_st_bar pbar (pt.1, c' • pt.2) = ((phi_st_bar pbar pt).1, c' • (phi_st_bar pbar pt).2)) ∧
        (∀ z ∈ U_st_rev_bar, ∀ c' : ℂ, c' ≠ 0 → phiInv_st_bar pbar (z.1, c' • z.2) = ((phiInv_st_bar pbar z).1, c' • (phiInv_st_bar pbar z).2)) ∧
        (∀ pt ∈ T_mod, ∀ v : F1PhasePt, ∑ a : Fin 3, (phi_st_bar pbar pt).2 a * (fderiv ℂ (phi_st_bar pbar) pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a) ∧
        (∀ pt ∈ T_mod ∩ h3Lambda0Set, let q2 : ℂ × ℂ := (h3BaseQ pt 0, h3BaseQ pt 1); ∃ t' : ℂ, t' ≠ 0 ∧
          phi_st_bar pbar pt = f1ContactToPhase (atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 ((O pbar.1 pbar.2).modPatch j).1 ((O pbar.1 pbar.2).modPatch j).2 q2) j) t') ∧
        f1IsSheafLocalOpMap ((O pbar.1 pbar.2).UOp j) T_mod (straight_bar pbar) (phi_st_bar pbar) ∧
        f1IsSheafLocalOpMap T_mod U_st_p (straightInv_bar pbar) (phiInv_st_bar pbar) ∧
        (∀ V1 : Set F1PhasePt, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_st_p → ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (straightInv_bar pbar (straight_bar pbar P)) P) ∧
        (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ T_mod → ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight_bar pbar (straightInv_bar pbar Q)) Q))) ∧
      -- (5) Direction-1 raw intertwiner on `Ω_raw`
      (IsOpen V_t1 ∧ q_t ∈ V_t1 ∧ IsOpen V_s1 ∧ conjAng q_s_raw ∈ V_s1 ∧
      0 < rZ_t1 ∧ rZ_t1 ≤ rZ_st ∧ 0 < rTh_t1 ∧ rTh_t1 ≤ rTh_st ∧
      0 < rZ_s1 ∧ rZ_s1 ≤ rZ_st_bar ∧ 0 < rTh_s1 ∧ rTh_s1 ≤ rTh_st_bar ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_std x.1 x.2) (Ω_raw ×ˢ h3Tube V_t1 rZ_t1 rTh_t1) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_stdInv x.1 x.2) (Ω_raw ×ˢ h3Tube V_s1 rZ_s1 rTh_s1) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χ x.1 x.2) (Ω_raw ×ˢ V_t1) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χInv x.1 x.2) (Ω_raw ×ˢ V_s1) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => J x.1 x.2) (Ω_raw ×ˢ V_t1) ∧
      h4JointModuleFamilyV1 Ω_raw V_t1 0 (fun p => A p opModGen0) ∧
      (∀ p ∈ Ω_raw,
        (∀ q ∈ V_t1, χ p q ∈ V_s1 ∧ χInv p (χ p q) = q ∧ lam p q ≠ 0 ∧ J p q ≠ 0 ∧
          (J p q) ^ 2 = (fderiv ℂ (fun w => χ p w 0) q ![1, 0] * fderiv ℂ (fun w => χ p w 1) q ![0, 1] -
            fderiv ℂ (fun w => χ p w 0) q ![0, 1] * fderiv ℂ (fun w => χ p w 1) q ![1, 0]) ∧
          ∀ t : ℂ, t ≠ 0 → Φ_std p (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ p q 0, χ p q 1], ![lam p q * t, 0, 0])) ∧
        Set.MapsTo (Φ_std p) (h3Tube V_t1 rZ_t1 rTh_t1) (h3Tube V_s1 rZ_s1 rTh_s1) ∧
        (∀ pt ∈ h3Tube V_t1 rZ_t1 rTh_t1, Φ_stdInv p (Φ_std p pt) = pt) ∧
        (∀ pt ∈ h3Tube V_t1 rZ_t1 rTh_t1, ∀ c' : ℂ, c' ≠ 0 → Φ_std p (pt.1, c' • pt.2) = ((Φ_std p pt).1, c' • (Φ_std p pt).2)) ∧
        (∀ z ∈ h3Tube V_s1 rZ_s1 rTh_s1, Φ_std p (Φ_stdInv p z) = z) ∧
        (∀ pt ∈ h1SymbolCone V_t1, opModPrincipal 0 (A p opModGen0) pt.1 pt.2 = J p ![pt.1.1, pt.1.2]) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ), IsOpen V1 → V1 ⊆ V_s1 → IsOpen V2 → V2 ⊆ V_t1 →
          0 < rZ1 → rZ1 ≤ rZ_s1 → 0 < rTh1 → rTh1 ≤ rTh_s1 → 0 < rZ2 → rZ2 ≤ rZ_t1 → 0 < rTh2 → rTh2 ≤ rTh_t1 →
          Set.MapsTo (χ p) V2 V1 → Set.MapsTo (Φ_std p) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
          h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2) h4GermStdModAct h4GermStdModAct (ψ_std p) (A p)) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ), IsOpen V1 → V1 ⊆ V_s1 → IsOpen V2 → V2 ⊆ V_t1 →
          0 < rZ1 → rZ1 ≤ rZ_s1 → 0 < rTh1 → rTh1 ≤ rTh_s1 → 0 < rZ2 → rZ2 ≤ rZ_t1 → 0 < rTh2 → rTh2 ≤ rTh_t1 →
          Set.MapsTo (χInv p) V1 V2 → Set.MapsTo (Φ_stdInv p) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
          h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1) h4GermStdModAct h4GermStdModAct (ψ_stdInv p) (AInv p)) ∧
        (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s1 → IsOpen V2 → V2 ⊆ V_t1 →
          Set.MapsTo (χ p) V2 V1 → Set.MapsTo (χInv p) V1 V2 →
          (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v → opModEqOn (h1SymbolCone V1) (AInv p (A p v)) v) ∧
          (∀ d w, opModIsAnalytic d (h1SymbolCone V2) w → opModEqOn (h1SymbolCone V2) (A p (AInv p w)) w))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V1 V2 : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_raw → IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_s1 rZ_s1 rTh_s1 →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_t1 rZ_t1 rTh_t1 → (∀ p ∈ Ω'', Set.MapsTo (Φ_std p) V2 V1) →
        f4FamilyIsAnalytic m Ω'' V1 P → f4FamilyIsAnalytic m Ω'' V2 (fun p => ψ_std p (P p)))) ∧
      -- (6) Direction-2 raw intertwiner on `Ω_raw_bar`
      (IsOpen V_s2 ∧ q_s_raw ∈ V_s2 ∧ IsOpen V_t2 ∧ conjAng q_t ∈ V_t2 ∧
      0 < rZ_s2 ∧ rZ_s2 ≤ rZ_st_bar ∧ 0 < rTh_s2 ∧ rTh_s2 ≤ rTh_st_bar ∧
      0 < rZ_t2 ∧ rZ_t2 ≤ rZ_st ∧ 0 < rTh_t2 ∧ rTh_t2 ≤ rTh_st ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_std_bar x.1 x.2) (Ω_raw_bar ×ˢ h3Tube V_s2 rZ_s2 rTh_s2) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_stdInv_bar x.1 x.2) (Ω_raw_bar ×ˢ h3Tube V_t2 rZ_t2 rTh_t2) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χ_bar x.1 x.2) (Ω_raw_bar ×ˢ V_s2) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χInv_bar x.1 x.2) (Ω_raw_bar ×ˢ V_t2) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => J_bar x.1 x.2) (Ω_raw_bar ×ˢ V_s2) ∧
      h4JointModuleFamilyV1 Ω_raw_bar V_s2 0 (fun pbar => A_bar pbar opModGen0) ∧
      (∀ pbar ∈ Ω_raw_bar,
        (∀ q ∈ V_s2, χ_bar pbar q ∈ V_t2 ∧ χInv_bar pbar (χ_bar pbar q) = q ∧ lam_bar pbar q ≠ 0 ∧ J_bar pbar q ≠ 0 ∧
          (J_bar pbar q) ^ 2 = (fderiv ℂ (fun w => χ_bar pbar w 0) q ![1, 0] * fderiv ℂ (fun w => χ_bar pbar w 1) q ![0, 1] -
            fderiv ℂ (fun w => χ_bar pbar w 0) q ![0, 1] * fderiv ℂ (fun w => χ_bar pbar w 1) q ![1, 0]) ∧
          ∀ t : ℂ, t ≠ 0 → Φ_std_bar pbar (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ_bar pbar q 0, χ_bar pbar q 1], ![lam_bar pbar q * t, 0, 0])) ∧
        Set.MapsTo (Φ_std_bar pbar) (h3Tube V_s2 rZ_s2 rTh_s2) (h3Tube V_t2 rZ_t2 rTh_t2) ∧
        (∀ pt ∈ h3Tube V_s2 rZ_s2 rTh_s2, Φ_stdInv_bar pbar (Φ_std_bar pbar pt) = pt) ∧
        (∀ pt ∈ h3Tube V_s2 rZ_s2 rTh_s2, ∀ c' : ℂ, c' ≠ 0 → Φ_std_bar pbar (pt.1, c' • pt.2) = ((Φ_std_bar pbar pt).1, c' • (Φ_std_bar pbar pt).2)) ∧
        (∀ z ∈ h3Tube V_t2 rZ_t2 rTh_t2, Φ_std_bar pbar (Φ_stdInv_bar pbar z) = z) ∧
        (∀ pt ∈ h1SymbolCone V_s2, opModPrincipal 0 (A_bar pbar opModGen0) pt.1 pt.2 = J_bar pbar ![pt.1.1, pt.1.2]) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ), IsOpen V1 → V1 ⊆ V_t2 → IsOpen V2 → V2 ⊆ V_s2 →
          0 < rZ1 → rZ1 ≤ rZ_t2 → 0 < rTh1 → rTh1 ≤ rTh_t2 → 0 < rZ2 → rZ2 ≤ rZ_s2 → 0 < rTh2 → rTh2 ≤ rTh_s2 →
          Set.MapsTo (χ_bar pbar) V2 V1 → Set.MapsTo (Φ_std_bar pbar) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
          h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2) h4GermStdModAct h4GermStdModAct (ψ_std_bar pbar) (A_bar pbar)) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ), IsOpen V1 → V1 ⊆ V_t2 → IsOpen V2 → V2 ⊆ V_s2 →
          0 < rZ1 → rZ1 ≤ rZ_t2 → 0 < rTh1 → rTh1 ≤ rTh_t2 → 0 < rZ2 → rZ2 ≤ rZ_s2 → 0 < rTh2 → rTh2 ≤ rTh_s2 →
          Set.MapsTo (χInv_bar pbar) V1 V2 → Set.MapsTo (Φ_stdInv_bar pbar) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
          h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1) h4GermStdModAct h4GermStdModAct (ψ_stdInv_bar pbar) (AInv_bar pbar)) ∧
        (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_t2 → IsOpen V2 → V2 ⊆ V_s2 →
          Set.MapsTo (χ_bar pbar) V2 V1 → Set.MapsTo (χInv_bar pbar) V1 V2 →
          (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v → opModEqOn (h1SymbolCone V1) (AInv_bar pbar (A_bar pbar v)) v) ∧
          (∀ d w, opModIsAnalytic d (h1SymbolCone V2) w → opModEqOn (h1SymbolCone V2) (A_bar pbar (AInv_bar pbar w)) w))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V1 V2 : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_raw_bar → IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_t2 rZ_t2 rTh_t2 →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_s2 rZ_s2 rTh_s2 → (∀ pbar ∈ Ω'', Set.MapsTo (Φ_std_bar pbar) V2 V1) →
        f4FamilyIsAnalytic m Ω'' V1 P → f4FamilyIsAnalytic m Ω'' V2 (fun pbar => ψ_std_bar pbar (P pbar))))

end ProjectiveTwistorEinsteinGerms.Cards

end
