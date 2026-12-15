module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3b2b1a1: Fiberwise Module Straightening `(iso, isoInv)` and
One-Direction Raw Paired Standard Intertwiner (`T_h_4c2d_lorentz_family_one_dir_raw_and_iso_central_b2_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`):

Packages the two per-direction assembly engines used twice (unbarred and barred) in `s3-3b2b1a`:
1. Fiberwise module straightening `(iso, isoInv)` anchored at order-0 principal symbol to
   `F.base.rootAtlas.standard c`, shrunk onto any sub-ball `Metric.ball q₀ rV ⊆ Metric.ball q₀ rV0`;
2. One-direction raw standard-coordinate intertwiner `(V_t', V_s', χ, χInv, lam, J, A, AInv)` via
   `s3-3b2b1a0` (compact sky-ball neighborhood + Schwarz/symplectization) and `s3-3b2a1b`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3b2b1a1: fiberwise root-atlas-anchored module straightening `(iso, isoInv)` and
one-direction raw paired standard-coordinate intertwiner `(χ, χInv, lam, J, A, AInv)`. -/
def T_h_4c2d_lorentz_family_one_dir_raw_and_iso_central_b2_v1_projective_v1 : Prop :=
  let swapM : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![0, 0, 1], ![0, 1, 0]]
  let swapConjPhase : F1PhasePt → F1PhasePt :=
    fun q => (![star (q.1 0), star (q.1 2), star (q.1 1)],
              ![star (q.2 0), star (q.2 2), star (q.2 1)])
  let conjAng : H3ModQ → H3ModQ := fun q => ![star (q 1), star (q 0)]
  -- (1) Fiberwise module straightening `(iso, isoInv)` anchored to `F.base.rootAtlas.standard c`
  (∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (c : α) (Ω_in : Set (H1PassiveParameterV1 k)) (q₀ : H3ModQ)
    (rV0 rZ0 rTh0 rV rZ rTh : ℝ) (U_rev : Set F1PhasePt)
    (phi_st phiInv_st : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt)
    (straight straightInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
    Ω_in ⊆ F.param →
    (∀ p ∈ Ω_in, (p, (0 : MPt)) ∈ F.base.rootAtlas.X c) →
    0 < rV0 → Metric.ball q₀ rV0 ⊆ F.base.rootAtlas.V c → 0 < rZ0 → 0 < rTh0 →
    0 < rV → rV ≤ rV0 → 0 < rZ → rZ ≤ rZ0 → 0 < rTh → rTh ≤ rTh0 →
    IsOpen U_rev → f1IsConic U_rev →
    (∀ p ∈ Ω_in, U_rev ⊆ (O p.1 p.2).UOp (F.base.rootAtlas.index c)) →
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phi_st x.1 x.2)
      (Ω_in ×ˢ h3Tube (Metric.ball q₀ rV0) rZ0 rTh0) →
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phiInv_st x.1 x.2)
      (Ω_in ×ˢ U_rev) →
    (∀ p ∈ Ω_in,
      let T0 := h3Tube (Metric.ball q₀ rV0) rZ0 rTh0
      let U_st_p := U_rev ∩ phiInv_st p ⁻¹' T0
      Set.MapsTo (phi_st p) T0 U_rev ∧
      (∀ pt ∈ T0, phiInv_st p (phi_st p pt) = pt) ∧
      (∀ z ∈ U_rev, phi_st p (phiInv_st p z) = z) ∧
      (∀ pt ∈ T0, ∀ c' : ℂ, c' ≠ 0 → phi_st p (pt.1, c' • pt.2) = ((phi_st p pt).1, c' • (phi_st p pt).2)) ∧
      (∀ z ∈ U_rev, ∀ c' : ℂ, c' ≠ 0 → phiInv_st p (z.1, c' • z.2) = ((phiInv_st p z).1, c' • (phiInv_st p z).2)) ∧
      (∀ pt ∈ T0, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (phi_st p pt).2 a * (fderiv ℂ (phi_st p) pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a) ∧
      (∀ pt ∈ T0 ∩ h3Lambda0Set,
        let q2 : ℂ × ℂ := (h3BaseQ pt 0, h3BaseQ pt 1)
        let i := F.base.rootAtlas.index c
        ∃ t' : ℂ, t' ≠ 0 ∧
          phi_st p pt = f1ContactToPhase
            (atlasCoord (O p.1 p.2).phiY
              ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch i).1 ((O p.1 p.2).modPatch i).2 q2) i) t') ∧
      f1IsSheafLocalOpMap ((O p.1 p.2).UOp (F.base.rootAtlas.index c)) T0 (straight p) (phi_st p) ∧
      f1IsSheafLocalOpMap T0 U_st_p (straightInv p) (phiInv_st p) ∧
      (∀ V1 : Set F1PhasePt, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_st_p →
        ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (straightInv p (straight p P)) P) ∧
      (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ T0 →
        ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight p (straightInv p Q)) Q)) →
    ∃ iso isoInv : H1PassiveParameterV1 k → OpModSec → OpModSec,
      ∀ p ∈ Ω_in,
        H1ChosenStraighteningV1 (O p.1 p.2) 0 (F.base.rootAtlas.index c) (q₀ 0, q₀ 1)
          (Metric.ball q₀ rV) rZ rTh (phi_st p) (straight p) (iso p) (isoInv p) ∧
        (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Metric.ball q₀ rV →
          ∀ v : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') v →
            ∀ pt ∈ h1SymbolCone V',
              opModPrincipal 0 (iso p v) pt.1 pt.2 =
                opModPrincipal 0 (F.base.rootAtlas.standard c (p, (0 : MPt)) v) pt.1 pt.2) ∧
        (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Metric.ball q₀ rV →
          ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') w →
            ∀ pt ∈ h1SymbolCone V',
              opModPrincipal 0 (F.base.rootAtlas.standard c (p, (0 : MPt)) (isoInv p w)) pt.1 pt.2 =
                opModPrincipal 0 w pt.1 pt.2)) ∧
  -- (2) One-direction raw paired standard-coordinate intertwiner
  (∀ {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    (Ω_m Ω_all Ω_in : Set (H1PassiveParameterV1 k)) (ρ_base : ℝ)
    (J_aff_orig J_aff_orig_bar : H1PassiveParameterV1 k → CalibratedAffineHom ι ι)
    (p₀ : H1PassiveParameterV1 k) (c_t c_s : α) (q_t q_s_raw : H3ModQ)
    (r_0 r_ov r_0_bar r_tgt_bar : ℝ)
    (Φ Φ_bar : H1PassiveParameterV1 k → P9Pt → P9Pt)
    (c : H1PassiveParameterV1 k → P9Pt → ℂ)
    (U_src_q U_tgt_q U_rev_q U_inv_q : Set F1PhasePt)
    (kQ kInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym)
    (rV_t rZ_t rTh_t rV_s rZ_s rTh_s : ℝ) (U_t U_s : Set F1PhasePt)
    (phi_st phiInv_st phi_st_bar phiInv_st_bar : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt)
    (straight straightInv straight_bar straightInv_bar : H1PassiveParameterV1 k → F1ZSym → F1ZSym),
    let i := F.base.rootAtlas.index c_t
    let j := F.base.rootAtlas.index c_s
    let p₀bar := h4ConjParamV1 p₀
    let σ_t := (O p₀.1 p₀.2).modPatch i
    let σ_s := (O p₀bar.1 p₀bar.2).modPatch j
    let y_s := atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 σ_t.1 σ_t.2 (q_t 0, q_t 1)) i
    let u_s := atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 σ_s.1 σ_s.2 (q_s_raw 0, q_s_raw 1)) j
    let Φ_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p => f1ContactSymplect (Φ p) (c p)
    let ΦInv_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
      fun p => f1ContactSymplect (fun w => conjVec (Φ_bar (h4ConjParamV1 p) (conjVec w)))
        (fun w => (c p (conjVec (Φ_bar (h4ConjParamV1 p) (conjVec w))))⁻¹)
    let Φ_std : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
      fun p pt => swapConjPhase (phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (Φ_sym p (phi_st p pt))))
    let Φ_stdInv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
      fun p z => phiInv_st p (ΦInv_sym p (g5ConjPhasePt (phi_st_bar (h4ConjParamV1 p) (swapConjPhase z))))
    let ψ_std : H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
      fun p S => straight p (kQ p (f1ZConj (straightInv_bar (h4ConjParamV1 p) (h4LinearBaseOp swapM (f1ZConj S)))))
    let ψ_stdInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
      fun p T => h4LinearBaseOp swapM (f1ZConj (straight_bar (h4ConjParamV1 p) (f1ZConj (kInv p (straightInv p T)))))
    IsOpen Ω_in → p₀ ∈ Ω_in → Ω_in ⊆ Ω_m → Ω_m ⊆ Ω_all →
    h4ConjParamV1 ⁻¹' Ω_m ⊆ Ω_all → IsOpen Ω_all → Ω_all ⊆ F.param →
    (p₀bar, (0 : MPt)) ∈ F.base.pointCore →
    IsPairedCalibratedAffineRealFamilyV1 O Ω_m ρ_base J_aff_orig J_aff_orig_bar →
    (∀ (i₁ i₂ : ι) (y₁ y₂ : P9Pt),
        (∃ (b c : Bool) (w : ℂ × ℂ),
          AtlasSame (O p₀bar.1 p₀bar.2).OY (O p₀bar.1 p₀bar.2).phiY (i₁, y₁) ((O p₀bar.1 p₀bar.2).Q 0 b c w)) →
        (∃ (b c : Bool) (w : ℂ × ℂ),
          AtlasSame (O p₀bar.1 p₀bar.2).OY (O p₀bar.1 p₀bar.2).phiY (i₂, y₂) ((O p₀bar.1 p₀bar.2).Q 0 b c w)) →
        (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
        (∀ m, ps m ∈ Ω_all ∧ s m ∈ (O (ps m).1 (ps m).2).OY i₁ i₂) ∧
        Filter.Tendsto ps Filter.atTop (nhds p₀bar) ∧
        Filter.Tendsto s Filter.atTop (nhds y₁) ∧
        Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i₁ i₂ (s m)) Filter.atTop (nhds y₂)) →
      y₁ ∈ (O p₀bar.1 p₀bar.2).OY i₁ i₂ ∧ (O p₀bar.1 p₀bar.2).phiY i₁ i₂ y₁ = y₂) →
    (∀ p ∈ Ω_in, (p, (0 : MPt)) ∈ F.base.rootAtlas.X c_t ∧ (O p.1 p.2).modPatch i = σ_t) →
    (∀ pbar ∈ h4ConjParamV1 ⁻¹' Ω_in, (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X c_s ∧ (O pbar.1 pbar.2).modPatch j = σ_s) →
    0 < r_ov → r_ov ≤ r_0 → 0 < r_tgt_bar → r_tgt_bar ≤ r_0_bar →
    0 < rV_t → Metric.ball q_t rV_t ⊆ F.base.rootAtlas.V c_t → 0 < rZ_t → 0 < rTh_t →
    0 < rV_s → Metric.ball q_s_raw rV_s ⊆ F.base.rootAtlas.V c_s → 0 < rZ_s → 0 < rTh_s →
    IsOpen U_t → f1IsConic U_t → U_t ⊆ f1ConicSector →
    IsOpen U_s → f1IsConic U_s → U_s ⊆ f1ConicSector →
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => Φ x.1 x.2) (Ω_in ×ˢ Metric.ball y_s r_0) →
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => Φ_bar x.1 x.2)
      ((h4ConjParamV1 ⁻¹' Ω_in) ×ˢ Metric.ball u_s r_0_bar) →
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => c x.1 x.2) (Ω_in ×ˢ Metric.ball y_s r_0) →
    Φ p₀ y_s = conjVec u_s →
    (∀ p ∈ Ω_in,
      (∀ y ∈ Metric.ball y_s r_ov, conjVec (Φ p y) ∈ Metric.ball u_s r_tgt_bar) ∧
      (∀ u ∈ Metric.ball u_s r_tgt_bar, conjVec (Φ_bar (h4ConjParamV1 p) u) ∈ Metric.ball y_s r_0) ∧
      (∀ y ∈ Metric.ball y_s r_0,
        AtlasMapsTo (opToCalibratedAffine (O p.1 p.2)).O (opToCalibratedAffine (O p.1 p.2)).phi
          (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2))).O
          (conjCalibratedAffineTuple (opToCalibratedAffine (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2))).phi
          (J_aff_orig p).Vsrc (J_aff_orig p).f (i, y) (j, Φ p y) ∧
        c p y ≠ 0 ∧
        (∀ v : P9Pt, p81ContactForm (Φ p y) (fderiv ℂ (Φ p) y v) = c p y * p81ContactForm y v) ∧
        conjVec (Φ_bar (h4ConjParamV1 p) (conjVec (Φ p y))) = y) ∧
      (∀ u ∈ Metric.ball u_s r_0_bar, conjVec (Φ p (conjVec (Φ_bar (h4ConjParamV1 p) u))) = u)) →
    (h2ConicTube (p9ToH2Pt y_s) r_0 ⊆ U_inv_q ∧ U_inv_q ⊆ U_tgt_q ∧
      h2ConicTube (p9ToH2Pt (conjVec u_s)) r_0_bar ⊆ U_rev_q ∧ U_rev_q ⊆ U_src_q) →
    (∀ p ∈ Ω_in,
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
        ∀ m P, f1ZIsAnalytic m V_tgt P → f1ZEqOn V_inv (kQ p (kInv p P)) P)) →
    (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ)
        (P : H1PassiveParameterV1 k → F1ZSym),
      IsOpen Ω'' → Ω'' ⊆ Ω_in → IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src_q →
      IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q →
      (∀ p ∈ Ω'', Set.MapsTo (Φ_sym p) V_tgt V_src) →
      f4FamilyIsAnalytic m Ω'' V_src P → f4FamilyIsAnalytic m Ω'' V_tgt (fun p => kQ p (P p))) →
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phi_st x.1 x.2)
      (Ω_in ×ˢ h3Tube (Metric.ball q_t rV_t) rZ_t rTh_t) →
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phiInv_st x.1 x.2) (Ω_in ×ˢ U_t) →
    (∀ p ∈ Ω_in,
      let Tt := h3Tube (Metric.ball q_t rV_t) rZ_t rTh_t
      Set.MapsTo (phi_st p) Tt U_t ∧
      (∀ pt ∈ Tt, phiInv_st p (phi_st p pt) = pt) ∧
      (∀ z ∈ U_t, phi_st p (phiInv_st p z) = z) ∧
      (∀ pt ∈ Tt, ∀ c' : ℂ, c' ≠ 0 → phi_st p (pt.1, c' • pt.2) = ((phi_st p pt).1, c' • (phi_st p pt).2)) ∧
      (∀ z ∈ U_t, ∀ c' : ℂ, c' ≠ 0 → phiInv_st p (z.1, c' • z.2) = ((phiInv_st p z).1, c' • (phiInv_st p z).2)) ∧
      (∀ pt ∈ Tt, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (phi_st p pt).2 a * (fderiv ℂ (phi_st p) pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a) ∧
      (∀ pt ∈ Tt ∩ h3Lambda0Set,
        let q2 : ℂ × ℂ := (h3BaseQ pt 0, h3BaseQ pt 1)
        ∃ t' : ℂ, t' ≠ 0 ∧ phi_st p pt = f1ContactToPhase
          (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ((O p.1 p.2).modPatch i).1 ((O p.1 p.2).modPatch i).2 q2) i) t') ∧
      f1IsSheafLocalOpMap U_t Tt (straight p) (phi_st p) ∧
      f1IsSheafLocalOpMap Tt (U_t ∩ phiInv_st p ⁻¹' Tt) (straightInv p) (phiInv_st p) ∧
      (∀ V1 : Set F1PhasePt, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_t ∩ phiInv_st p ⁻¹' Tt →
        ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (straightInv p (straight p P)) P) ∧
      (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ Tt →
        ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight p (straightInv p Q)) Q)) →
    (∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω_in (h3Tube (Metric.ball q_t rV_t) rZ_t rTh_t)
      (fun p => straight p (f1ZCoordY l))) →
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phi_st_bar x.1 x.2)
      ((h4ConjParamV1 ⁻¹' Ω_in) ×ˢ h3Tube (Metric.ball q_s_raw rV_s) rZ_s rTh_s) →
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phiInv_st_bar x.1 x.2)
      ((h4ConjParamV1 ⁻¹' Ω_in) ×ˢ U_s) →
    (∀ pbar ∈ h4ConjParamV1 ⁻¹' Ω_in,
      let Ts := h3Tube (Metric.ball q_s_raw rV_s) rZ_s rTh_s
      Set.MapsTo (phi_st_bar pbar) Ts U_s ∧
      (∀ pt ∈ Ts, phiInv_st_bar pbar (phi_st_bar pbar pt) = pt) ∧
      (∀ z ∈ U_s, phi_st_bar pbar (phiInv_st_bar pbar z) = z) ∧
      (∀ pt ∈ Ts, ∀ c' : ℂ, c' ≠ 0 → phi_st_bar pbar (pt.1, c' • pt.2) = ((phi_st_bar pbar pt).1, c' • (phi_st_bar pbar pt).2)) ∧
      (∀ z ∈ U_s, ∀ c' : ℂ, c' ≠ 0 → phiInv_st_bar pbar (z.1, c' • z.2) = ((phiInv_st_bar pbar z).1, c' • (phiInv_st_bar pbar z).2)) ∧
      (∀ pt ∈ Ts, ∀ v : F1PhasePt,
        ∑ a : Fin 3, (phi_st_bar pbar pt).2 a * (fderiv ℂ (phi_st_bar pbar) pt v).1 a = ∑ a : Fin 3, pt.2 a * v.1 a) ∧
      (∀ pt ∈ Ts ∩ h3Lambda0Set,
        let q2 : ℂ × ℂ := (h3BaseQ pt 0, h3BaseQ pt 1)
        ∃ t' : ℂ, t' ≠ 0 ∧ phi_st_bar pbar pt = f1ContactToPhase
          (atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 ((O pbar.1 pbar.2).modPatch j).1 ((O pbar.1 pbar.2).modPatch j).2 q2) j) t') ∧
      f1IsSheafLocalOpMap U_s Ts (straight_bar pbar) (phi_st_bar pbar) ∧
      f1IsSheafLocalOpMap Ts (U_s ∩ phiInv_st_bar pbar ⁻¹' Ts) (straightInv_bar pbar) (phiInv_st_bar pbar) ∧
      (∀ V1 : Set F1PhasePt, IsOpen V1 → f1IsConic V1 → V1 ⊆ U_s ∩ phiInv_st_bar pbar ⁻¹' Ts →
        ∀ m P, f1ZIsAnalytic m V1 P → f1ZEqOn V1 (straightInv_bar pbar (straight_bar pbar P)) P) ∧
      (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ Ts →
        ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight_bar pbar (straightInv_bar pbar Q)) Q)) →
    (∀ l : Fin 3, f4FamilyIsAnalytic 0 (h4ConjParamV1 ⁻¹' Ω_in) (h3Tube (Metric.ball q_s_raw rV_s) rZ_s rTh_s)
      (fun pbar => straight_bar pbar (f1ZCoordY l))) →
    ∃ (Ω' : Set (H1PassiveParameterV1 k)) (V_t' V_s' : Set H3ModQ)
      (rZ_t' rTh_t' rZ_s' rTh_s' : ℝ)
      (χ χInv : H1PassiveParameterV1 k → H3ModQ → H3ModQ)
      (lam J : H1PassiveParameterV1 k → H3ModQ → ℂ)
      (A AInv : H1PassiveParameterV1 k → OpModSec → OpModSec),
      IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ω_in ∧
      IsOpen V_t' ∧ IsPreconnected V_t' ∧ q_t ∈ V_t' ∧ V_t' ⊆ Metric.ball q_t rV_t ∧
      IsOpen V_s' ∧ IsPreconnected V_s' ∧ conjAng q_s_raw ∈ V_s' ∧
      V_s' ⊆ conjAng ⁻¹' Metric.ball q_s_raw rV_s ∧
      0 < rZ_t' ∧ rZ_t' ≤ rZ_t ∧ 0 < rTh_t' ∧ rTh_t' ≤ rTh_t ∧
      0 < rZ_s' ∧ rZ_s' ≤ rZ_s ∧ 0 < rTh_s' ∧ rTh_s' ≤ rTh_s ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_std x.1 x.2) (Ω' ×ˢ h3Tube V_t' rZ_t' rTh_t') ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_stdInv x.1 x.2) (Ω' ×ˢ h3Tube V_s' rZ_s' rTh_s') ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χ x.1 x.2) (Ω' ×ˢ V_t') ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χInv x.1 x.2) (Ω' ×ˢ V_s') ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => lam x.1 x.2) (Ω' ×ˢ V_t') ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => J x.1 x.2) (Ω' ×ˢ V_t') ∧
      (∀ p ∈ Ω', ∀ q ∈ V_t',
        χ p q ∈ V_s' ∧ χInv p (χ p q) = q ∧ lam p q ≠ 0 ∧ J p q ≠ 0 ∧
        (J p q) ^ 2 =
          (fderiv ℂ (fun w => χ p w 0) q ![1, 0] * fderiv ℂ (fun w => χ p w 1) q ![0, 1] -
           fderiv ℂ (fun w => χ p w 0) q ![0, 1] * fderiv ℂ (fun w => χ p w 1) q ![1, 0]) ∧
        ∀ t : ℂ, t ≠ 0 → Φ_std p (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ p q 0, χ p q 1], ![lam p q * t, 0, 0])) ∧
      (∀ p ∈ Ω',
        Set.MapsTo (Φ_std p) (h3Tube V_t' rZ_t' rTh_t') (h3Tube V_s' rZ_s' rTh_s') ∧
        (∀ pt ∈ h3Tube V_t' rZ_t' rTh_t', Φ_stdInv p (Φ_std p pt) = pt) ∧
        (∀ pt ∈ h3Tube V_t' rZ_t' rTh_t', ∀ c' : ℂ, c' ≠ 0 →
          Φ_std p (pt.1, c' • pt.2) = ((Φ_std p pt).1, c' • (Φ_std p pt).2)) ∧
        (∀ z ∈ h3Tube V_s' rZ_s' rTh_s', Φ_std p (Φ_stdInv p z) = z)) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V1 V2 : Set F1PhasePt) (m : ℤ) (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω' → IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_s' rZ_s' rTh_s' →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_t' rZ_t' rTh_t' →
        (∀ p ∈ Ω'', Set.MapsTo (Φ_std p) V2 V1) → f4FamilyIsAnalytic m Ω'' V1 P →
        f4FamilyIsAnalytic m Ω'' V2 (fun p => ψ_std p (P p))) ∧
      (∀ p ∈ Ω',
        (∀ pt ∈ h1SymbolCone V_t', opModPrincipal 0 (A p opModGen0) pt.1 pt.2 = J p ![pt.1.1, pt.1.2]) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
          IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
          0 < rZ1 → rZ1 ≤ rZ_s' → 0 < rTh1 → rTh1 ≤ rTh_s' →
          0 < rZ2 → rZ2 ≤ rZ_t' → 0 < rTh2 → rTh2 ≤ rTh_t' →
          Set.MapsTo (χ p) V2 V1 → Set.MapsTo (Φ_std p) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
          h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2)
            h4GermStdModAct h4GermStdModAct (ψ_std p) (A p)) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
          IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
          0 < rZ1 → rZ1 ≤ rZ_s' → 0 < rTh1 → rTh1 ≤ rTh_s' →
          0 < rZ2 → rZ2 ≤ rZ_t' → 0 < rTh2 → rTh2 ≤ rTh_t' →
          Set.MapsTo (χInv p) V1 V2 → Set.MapsTo (Φ_stdInv p) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
          h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1)
            h4GermStdModAct h4GermStdModAct (ψ_stdInv p) (AInv p)) ∧
        (∀ (V1 V2 : Set H3ModQ), IsOpen V1 → V1 ⊆ V_s' → IsOpen V2 → V2 ⊆ V_t' →
          Set.MapsTo (χ p) V2 V1 → Set.MapsTo (χInv p) V1 V2 →
          (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v → opModEqOn (h1SymbolCone V1) (AInv p (A p v)) v) ∧
          (∀ d w, opModIsAnalytic d (h1SymbolCone V2) w → opModEqOn (h1SymbolCone V2) (A p (AInv p w)) w))) ∧
      h4JointModuleFamilyV1 Ω' V_t' 0 (fun p => A p opModGen0))

end ProjectiveTwistorEinsteinGerms.Cards

end
