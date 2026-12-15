module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1

/-!
# Appendix H.4 Block C2d S3.3b2b1a: Local Paired Darboux Quantization, Jointly Holomorphic
Straightening, 3-Level Nested Angular Balls, and Dual-Direction Raw Standard Intertwiners
(`T_h_4c2d_lorentz_family_local_paired_straight_cell_central_b2_v1`)

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`):

Around any paired root-core sky point `((p₀, 0), q_t) ∈ F.base.rootCore c_t` ↔
`((p₀bar, 0), q_s_raw) ∈ F.base.rootCore c_s` with contact-radius caps `r_cap, r_cap_bar > 0`,
constructs on a paired open parameter neighborhood `(Ω_loc, Ω_loc_bar)`:
1. The 5-level contact radius ladder `r_sq < r_ov2 < r_ov < r_tgt < r_0 ≤ r_cap` (and barred
   counterpart), paired Darboux maps `(Φ, c)` / `(Φ_bar, c_bar)`, and 4-tube sheaf-local contact
   quantizations `(kQ, kInv)` / `(kQ_bar, kInv_bar)` preserving `f4FamilyIsAnalytic`;
2. Jointly holomorphic sky-graph straightenings `(phi_st, phiInv_st, straight, straightInv, iso,
   isoInv)` and `(phi_st_bar, phiInv_st_bar, straight_bar, straightInv_bar, iso_bar, isoInv_bar)`
   anchored at order-0 principal symbol to `F.base.rootAtlas.standard c_t / c_s`;
3. 3-level nested open angular balls `V_sq ⊂ V_mid ⊂ V_mod ⊆ F.base.rootAtlas.V c_t` and
   `V_sq_bar ⊂ V_mid_bar ⊂ V_mod_bar ⊆ F.base.rootAtlas.V c_s` coupled to the contact ladder
   (`phi_st(h3Tube V_mod) ⊆ h2ConicTube y_s r_0`, `phi_st(h3Tube V_sq) ⊆ h2ConicTube y_s r_sq`,
   `O.Q(V_mod) ⊆ ball y_s r_0`, `O.Q(V_sq) ⊆ ball y_s r_sq`, `conj(Φ(O.Q(V_sq))) ⊆ ball u_s r_sq_bar`,
   and exact barred counterparts);
4. Dual-direction raw standard-coordinate intertwiners `(χ, χInv, lam, J, A, AInv)` and
   `(χ_bar, χInv_bar, lam_bar, J_bar, A_bar, AInv_bar)` with acyclic maps
   `V_mid → conj(V_mod_bar)`, `V_sq → conj(V_mid_bar)` (and barred counterparts) ready for
   `s3-3b2a2b1`, `s3-3b2a2b2`, and `s3-3b2a2a`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3b2b1a: local paired Darboux quantization + jointly holomorphic straightening +
3-level nested angular balls + dual-direction raw standard intertwiners around a single paired
root-core sky point. -/
def T_h_4c2d_lorentz_family_local_paired_straight_cell_central_b2_v1_projective_v1 : Prop :=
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
    (p₀ : H1PassiveParameterV1 k)
    (c_t c_s : α) (q_t q_s_raw : H3ModQ) (r_cap r_cap_bar : ℝ),
    let Ωbar_m : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_m
    let p₀bar : H1PassiveParameterV1 k := h4ConjParamV1 p₀
    let i : ι := F.base.rootAtlas.index c_t
    let j : ι := F.base.rootAtlas.index c_s
    let σ_t : Bool × Bool := (O p₀.1 p₀.2).modPatch i
    let σ_s : Bool × Bool := (O p₀bar.1 p₀bar.2).modPatch j
    let Cf : H1PassiveParameterV1 k → CalibratedAffineTuple ι :=
      fun p => opToCalibratedAffine (O p.1 p.2)
    let CfBar : H1PassiveParameterV1 k → CalibratedAffineTuple ι :=
      fun p => conjCalibratedAffineTuple (Cf (h4ConjParamV1 p))
    let y_s : P9Pt := atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 σ_t.1 σ_t.2 (q_t 0, q_t 1)) i
    let u_s : P9Pt := atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 σ_s.1 σ_s.2 (q_s_raw 0, q_s_raw 1)) j
    Ω_m ⊆ F.param → Ωbar_m ⊆ F.param →
    p₀ ∈ Ω_m → (p₀, (0 : MPt)) ∈ F.base.pointCore →
    (p₀bar, (0 : MPt)) ∈ F.base.pointCore →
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
    AtlasMapsTo (Cf p₀).O (Cf p₀).phi (CfBar p₀).O (CfBar p₀).phi
      (J_aff_orig p₀).Vsrc (J_aff_orig p₀).f
      ((O p₀.1 p₀.2).Q 0 σ_t.1 σ_t.2 (q_t 0, q_t 1))
      (conjAtlasPt ((O p₀bar.1 p₀bar.2).Q 0 σ_s.1 σ_s.2 (q_s_raw 0, q_s_raw 1))) →
    AtlasMapsTo (Cf p₀bar).O (Cf p₀bar).phi (CfBar p₀bar).O (CfBar p₀bar).phi
      (J_aff_orig_bar p₀bar).Vsrc (J_aff_orig_bar p₀bar).f
      ((O p₀bar.1 p₀bar.2).Q 0 σ_s.1 σ_s.2 (q_s_raw 0, q_s_raw 1))
      (conjAtlasPt ((O p₀.1 p₀.2).Q 0 σ_t.1 σ_t.2 (q_t 0, q_t 1))) →
    ∃ (W :
      (Set (H1PassiveParameterV1 k) × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) ×
      ((H1PassiveParameterV1 k → P9Pt → P9Pt) × (H1PassiveParameterV1 k → P9Pt → P9Pt) ×
        (H1PassiveParameterV1 k → P9Pt → ℂ) × (H1PassiveParameterV1 k → P9Pt → ℂ) ×
        Set F1PhasePt × Set F1PhasePt × Set F1PhasePt × Set F1PhasePt ×
        Set F1PhasePt × Set F1PhasePt × Set F1PhasePt × Set F1PhasePt ×
        (H1PassiveParameterV1 k → F1ZSym → F1ZSym) × (H1PassiveParameterV1 k → F1ZSym → F1ZSym) ×
        (H1PassiveParameterV1 k → F1ZSym → F1ZSym) × (H1PassiveParameterV1 k → F1ZSym → F1ZSym)) ×
      (ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) ×
      (Set F1PhasePt × Set F1PhasePt ×
        (H1PassiveParameterV1 k → F1PhasePt → F1PhasePt) × (H1PassiveParameterV1 k → F1PhasePt → F1PhasePt) ×
        (H1PassiveParameterV1 k → F1PhasePt → F1PhasePt) × (H1PassiveParameterV1 k → F1PhasePt → F1PhasePt) ×
        (H1PassiveParameterV1 k → F1ZSym → F1ZSym) × (H1PassiveParameterV1 k → F1ZSym → F1ZSym) ×
        (H1PassiveParameterV1 k → F1ZSym → F1ZSym) × (H1PassiveParameterV1 k → F1ZSym → F1ZSym) ×
        (H1PassiveParameterV1 k → OpModSec → OpModSec) × (H1PassiveParameterV1 k → OpModSec → OpModSec) ×
        (H1PassiveParameterV1 k → OpModSec → OpModSec) × (H1PassiveParameterV1 k → OpModSec → OpModSec)) ×
      (Set H3ModQ × Set H3ModQ × Set H3ModQ × Set H3ModQ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) ×
      ((H1PassiveParameterV1 k → H3ModQ → H3ModQ) × (H1PassiveParameterV1 k → H3ModQ → H3ModQ) ×
        (H1PassiveParameterV1 k → H3ModQ → H3ModQ) × (H1PassiveParameterV1 k → H3ModQ → H3ModQ) ×
        (H1PassiveParameterV1 k → H3ModQ → ℂ) × (H1PassiveParameterV1 k → H3ModQ → ℂ) ×
        (H1PassiveParameterV1 k → H3ModQ → ℂ) × (H1PassiveParameterV1 k → H3ModQ → ℂ) ×
        (H1PassiveParameterV1 k → OpModSec → OpModSec) × (H1PassiveParameterV1 k → OpModSec → OpModSec) ×
        (H1PassiveParameterV1 k → OpModSec → OpModSec) × (H1PassiveParameterV1 k → OpModSec → OpModSec))),
      let G1 := W.1; let G2 := W.2.1; let G3 := W.2.2.1; let G4 := W.2.2.2.1; let G5 := W.2.2.2.2.1; let G6 := W.2.2.2.2.2
      let Ω_loc := G1.1; let r_0 := G1.2.1; let r_tgt := G1.2.2.1; let r_ov := G1.2.2.2.1; let r_0_bar := G1.2.2.2.2.1; let r_tgt_bar := G1.2.2.2.2.2.1
      let r_ov_bar := G1.2.2.2.2.2.2
      let Φ := G2.1; let Φ_bar := G2.2.1; let c := G2.2.2.1; let c_bar := G2.2.2.2.1; let U_src_q := G2.2.2.2.2.1; let U_tgt_q := G2.2.2.2.2.2.1
      let U_rev_q := G2.2.2.2.2.2.2.1; let U_inv_q := G2.2.2.2.2.2.2.2.1; let U_src_q_bar := G2.2.2.2.2.2.2.2.2.1; let U_tgt_q_bar := G2.2.2.2.2.2.2.2.2.2.1; let U_rev_q_bar := G2.2.2.2.2.2.2.2.2.2.2.1; let U_inv_q_bar := G2.2.2.2.2.2.2.2.2.2.2.2.1
      let kQ := G2.2.2.2.2.2.2.2.2.2.2.2.2.1; let kInv := G2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let kQ_bar := G2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let kInv_bar := G2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      let r_mod := G3.1; let r_mid := G3.2.1; let r_sq_ang := G3.2.2.1; let r_mod_bar := G3.2.2.2.1; let r_mid_bar := G3.2.2.2.2.1; let r_sq_ang_bar := G3.2.2.2.2.2.1
      let rZ_mod := G3.2.2.2.2.2.2.1; let rTh_mod := G3.2.2.2.2.2.2.2.1; let rZ_mid := G3.2.2.2.2.2.2.2.2.1; let rTh_mid := G3.2.2.2.2.2.2.2.2.2.1; let rZ_sq := G3.2.2.2.2.2.2.2.2.2.2.1; let rTh_sq := G3.2.2.2.2.2.2.2.2.2.2.2.1
      let rZ_mod_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_mod_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rZ_mid_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_mid_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rZ_sq_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_sq_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      let U_st_rev := G4.1; let U_st_rev_bar := G4.2.1; let phi_st := G4.2.2.1; let phiInv_st := G4.2.2.2.1; let phi_st_bar := G4.2.2.2.2.1; let phiInv_st_bar := G4.2.2.2.2.2.1
      let straight := G4.2.2.2.2.2.2.1; let straightInv := G4.2.2.2.2.2.2.2.1; let straight_bar := G4.2.2.2.2.2.2.2.2.1; let straightInv_bar := G4.2.2.2.2.2.2.2.2.2.1; let iso := G4.2.2.2.2.2.2.2.2.2.2.1; let isoInv := G4.2.2.2.2.2.2.2.2.2.2.2.1
      let iso_bar := G4.2.2.2.2.2.2.2.2.2.2.2.2.1; let isoInv_bar := G4.2.2.2.2.2.2.2.2.2.2.2.2.2
      let V_t1 := G5.1; let V_s1 := G5.2.1; let V_s2 := G5.2.2.1; let V_t2 := G5.2.2.2.1; let rZ_t1 := G5.2.2.2.2.1; let rTh_t1 := G5.2.2.2.2.2.1
      let rZ_s1 := G5.2.2.2.2.2.2.1; let rTh_s1 := G5.2.2.2.2.2.2.2.1; let rZ_s2 := G5.2.2.2.2.2.2.2.2.1; let rTh_s2 := G5.2.2.2.2.2.2.2.2.2.1; let rZ_t2 := G5.2.2.2.2.2.2.2.2.2.2.1; let rTh_t2 := G5.2.2.2.2.2.2.2.2.2.2.2
      let χ := G6.1; let χInv := G6.2.1; let χ_bar := G6.2.2.1; let χInv_bar := G6.2.2.2.1; let lam := G6.2.2.2.2.1; let J := G6.2.2.2.2.2.1
      let lam_bar := G6.2.2.2.2.2.2.1; let J_bar := G6.2.2.2.2.2.2.2.1; let A := G6.2.2.2.2.2.2.2.2.1; let AInv := G6.2.2.2.2.2.2.2.2.2.1; let A_bar := G6.2.2.2.2.2.2.2.2.2.2.1; let AInv_bar := G6.2.2.2.2.2.2.2.2.2.2.2
      let Ω_loc_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_loc
      let r_sq : ℝ := r_ov / 2 / 2
      let r_sq_bar : ℝ := r_ov_bar / 2 / 2
      let V_mod : Set H3ModQ := Metric.ball q_t r_mod
      let V_mid : Set H3ModQ := Metric.ball q_t r_mid
      let V_sq : Set H3ModQ := Metric.ball q_t r_sq_ang
      let V_mod_bar : Set H3ModQ := Metric.ball q_s_raw r_mod_bar
      let V_mid_bar : Set H3ModQ := Metric.ball q_s_raw r_mid_bar
      let V_sq_bar : Set H3ModQ := Metric.ball q_s_raw r_sq_ang_bar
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
      -- (1) Paired parameter neighborhood, modPatch constancy, rootAtlas containment, & radius ladders
      (IsOpen Ω_loc ∧ p₀ ∈ Ω_loc ∧ Ω_loc ⊆ Ω_m ∧ (p₀bar = p₀ → Ω_loc_bar = Ω_loc) ∧
      (∀ p ∈ Ω_loc, (p, (0 : MPt)) ∈ F.base.rootAtlas.X c_t ∧ (O p.1 p.2).modPatch i = σ_t) ∧
      (∀ pbar ∈ Ω_loc_bar, (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X c_s ∧ (O pbar.1 pbar.2).modPatch j = σ_s) ∧
      (0 < r_ov ∧ r_ov < r_tgt ∧ r_tgt < r_0 ∧ r_0 ≤ r_cap) ∧
      (0 < r_ov_bar ∧ r_ov_bar < r_tgt_bar ∧ r_tgt_bar < r_0_bar ∧ r_0_bar ≤ r_cap_bar) ∧
      (0 < r_sq_ang ∧ r_sq_ang < r_mid ∧ r_mid < r_mod ∧ V_mod ⊆ F.base.rootAtlas.V c_t) ∧
      (0 < r_sq_ang_bar ∧ r_sq_ang_bar < r_mid_bar ∧ r_mid_bar < r_mod_bar ∧ V_mod_bar ⊆ F.base.rootAtlas.V c_s) ∧
      (0 < rZ_sq ∧ rZ_sq ≤ rZ_mid ∧ rZ_mid ≤ rZ_mod ∧ rZ_mod ≤ rZ_t1 ∧ rZ_mod ≤ rZ_t2) ∧
      (0 < rTh_sq ∧ rTh_sq ≤ rTh_mid ∧ rTh_mid ≤ rTh_mod ∧ rTh_mod ≤ rTh_t1 ∧ rTh_mod ≤ rTh_t2) ∧
      (0 < rZ_sq_bar ∧ rZ_sq_bar ≤ rZ_mid_bar ∧ rZ_mid_bar ≤ rZ_mod_bar ∧ rZ_mod_bar ≤ rZ_s1 ∧ rZ_mod_bar ≤ rZ_s2) ∧
      (0 < rTh_sq_bar ∧ rTh_sq_bar ≤ rTh_mid_bar ∧ rTh_mid_bar ≤ rTh_mod_bar ∧ rTh_mod_bar ≤ rTh_s1 ∧ rTh_mod_bar ≤ rTh_s2)) ∧
      -- (2) Unbarred contact Darboux maps, ladder inclusions, and 4-tube contact quantization
      (AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Φ q.1 q.2) (Ω_loc ×ˢ Metric.ball y_s r_0) ∧
      (∀ p ∈ Ω_loc,
        let pbar := h4ConjParamV1 p
        let J_rev_orig := conjCalibratedAffineHom (J_aff_orig_bar pbar)
        Metric.ball y_s r_0 ⊆ (O p.1 p.2).UY i ∧
        h2ConicTube (p9ToH2Pt y_s) r_0 ⊆ (O p.1 p.2).UOp i ∧
        (∀ y ∈ Metric.closedBall y_s r_tgt, conjVec (Φ p y) ∈ Metric.ball u_s r_0_bar) ∧
        (∀ y ∈ Metric.closedBall y_s r_ov, conjVec (Φ p y) ∈ Metric.ball u_s r_tgt_bar) ∧
        (∀ y ∈ Metric.ball y_s r_0,
          AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi
            (J_aff_orig p).Vsrc (J_aff_orig p).f (i, y) (j, Φ p y) ∧
          AtlasMapsTo (Cf p).O (Cf p).phi (CfBar p).O (CfBar p).phi
            J_rev_orig.Vtgt J_rev_orig.fInv (i, y) (j, Φ p y) ∧
          c p y ≠ 0 ∧
          (∀ v : P9Pt, p81ContactForm (Φ p y) (fderiv ℂ (Φ p) y v) = c p y * p81ContactForm y v) ∧
          conjVec (Φ_bar pbar (conjVec (Φ p y))) = y ∧
          star (c_bar pbar (conjVec (Φ p y))) * c p y = 1)) ∧
      IsOpen U_src_q ∧ f1IsConic U_src_q ∧ U_src_q ⊆ f1ConicSector ∧
      IsOpen U_tgt_q ∧ f1IsConic U_tgt_q ∧ U_tgt_q ⊆ f1ConicSector ∧
      IsOpen U_rev_q ∧ f1IsConic U_rev_q ∧ U_rev_q ⊆ U_src_q ∧
      IsOpen U_inv_q ∧ f1IsConic U_inv_q ∧ U_inv_q ⊆ U_tgt_q ∧
      h2ConicTube (p9ToH2Pt y_s) r_0 ⊆ U_inv_q ∧
      h2ConicTube (p9ToH2Pt (conjVec u_s)) r_0_bar ⊆ U_rev_q ∧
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
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ)
          (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_loc →
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src_q →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q →
        (∀ p ∈ Ω'', Set.MapsTo (Φ_sym p) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω'' V_src P →
        f4FamilyIsAnalytic m Ω'' V_tgt (fun p => kQ p (P p))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt) (m : ℤ)
          (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_loc →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q →
        (∀ p ∈ Ω'', Set.MapsTo (ΦInv_sym p) V_rev V_tgt) →
        f4FamilyIsAnalytic m Ω'' V_tgt P →
        f4FamilyIsAnalytic m Ω'' V_rev (fun p => kInv p (P p)))) ∧
      -- (3) Symmetric barred contact Darboux maps, ladder inclusions, and 4-tube quantization
      (AnalyticOnNhd ℂ (fun q : H1PassiveParameterV1 k × P9Pt => Φ_bar q.1 q.2) (Ω_loc_bar ×ˢ Metric.ball u_s r_0_bar) ∧
      (∀ pbar ∈ Ω_loc_bar,
        let p := h4ConjParamV1 pbar
        let J_rev_orig_bar := conjCalibratedAffineHom (J_aff_orig p)
        Metric.ball u_s r_0_bar ⊆ (O pbar.1 pbar.2).UY j ∧
        h2ConicTube (p9ToH2Pt u_s) r_0_bar ⊆ (O pbar.1 pbar.2).UOp j ∧
        (∀ u ∈ Metric.closedBall u_s r_tgt_bar, conjVec (Φ_bar pbar u) ∈ Metric.ball y_s r_0) ∧
        (∀ u ∈ Metric.closedBall u_s r_ov_bar, conjVec (Φ_bar pbar u) ∈ Metric.ball y_s r_tgt) ∧
        (∀ u ∈ Metric.ball u_s r_0_bar,
          AtlasMapsTo (Cf pbar).O (Cf pbar).phi (CfBar pbar).O (CfBar pbar).phi
            (J_aff_orig_bar pbar).Vsrc (J_aff_orig_bar pbar).f (j, u) (i, Φ_bar pbar u) ∧
          AtlasMapsTo (Cf pbar).O (Cf pbar).phi (CfBar pbar).O (CfBar pbar).phi
            J_rev_orig_bar.Vtgt J_rev_orig_bar.fInv (j, u) (i, Φ_bar pbar u) ∧
          c_bar pbar u ≠ 0 ∧
          (∀ w : P9Pt, p81ContactForm (Φ_bar pbar u) (fderiv ℂ (Φ_bar pbar) u w) = c_bar pbar u * p81ContactForm u w) ∧
          conjVec (Φ p (conjVec (Φ_bar pbar u))) = u ∧
          star (c p (conjVec (Φ_bar pbar u))) * c_bar pbar u = 1)) ∧
      IsOpen U_src_q_bar ∧ f1IsConic U_src_q_bar ∧ U_src_q_bar ⊆ f1ConicSector ∧
      IsOpen U_tgt_q_bar ∧ f1IsConic U_tgt_q_bar ∧ U_tgt_q_bar ⊆ f1ConicSector ∧
      IsOpen U_rev_q_bar ∧ f1IsConic U_rev_q_bar ∧ U_rev_q_bar ⊆ U_src_q_bar ∧
      IsOpen U_inv_q_bar ∧ f1IsConic U_inv_q_bar ∧ U_inv_q_bar ⊆ U_tgt_q_bar ∧
      h2ConicTube (p9ToH2Pt u_s) r_0_bar ⊆ U_inv_q_bar ∧
      h2ConicTube (p9ToH2Pt (conjVec y_s)) r_0 ⊆ U_rev_q_bar ∧
      (∀ pbar ∈ Ω_loc_bar,
        Set.MapsTo (Φ_bar_sym pbar) U_tgt_q_bar U_src_q_bar ∧ Set.MapsTo (ΦInv_bar_sym pbar) U_rev_q_bar U_tgt_q_bar ∧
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
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ)
          (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_loc_bar →
        IsOpen V_src → f1IsConic V_src → V_src ⊆ U_src_q_bar →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q_bar →
        (∀ pbar ∈ Ω'', Set.MapsTo (Φ_bar_sym pbar) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω'' V_src P →
        f4FamilyIsAnalytic m Ω'' V_tgt (fun pbar => kQ_bar pbar (P pbar))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_tgt V_rev : Set F1PhasePt) (m : ℤ)
          (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_loc_bar →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ U_tgt_q_bar →
        IsOpen V_rev → f1IsConic V_rev → V_rev ⊆ U_rev_q_bar →
        (∀ pbar ∈ Ω'', Set.MapsTo (ΦInv_bar_sym pbar) V_rev V_tgt) →
        f4FamilyIsAnalytic m Ω'' V_tgt P →
        f4FamilyIsAnalytic m Ω'' V_rev (fun pbar => kInv_bar pbar (P pbar)))) ∧
      -- (4) Unbarred & barred straightenings anchored to `rootAtlas.standard` + contact-ladder coupling
      (IsOpen U_st_rev ∧ f1IsConic U_st_rev ∧ U_st_rev ⊆ h2ConicTube (p9ToH2Pt y_s) r_tgt ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phi_st x.1 x.2)
        (Ω_loc ×ˢ h3Tube V_mod rZ_mod rTh_mod) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phiInv_st x.1 x.2)
        (Ω_loc ×ˢ U_st_rev) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ)
          (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_loc →
        IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω'', V_src ⊆ (O p.1 p.2).UOp i) →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h3Tube V_mod rZ_mod rTh_mod →
        (∀ p ∈ Ω'', Set.MapsTo (phi_st p) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω'' V_src P →
        f4FamilyIsAnalytic m Ω'' V_tgt (fun p => straight p (P p))) ∧
      (∀ p ∈ Ω_loc,
        H1ChosenStraighteningV1 (O p.1 p.2) 0 i (q_t 0, q_t 1) V_mod rZ_mod rTh_mod
          (phi_st p) (straight p) (iso p) (isoInv p) ∧
        Set.MapsTo (phi_st p) (h3Tube V_mod rZ_mod rTh_mod) U_st_rev ∧
        Set.MapsTo (phi_st p) (h3Tube V_sq rZ_sq rTh_sq) (h2ConicTube (p9ToH2Pt y_s) r_sq) ∧
        (∀ pt ∈ h3Tube V_mod rZ_mod rTh_mod, phiInv_st p (phi_st p pt) = pt) ∧
        (∀ z ∈ U_st_rev, phi_st p (phiInv_st p z) = z) ∧
        (∀ z ∈ U_st_rev, ∀ c' : ℂ, c' ≠ 0 → phiInv_st p (z.1, c' • z.2) = ((phiInv_st p z).1, c' • (phiInv_st p z).2)) ∧
        f1IsSheafLocalOpMap (h3Tube V_mod rZ_mod rTh_mod) (U_st_rev ∩ phiInv_st p ⁻¹' h3Tube V_mod rZ_mod rTh_mod)
          (straightInv p) (phiInv_st p) ∧
        (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_mod rZ_mod rTh_mod →
          ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight p (straightInv p Q)) Q) ∧
        (∀ q ∈ V_mod, AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 σ_t.1 σ_t.2 (q 0, q 1)) i ∧
          atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ_t.1 σ_t.2 (q 0, q 1)) i ∈ Metric.ball y_s r_tgt) ∧
        (∀ q ∈ V_sq,
          atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ_t.1 σ_t.2 (q 0, q 1)) i ∈ Metric.ball y_s r_sq ∧
          conjVec (Φ p (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ_t.1 σ_t.2 (q 0, q 1)) i)) ∈ Metric.ball u_s r_sq_bar) ∧
        (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ V_mod →
          ∀ v : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') v →
            ∀ pt ∈ h1SymbolCone V',
              opModPrincipal 0 (iso p v) pt.1 pt.2 =
                opModPrincipal 0 (F.base.rootAtlas.standard c_t (p, (0 : MPt)) v) pt.1 pt.2) ∧
        (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ V_mod →
          ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') w →
            ∀ pt ∈ h1SymbolCone V',
              opModPrincipal 0 (F.base.rootAtlas.standard c_t (p, (0 : MPt)) (isoInv p w)) pt.1 pt.2 =
                opModPrincipal 0 w pt.1 pt.2)) ∧
      IsOpen U_st_rev_bar ∧ f1IsConic U_st_rev_bar ∧ U_st_rev_bar ⊆ h2ConicTube (p9ToH2Pt u_s) r_tgt_bar ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phi_st_bar x.1 x.2)
        (Ω_loc_bar ×ˢ h3Tube V_mod_bar rZ_mod_bar rTh_mod_bar) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phiInv_st_bar x.1 x.2)
        (Ω_loc_bar ×ˢ U_st_rev_bar) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ)
          (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_loc_bar →
        IsOpen V_src → f1IsConic V_src → (∀ pbar ∈ Ω'', V_src ⊆ (O pbar.1 pbar.2).UOp j) →
        IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h3Tube V_mod_bar rZ_mod_bar rTh_mod_bar →
        (∀ pbar ∈ Ω'', Set.MapsTo (phi_st_bar pbar) V_tgt V_src) →
        f4FamilyIsAnalytic m Ω'' V_src P →
        f4FamilyIsAnalytic m Ω'' V_tgt (fun pbar => straight_bar pbar (P pbar))) ∧
      (∀ pbar ∈ Ω_loc_bar,
        H1ChosenStraighteningV1 (O pbar.1 pbar.2) 0 j (q_s_raw 0, q_s_raw 1) V_mod_bar rZ_mod_bar rTh_mod_bar
          (phi_st_bar pbar) (straight_bar pbar) (iso_bar pbar) (isoInv_bar pbar) ∧
        Set.MapsTo (phi_st_bar pbar) (h3Tube V_mod_bar rZ_mod_bar rTh_mod_bar) U_st_rev_bar ∧
        Set.MapsTo (phi_st_bar pbar) (h3Tube V_sq_bar rZ_sq_bar rTh_sq_bar) (h2ConicTube (p9ToH2Pt u_s) r_sq_bar) ∧
        (∀ pt ∈ h3Tube V_mod_bar rZ_mod_bar rTh_mod_bar, phiInv_st_bar pbar (phi_st_bar pbar pt) = pt) ∧
        (∀ z ∈ U_st_rev_bar, phi_st_bar pbar (phiInv_st_bar pbar z) = z) ∧
        (∀ z ∈ U_st_rev_bar, ∀ c' : ℂ, c' ≠ 0 →
          phiInv_st_bar pbar (z.1, c' • z.2) = ((phiInv_st_bar pbar z).1, c' • (phiInv_st_bar pbar z).2)) ∧
        f1IsSheafLocalOpMap (h3Tube V_mod_bar rZ_mod_bar rTh_mod_bar)
          (U_st_rev_bar ∩ phiInv_st_bar pbar ⁻¹' h3Tube V_mod_bar rZ_mod_bar rTh_mod_bar)
          (straightInv_bar pbar) (phiInv_st_bar pbar) ∧
        (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_mod_bar rZ_mod_bar rTh_mod_bar →
          ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight_bar pbar (straightInv_bar pbar Q)) Q) ∧
        (∀ q ∈ V_mod_bar, AtlasInChart (O pbar.1 pbar.2).OY ((O pbar.1 pbar.2).Q 0 σ_s.1 σ_s.2 (q 0, q 1)) j ∧
          atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 σ_s.1 σ_s.2 (q 0, q 1)) j ∈ Metric.ball u_s r_tgt_bar) ∧
        (∀ q ∈ V_sq_bar,
          atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 σ_s.1 σ_s.2 (q 0, q 1)) j ∈ Metric.ball u_s r_sq_bar ∧
          conjVec (Φ_bar pbar (atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 σ_s.1 σ_s.2 (q 0, q 1)) j)) ∈
            Metric.ball y_s r_sq) ∧
        (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ V_mod_bar →
          ∀ v : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') v →
            ∀ pt ∈ h1SymbolCone V',
              opModPrincipal 0 (iso_bar pbar v) pt.1 pt.2 =
                opModPrincipal 0 (F.base.rootAtlas.standard c_s (pbar, (0 : MPt)) v) pt.1 pt.2) ∧
        (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ V_mod_bar →
          ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') w →
            ∀ pt ∈ h1SymbolCone V',
              opModPrincipal 0 (F.base.rootAtlas.standard c_s (pbar, (0 : MPt)) (isoInv_bar pbar w)) pt.1 pt.2 =
                opModPrincipal 0 w pt.1 pt.2))) ∧
      -- (5) Direction-1 raw standard intertwiner `(A, AInv)` & acyclic `V_mid → conj(V_mod_bar)`, `V_sq → conj(V_mid_bar)`
      (IsOpen V_t1 ∧ V_mod ⊆ V_t1 ∧ IsOpen V_s1 ∧ conjAng ⁻¹' V_mod_bar ⊆ V_s1 ∧
      0 < rZ_t1 ∧ 0 < rTh_t1 ∧ 0 < rZ_s1 ∧ 0 < rTh_s1 ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_std x.1 x.2) (Ω_loc ×ˢ h3Tube V_t1 rZ_t1 rTh_t1) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_stdInv x.1 x.2) (Ω_loc ×ˢ h3Tube V_s1 rZ_s1 rTh_s1) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χ x.1 x.2) (Ω_loc ×ˢ V_t1) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χInv x.1 x.2) (Ω_loc ×ˢ V_s1) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => J x.1 x.2) (Ω_loc ×ˢ V_t1) ∧
      h4JointModuleFamilyV1 Ω_loc V_t1 0 (fun p => A p opModGen0) ∧
      (∀ p ∈ Ω_loc,
        Set.MapsTo (fun pt => Φ_sym p (phi_st p pt)) (h3Tube V_mid rZ_mid rTh_mid) (f1ConjPhaseSet U_st_rev_bar) ∧
        Set.MapsTo (χ p) V_mid (conjAng ⁻¹' V_mod_bar) ∧
        Set.MapsTo (Φ_std p) (h3Tube V_mid rZ_mid rTh_mid) (h3Tube (conjAng ⁻¹' V_mod_bar) rZ_mod_bar rTh_mod_bar) ∧
        Set.MapsTo (χ p) V_sq (conjAng ⁻¹' V_mid_bar) ∧
        Set.MapsTo (Φ_std p) (h3Tube V_sq rZ_sq rTh_sq) (h3Tube (conjAng ⁻¹' V_mid_bar) rZ_mid_bar rTh_mid_bar) ∧
        (∀ q ∈ V_t1,
          χ p q ∈ V_s1 ∧ χInv p (χ p q) = q ∧ lam p q ≠ 0 ∧ J p q ≠ 0 ∧
          (J p q) ^ 2 =
            (fderiv ℂ (fun w => χ p w 0) q ![1, 0] * fderiv ℂ (fun w => χ p w 1) q ![0, 1] -
             fderiv ℂ (fun w => χ p w 0) q ![0, 1] * fderiv ℂ (fun w => χ p w 1) q ![1, 0]) ∧
          ∀ t : ℂ, t ≠ 0 →
            Φ_std p (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ p q 0, χ p q 1], ![lam p q * t, 0, 0])) ∧
        Set.MapsTo (Φ_std p) (h3Tube V_t1 rZ_t1 rTh_t1) (h3Tube V_s1 rZ_s1 rTh_s1) ∧
        (∀ pt ∈ h3Tube V_t1 rZ_t1 rTh_t1, Φ_stdInv p (Φ_std p pt) = pt) ∧
        (∀ pt ∈ h3Tube V_t1 rZ_t1 rTh_t1, ∀ c' : ℂ, c' ≠ 0 →
          Φ_std p (pt.1, c' • pt.2) = ((Φ_std p pt).1, c' • (Φ_std p pt).2)) ∧
        (∀ z ∈ h3Tube V_s1 rZ_s1 rTh_s1, Φ_std p (Φ_stdInv p z) = z) ∧
        (∀ pt ∈ h1SymbolCone V_t1, opModPrincipal 0 (A p opModGen0) pt.1 pt.2 = J p ![pt.1.1, pt.1.2]) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
          IsOpen V1 → V1 ⊆ V_s1 → IsOpen V2 → V2 ⊆ V_t1 →
          0 < rZ1 → rZ1 ≤ rZ_s1 → 0 < rTh1 → rTh1 ≤ rTh_s1 →
          0 < rZ2 → rZ2 ≤ rZ_t1 → 0 < rTh2 → rTh2 ≤ rTh_t1 →
          Set.MapsTo (χ p) V2 V1 →
          Set.MapsTo (Φ_std p) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
          h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2)
            h4GermStdModAct h4GermStdModAct (ψ_std p) (A p)) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
          IsOpen V1 → V1 ⊆ V_s1 → IsOpen V2 → V2 ⊆ V_t1 →
          0 < rZ1 → rZ1 ≤ rZ_s1 → 0 < rTh1 → rTh1 ≤ rTh_s1 →
          0 < rZ2 → rZ2 ≤ rZ_t1 → 0 < rTh2 → rTh2 ≤ rTh_t1 →
          Set.MapsTo (χInv p) V1 V2 →
          Set.MapsTo (Φ_stdInv p) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
          h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1)
            h4GermStdModAct h4GermStdModAct (ψ_stdInv p) (AInv p)) ∧
        (∀ (V1 V2 : Set H3ModQ),
          IsOpen V1 → V1 ⊆ V_s1 → IsOpen V2 → V2 ⊆ V_t1 →
          Set.MapsTo (χ p) V2 V1 → Set.MapsTo (χInv p) V1 V2 →
          (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v → opModEqOn (h1SymbolCone V1) (AInv p (A p v)) v) ∧
          (∀ d w, opModIsAnalytic d (h1SymbolCone V2) w → opModEqOn (h1SymbolCone V2) (A p (AInv p w)) w))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V1 V2 : Set F1PhasePt) (m : ℤ)
          (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_loc →
        IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_s1 rZ_s1 rTh_s1 →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_t1 rZ_t1 rTh_t1 →
        (∀ p ∈ Ω'', Set.MapsTo (Φ_std p) V2 V1) →
        f4FamilyIsAnalytic m Ω'' V1 P →
        f4FamilyIsAnalytic m Ω'' V2 (fun p => ψ_std p (P p)))) ∧
      -- (6) Direction-2 raw standard intertwiner `(A_bar, AInv_bar)` & acyclic barred inclusions
      (IsOpen V_s2 ∧ V_mod_bar ⊆ V_s2 ∧ IsOpen V_t2 ∧ conjAng ⁻¹' V_mod ⊆ V_t2 ∧
      0 < rZ_s2 ∧ 0 < rTh_s2 ∧ 0 < rZ_t2 ∧ 0 < rTh_t2 ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_std_bar x.1 x.2)
        (Ω_loc_bar ×ˢ h3Tube V_s2 rZ_s2 rTh_s2) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_stdInv_bar x.1 x.2)
        (Ω_loc_bar ×ˢ h3Tube V_t2 rZ_t2 rTh_t2) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χ_bar x.1 x.2) (Ω_loc_bar ×ˢ V_s2) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χInv_bar x.1 x.2) (Ω_loc_bar ×ˢ V_t2) ∧
      AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => J_bar x.1 x.2) (Ω_loc_bar ×ˢ V_s2) ∧
      h4JointModuleFamilyV1 Ω_loc_bar V_s2 0 (fun pbar => A_bar pbar opModGen0) ∧
      (∀ pbar ∈ Ω_loc_bar,
        Set.MapsTo (fun pt => Φ_bar_sym pbar (phi_st_bar pbar pt)) (h3Tube V_mid_bar rZ_mid_bar rTh_mid_bar)
          (f1ConjPhaseSet U_st_rev) ∧
        Set.MapsTo (χ_bar pbar) V_mid_bar (conjAng ⁻¹' V_mod) ∧
        Set.MapsTo (Φ_std_bar pbar) (h3Tube V_mid_bar rZ_mid_bar rTh_mid_bar)
          (h3Tube (conjAng ⁻¹' V_mod) rZ_mod rTh_mod) ∧
        Set.MapsTo (χ_bar pbar) V_sq_bar (conjAng ⁻¹' V_mid) ∧
        Set.MapsTo (Φ_std_bar pbar) (h3Tube V_sq_bar rZ_sq_bar rTh_sq_bar)
          (h3Tube (conjAng ⁻¹' V_mid) rZ_mid rTh_mid) ∧
        (∀ q ∈ V_s2,
          χ_bar pbar q ∈ V_t2 ∧ χInv_bar pbar (χ_bar pbar q) = q ∧ lam_bar pbar q ≠ 0 ∧ J_bar pbar q ≠ 0 ∧
          (J_bar pbar q) ^ 2 =
            (fderiv ℂ (fun w => χ_bar pbar w 0) q ![1, 0] * fderiv ℂ (fun w => χ_bar pbar w 1) q ![0, 1] -
             fderiv ℂ (fun w => χ_bar pbar w 0) q ![0, 1] * fderiv ℂ (fun w => χ_bar pbar w 1) q ![1, 0]) ∧
          ∀ t : ℂ, t ≠ 0 →
            Φ_std_bar pbar (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ_bar pbar q 0, χ_bar pbar q 1], ![lam_bar pbar q * t, 0, 0])) ∧
        Set.MapsTo (Φ_std_bar pbar) (h3Tube V_s2 rZ_s2 rTh_s2) (h3Tube V_t2 rZ_t2 rTh_t2) ∧
        (∀ pt ∈ h3Tube V_s2 rZ_s2 rTh_s2, Φ_stdInv_bar pbar (Φ_std_bar pbar pt) = pt) ∧
        (∀ pt ∈ h3Tube V_s2 rZ_s2 rTh_s2, ∀ c' : ℂ, c' ≠ 0 →
          Φ_std_bar pbar (pt.1, c' • pt.2) = ((Φ_std_bar pbar pt).1, c' • (Φ_std_bar pbar pt).2)) ∧
        (∀ z ∈ h3Tube V_t2 rZ_t2 rTh_t2, Φ_std_bar pbar (Φ_stdInv_bar pbar z) = z) ∧
        (∀ pt ∈ h1SymbolCone V_s2, opModPrincipal 0 (A_bar pbar opModGen0) pt.1 pt.2 = J_bar pbar ![pt.1.1, pt.1.2]) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
          IsOpen V1 → V1 ⊆ V_t2 → IsOpen V2 → V2 ⊆ V_s2 →
          0 < rZ1 → rZ1 ≤ rZ_t2 → 0 < rTh1 → rTh1 ≤ rTh_t2 →
          0 < rZ2 → rZ2 ≤ rZ_s2 → 0 < rTh2 → rTh2 ≤ rTh_s2 →
          Set.MapsTo (χ_bar pbar) V2 V1 →
          Set.MapsTo (Φ_std_bar pbar) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
          h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2)
            h4GermStdModAct h4GermStdModAct (ψ_std_bar pbar) (A_bar pbar)) ∧
        (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
          IsOpen V1 → V1 ⊆ V_t2 → IsOpen V2 → V2 ⊆ V_s2 →
          0 < rZ1 → rZ1 ≤ rZ_t2 → 0 < rTh1 → rTh1 ≤ rTh_t2 →
          0 < rZ2 → rZ2 ≤ rZ_s2 → 0 < rTh2 → rTh2 ≤ rTh_s2 →
          Set.MapsTo (χInv_bar pbar) V1 V2 →
          Set.MapsTo (Φ_stdInv_bar pbar) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
          h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1)
            h4GermStdModAct h4GermStdModAct (ψ_stdInv_bar pbar) (AInv_bar pbar)) ∧
        (∀ (V1 V2 : Set H3ModQ),
          IsOpen V1 → V1 ⊆ V_t2 → IsOpen V2 → V2 ⊆ V_s2 →
          Set.MapsTo (χ_bar pbar) V2 V1 → Set.MapsTo (χInv_bar pbar) V1 V2 →
          (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v → opModEqOn (h1SymbolCone V1) (AInv_bar pbar (A_bar pbar v)) v) ∧
          (∀ d w, opModIsAnalytic d (h1SymbolCone V2) w → opModEqOn (h1SymbolCone V2) (A_bar pbar (AInv_bar pbar w)) w))) ∧
      (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V1 V2 : Set F1PhasePt) (m : ℤ)
          (P : H1PassiveParameterV1 k → F1ZSym),
        IsOpen Ω'' → Ω'' ⊆ Ω_loc_bar →
        IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube V_t2 rZ_t2 rTh_t2 →
        IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_s2 rZ_s2 rTh_s2 →
        (∀ pbar ∈ Ω'', Set.MapsTo (Φ_std_bar pbar) V2 V1) →
        f4FamilyIsAnalytic m Ω'' V1 P →
        f4FamilyIsAnalytic m Ω'' V2 (fun pbar => ψ_std_bar pbar (P pbar))))

end ProjectiveTwistorEinsteinGerms.Cards

end
