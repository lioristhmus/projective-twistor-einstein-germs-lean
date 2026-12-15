module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_1_projective_family_v2

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_lorentz_real_family_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_h_4c2d_actual_hausdorff_open_germ_v1

/-!
# Appendix H.4 Block C2d S3.3b2b1b: Finite Paired Straightened Sky Cover, 5-Level Contact Ladder,
3-Level Nested Angular Balls, Dual Raw Intertwiners, and Overlap Dichotomy
(`T_h_4c2d_lorentz_family_paired_straight_cover_eps_caps_v1`)

`ε`-fine variant of `T_h_4c2d_lorentz_family_paired_straight_cover_v1` (Thm. H.4 L4719, closed-star
refinement by small balls centred on the compact characteristic): same data and conclusions, plus
Clause (6): every forward/barred cell radius `r_0 j`, `r_0_bar i` is `< ε`, and every centre `y_c j`
(resp. `u_c i`) is the contact coordinate at `p₀` (resp. `p₀bar`) of a sky point in chart `ref j`
(resp. `refBar i`) carrying a `F.base.labelledCore` label.

Pure statement card (imports ONLY registered `D_h_4c2d_lorentz_real_family_v1`; zero `T_*`,
`C_*`, or `S_*` imports; single public proposition; `set_option autoImplicit false`):

Builds the finite paired sky cover (`Fin N₀`, or `Fin (N₀ + N₀)` in the self-conjugate case so
every barred field equals its unbarred counterpart literally) supplying BOTH:
1. All inputs to `T_h_4c2d_lorentz_family_cover_to_ref_jop_v1` (5-level contact ladder, paired
   Darboux maps & 4-tube quantizations, sky coverage, Hit/Miss `opParent` dichotomy, and the
   `r_0` overlap-into-`OOp` property from uniform relative Hausdorff separation);
2. Coupled jointly holomorphic straightenings `(phi_st, phiInv_st, straight, straightInv, iso,
   isoInv)`, 3-level nested open angular balls `V_sq ⊂ V_mid ⊂ V_mod ⊆ F.base.rootAtlas.V c_rt_st`
   covering the whole sky on `Ω_c` and `Ω_c_bar`, and dual-direction raw standard intertwiners
   `(χ, χInv, lam, J, A, AInv)` with acyclic `V_mid → conj(V_mod_bar)` and `V_sq → conj(V_mid_bar)`
   inclusions ready for `s3-3b2a2b1`, `s3-3b2a2b2`, and `s3-3b2a2a`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-- S3 Helper S3.3b2b1b: finite paired straightened sky cover with 5-level contact ladder,
`r_0` overlap-into-`OOp`, 3-level nested angular balls covering the sky, coupled straightenings,
and dual-direction raw standard intertwiners (with literal self-conjugate equality). -/
def T_h_4c2d_lorentz_family_paired_straight_cover_eps_caps_v1_projective_v1 : Prop :=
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
    (p₀ : H1PassiveParameterV1 k) (ε : ℝ),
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
    ∀ (Ω_g : Set (H1PassiveParameterV1 k))
      (r_g : Setoid (Sigma fun i : ι => ↥(h4c2dActualGermChartV1 O Ω_g i)))
      (W_g : Set (Quotient r_g)),
    (∀ i, IsOpen (h4c2dActualGermCapV1 O Ω_g r_g W_g i)) →
    let cap (p : H1PassiveParameterV1 k) (i : ι) : Set P9Pt :=
      {x | (p, x) ∈ h4c2dActualGermCapV1 O Ω_g r_g W_g i}
    (∀ p ∈ Ω_m ∪ Ωbar_m, (p, (0 : MPt)) ∈ F.base.pointCore →
      ∀ (i : ι) (b c : Bool) (w : ℂ × ℂ),
        let q := (O p.1 p.2).Q 0 b c w
        AtlasInChart (O p.1 p.2).OY q i →
        atlasCoord (O p.1 p.2).phiY q i ∈ cap p i) →
    (∀ (i j : ι) (p : H1PassiveParameterV1 k), p ∈ Ω_m ∪ Ωbar_m →
      ∀ (y₁ : P9Pt), y₁ ∈ cap p i →
      ∀ (y₂ : P9Pt), y₂ ∈ cap p j →
      (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
        (∀ m, ps m ∈ Ω_m ∪ Ωbar_m ∧ s m ∈ (O (ps m).1 (ps m).2).OY i j) ∧
        Filter.Tendsto ps Filter.atTop (nhds p) ∧
        Filter.Tendsto s Filter.atTop (nhds y₁) ∧
        Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i j (s m)) Filter.atTop (nhds y₂)) →
      y₁ ∈ (O p.1 p.2).OY i j ∧ (O p.1 p.2).phiY i j y₁ = y₂) →
    0 < ε →
    ∃ (Ω_c : Set (H1PassiveParameterV1 k)) (n : ℕ)
      (W :
        ((Fin n → ι) × (Fin n → ι) × (Fin n → Fin n) × (Fin n → Fin n) ×
          (Fin n → P9Pt) × (Fin n → P9Pt) ×
          (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ×
          (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) ×
        ((Fin n → H1PassiveParameterV1 k → P9Pt → P9Pt) × (Fin n → H1PassiveParameterV1 k → P9Pt → P9Pt) ×
          (Fin n → H1PassiveParameterV1 k → P9Pt → ℂ) × (Fin n → H1PassiveParameterV1 k → P9Pt → ℂ) ×
          (Fin n → Set F1PhasePt) × (Fin n → Set F1PhasePt) × (Fin n → Set F1PhasePt) × (Fin n → Set F1PhasePt) ×
          (Fin n → Set F1PhasePt) × (Fin n → Set F1PhasePt) × (Fin n → Set F1PhasePt) × (Fin n → Set F1PhasePt) ×
          (Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym) × (Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym) ×
          (Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym) × (Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym)) ×
        ((Fin n → α) × (Fin n → α) × (Fin n → H3ModQ) × (Fin n → H3ModQ) ×
          (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ×
          (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ×
          (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) ×
        ((Fin n → Set F1PhasePt) × (Fin n → Set F1PhasePt) ×
          (Fin n → H1PassiveParameterV1 k → F1PhasePt → F1PhasePt) × (Fin n → H1PassiveParameterV1 k → F1PhasePt → F1PhasePt) ×
          (Fin n → H1PassiveParameterV1 k → F1PhasePt → F1PhasePt) × (Fin n → H1PassiveParameterV1 k → F1PhasePt → F1PhasePt) ×
          (Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym) × (Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym) ×
          (Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym) × (Fin n → H1PassiveParameterV1 k → F1ZSym → F1ZSym) ×
          (Fin n → H1PassiveParameterV1 k → OpModSec → OpModSec) × (Fin n → H1PassiveParameterV1 k → OpModSec → OpModSec) ×
          (Fin n → H1PassiveParameterV1 k → OpModSec → OpModSec) × (Fin n → H1PassiveParameterV1 k → OpModSec → OpModSec)) ×
        ((Fin n → Set H3ModQ) × (Fin n → Set H3ModQ) × (Fin n → Set H3ModQ) × (Fin n → Set H3ModQ) ×
          (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ×
          (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ)) ×
        ((Fin n → H1PassiveParameterV1 k → H3ModQ → H3ModQ) × (Fin n → H1PassiveParameterV1 k → H3ModQ → H3ModQ) ×
          (Fin n → H1PassiveParameterV1 k → H3ModQ → H3ModQ) × (Fin n → H1PassiveParameterV1 k → H3ModQ → H3ModQ) ×
          (Fin n → H1PassiveParameterV1 k → H3ModQ → ℂ) × (Fin n → H1PassiveParameterV1 k → H3ModQ → ℂ) ×
          (Fin n → H1PassiveParameterV1 k → H3ModQ → ℂ) × (Fin n → H1PassiveParameterV1 k → H3ModQ → ℂ) ×
          (Fin n → H1PassiveParameterV1 k → OpModSec → OpModSec) × (Fin n → H1PassiveParameterV1 k → OpModSec → OpModSec) ×
          (Fin n → H1PassiveParameterV1 k → OpModSec → OpModSec) × (Fin n → H1PassiveParameterV1 k → OpModSec → OpModSec))),
      let G1 := W.1; let G2 := W.2.1; let G3 := W.2.2.1; let G4 := W.2.2.2.1; let G5 := W.2.2.2.2.1; let G6 := W.2.2.2.2.2
      let ref := G1.1; let refBar := G1.2.1; let chartSwap := G1.2.2.1; let chartSwapBar := G1.2.2.2.1; let y_c := G1.2.2.2.2.1; let u_c := G1.2.2.2.2.2.1
      let r_0 := G1.2.2.2.2.2.2.1; let r_0_bar := G1.2.2.2.2.2.2.2.1; let r_tgt := G1.2.2.2.2.2.2.2.2.1; let r_tgt_bar := G1.2.2.2.2.2.2.2.2.2.1; let r_ov := G1.2.2.2.2.2.2.2.2.2.2.1; let r_ov_bar := G1.2.2.2.2.2.2.2.2.2.2.2.1
      let r_ov2 := G1.2.2.2.2.2.2.2.2.2.2.2.2.1; let r_ov2_bar := G1.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let r_sq := G1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let r_sq_bar := G1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      let Φ := G2.1; let Φ_bar := G2.2.1; let c := G2.2.2.1; let c_bar := G2.2.2.2.1; let U_src_q := G2.2.2.2.2.1; let U_tgt_q := G2.2.2.2.2.2.1
      let U_rev_q := G2.2.2.2.2.2.2.1; let U_inv_q := G2.2.2.2.2.2.2.2.1; let U_src_q_bar := G2.2.2.2.2.2.2.2.2.1; let U_tgt_q_bar := G2.2.2.2.2.2.2.2.2.2.1; let U_rev_q_bar := G2.2.2.2.2.2.2.2.2.2.2.1; let U_inv_q_bar := G2.2.2.2.2.2.2.2.2.2.2.2.1
      let kQ := G2.2.2.2.2.2.2.2.2.2.2.2.2.1; let kInv := G2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let kQ_bar := G2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let kInv_bar := G2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      let c_st := G3.1; let c_st_bar := G3.2.1; let q_c := G3.2.2.1; let q_c_bar := G3.2.2.2.1; let r_mod := G3.2.2.2.2.1; let r_mid := G3.2.2.2.2.2.1
      let r_sq_ang := G3.2.2.2.2.2.2.1; let r_mod_bar := G3.2.2.2.2.2.2.2.1; let r_mid_bar := G3.2.2.2.2.2.2.2.2.1; let r_sq_ang_bar := G3.2.2.2.2.2.2.2.2.2.1; let rZ_mod := G3.2.2.2.2.2.2.2.2.2.2.1; let rTh_mod := G3.2.2.2.2.2.2.2.2.2.2.2.1
      let rZ_mid := G3.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_mid := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rZ_sq := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_sq := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rZ_mod_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_mod_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      let rZ_mid_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_mid_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rZ_sq_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; let rTh_sq_bar := G3.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
      let U_st_rev := G4.1; let U_st_rev_bar := G4.2.1; let phi_st := G4.2.2.1; let phiInv_st := G4.2.2.2.1; let phi_st_bar := G4.2.2.2.2.1; let phiInv_st_bar := G4.2.2.2.2.2.1
      let straight := G4.2.2.2.2.2.2.1; let straightInv := G4.2.2.2.2.2.2.2.1; let straight_bar := G4.2.2.2.2.2.2.2.2.1; let straightInv_bar := G4.2.2.2.2.2.2.2.2.2.1; let iso := G4.2.2.2.2.2.2.2.2.2.2.1; let isoInv := G4.2.2.2.2.2.2.2.2.2.2.2.1
      let iso_bar := G4.2.2.2.2.2.2.2.2.2.2.2.2.1; let isoInv_bar := G4.2.2.2.2.2.2.2.2.2.2.2.2.2
      let V_t1 := G5.1; let V_s1 := G5.2.1; let V_t1_bar := G5.2.2.1; let V_s1_bar := G5.2.2.2.1; let rZ_t1 := G5.2.2.2.2.1; let rTh_t1 := G5.2.2.2.2.2.1
      let rZ_s1 := G5.2.2.2.2.2.2.1; let rTh_s1 := G5.2.2.2.2.2.2.2.1; let rZ_t1_bar := G5.2.2.2.2.2.2.2.2.1; let rTh_t1_bar := G5.2.2.2.2.2.2.2.2.2.1; let rZ_s1_bar := G5.2.2.2.2.2.2.2.2.2.2.1; let rTh_s1_bar := G5.2.2.2.2.2.2.2.2.2.2.2
      let χ := G6.1; let χInv := G6.2.1; let χ_bar := G6.2.2.1; let χInv_bar := G6.2.2.2.1; let lam := G6.2.2.2.2.1; let J := G6.2.2.2.2.2.1
      let lam_bar := G6.2.2.2.2.2.2.1; let J_bar := G6.2.2.2.2.2.2.2.1; let A := G6.2.2.2.2.2.2.2.2.1; let AInv := G6.2.2.2.2.2.2.2.2.2.1; let A_bar := G6.2.2.2.2.2.2.2.2.2.2.1; let AInv_bar := G6.2.2.2.2.2.2.2.2.2.2.2
      let Ω_c_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_c
      -- (1) Parameter subchart, involutions, self-conjugate equality, & radius ladders
      IsOpen Ω_c ∧ p₀ ∈ Ω_c ∧ Ω_c ⊆ Ω_m ∧ 0 < n ∧
      (p₀bar = p₀ → Ω_c_bar = Ω_c) ∧
      (p₀bar = p₀ → J_aff_orig_bar = J_aff_orig →
        (refBar = ref ∧ chartSwapBar = chartSwap ∧ u_c = y_c ∧
         r_0_bar = r_0 ∧ r_tgt_bar = r_tgt ∧ r_ov_bar = r_ov ∧ r_ov2_bar = r_ov2 ∧ r_sq_bar = r_sq ∧
         Φ_bar = Φ ∧ c_bar = c ∧
         U_src_q_bar = U_src_q ∧ U_tgt_q_bar = U_tgt_q ∧
         U_rev_q_bar = U_rev_q ∧ U_inv_q_bar = U_inv_q ∧
         kQ_bar = kQ ∧ kInv_bar = kInv) ∧
        (c_st_bar = c_st ∧ q_c_bar = q_c ∧
         r_mod_bar = r_mod ∧ r_mid_bar = r_mid ∧ r_sq_ang_bar = r_sq_ang ∧
         rZ_mod_bar = rZ_mod ∧ rTh_mod_bar = rTh_mod ∧
         rZ_mid_bar = rZ_mid ∧ rTh_mid_bar = rTh_mid ∧
         rZ_sq_bar = rZ_sq ∧ rTh_sq_bar = rTh_sq ∧
         U_st_rev_bar = U_st_rev ∧
         phi_st_bar = phi_st ∧ phiInv_st_bar = phiInv_st ∧
         straight_bar = straight ∧ straightInv_bar = straightInv ∧
         iso_bar = iso ∧ isoInv_bar = isoInv ∧
         V_t1_bar = V_t1 ∧ V_s1_bar = V_s1 ∧
         rZ_t1_bar = rZ_t1 ∧ rTh_t1_bar = rTh_t1 ∧ rZ_s1_bar = rZ_s1 ∧ rTh_s1_bar = rTh_s1 ∧
         χ_bar = χ ∧ χInv_bar = χInv ∧ lam_bar = lam ∧ J_bar = J ∧ A_bar = A ∧ AInv_bar = AInv)) ∧
      (∀ i, chartSwap (chartSwapBar i) = i ∧ chartSwapBar (chartSwap i) = i) ∧
      (∀ j, 0 < r_sq j ∧ r_sq j = r_ov2 j / 2 ∧ r_ov2 j = r_ov j / 2 ∧ r_ov j < r_tgt j ∧ r_tgt j < r_0 j) ∧
      (∀ i, 0 < r_sq_bar i ∧ r_sq_bar i = r_ov2_bar i / 2 ∧ r_ov2_bar i = r_ov_bar i / 2 ∧
        r_ov_bar i < r_tgt_bar i ∧ r_tgt_bar i < r_0_bar i) ∧
      -- (2) Unbarred cell Darboux maps, ladder inclusions, & 4-tube quantizations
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
              q ∈ F.base.rootAtlas.V c_rt)) ∧
      -- (3) Symmetric barred cell Darboux maps, ladder inclusions, & 4-tube quantizations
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
              q ∈ F.base.rootAtlas.V c_rt)) ∧
      -- (4) Combined `h4c2c_chartsCoverSky`, B1, & `V_sq` sky coverage on `Ω_c` and `Ω_c_bar`
      (∀ p ∈ Ω_c, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ j : Fin n,
        let τ := (O p.1 p.2).modPatch (ref j)
        (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
        AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref j) ∧
        AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j) ∧
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (ref j) =
          atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j) ∧
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j) ∈ Metric.ball (y_c j) (r_sq j) ∧
        conjVec (Φ j p (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j))) ∈
          Metric.ball (u_c (chartSwapBar j)) (r_sq_bar (chartSwapBar j)) ∧
        (∃ q : H3ModQ, P1P1Same ab1 ab2 z τ.1 τ.2 (q 0, q 1) ∧ q ∈ Metric.ball (q_c j) (r_sq_ang j))) ∧
      (∀ pbar ∈ Ω_c_bar, ∀ (ab1 ab2 : Bool) (z : ℂ × ℂ), ∃ i : Fin n,
        let τ := (O pbar.1 pbar.2).modPatch (refBar i)
        (ab1 ≠ τ.1 → z.1 ≠ 0) ∧ (ab2 ≠ τ.2 → z.2 ≠ 0) ∧
        AtlasInChart (O pbar.1 pbar.2).OY ((O pbar.1 pbar.2).Q 0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (refBar i) ∧
        AtlasInChart (O pbar.1 pbar.2).OY ((O pbar.1 pbar.2).Q 0 ab1 ab2 z) (refBar i) ∧
        atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 τ.1 τ.2 (p1p1Coord (ab1, ab2) τ z)) (refBar i) =
          atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 ab1 ab2 z) (refBar i) ∧
        atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 ab1 ab2 z) (refBar i) ∈ Metric.ball (u_c i) (r_sq_bar i) ∧
        conjVec (Φ_bar i pbar (atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 ab1 ab2 z) (refBar i))) ∈
          Metric.ball (y_c (chartSwap i)) (r_sq (chartSwap i)) ∧
        (∃ q : H3ModQ, P1P1Same ab1 ab2 z τ.1 τ.2 (q 0, q 1) ∧ q ∈ Metric.ball (q_c_bar i) (r_sq_ang_bar i))) ∧
      -- (5) Hit/miss `opParent` dichotomy & `r_0` overlap-into-`OOp` on `Ω_c` and `Ω_c_bar`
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
          atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 ab1 ab2 z) (ref j₂) ∉ Metric.closedBall (y_c j₂) (r_sq j₂))) ∧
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
          atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 ab1 ab2 z) (refBar j₂) ∉ Metric.closedBall (u_c j₂) (r_sq_bar j₂))) ∧
      (∀ p ∈ Ω_c, ∀ j₁ j₂ : Fin n,
        (∃ y ∈ Metric.ball (y_c j₁) (r_0 j₁), y ∈ (O p.1 p.2).OY (ref j₁) (ref j₂) ∧
          (O p.1 p.2).phiY (ref j₁) (ref j₂) y ∈ Metric.ball (y_c j₂) (r_0 j₂)) →
        h2ConicTube (p9ToH2Pt (y_c j₁)) (r_0 j₁) ⊆ (O p.1 p.2).OOp (ref j₁) (ref j₂)) ∧
      (∀ pbar ∈ Ω_c_bar, ∀ i₁ i₂ : Fin n,
        (∃ u ∈ Metric.ball (u_c i₁) (r_0_bar i₁), u ∈ (O pbar.1 pbar.2).OY (refBar i₁) (refBar i₂) ∧
          (O pbar.1 pbar.2).phiY (refBar i₁) (refBar i₂) u ∈ Metric.ball (u_c i₂) (r_0_bar i₂)) →
        h2ConicTube (p9ToH2Pt (u_c i₁)) (r_0_bar i₁) ⊆ (O pbar.1 pbar.2).OOp (refBar i₁) (refBar i₂)) ∧
      -- (6) Unbarred straightenings, 3-level balls, & Direction-1 raw intertwiners on `Ω_c`
      (∀ j : Fin n,
        let i := chartSwapBar j
        let V_mod := Metric.ball (q_c j) (r_mod j)
        let V_mid := Metric.ball (q_c j) (r_mid j)
        let V_sq := Metric.ball (q_c j) (r_sq_ang j)
        let V_mod_bar := Metric.ball (q_c_bar i) (r_mod_bar i)
        let V_mid_bar := Metric.ball (q_c_bar i) (r_mid_bar i)
        let Φ_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p => f1ContactSymplect (Φ j p) (c j p)
        let ΦInv_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p =>
          f1ContactSymplect (fun w => conjVec (Φ_bar i (h4ConjParamV1 p) (conjVec w)))
            (fun w => (c j p (conjVec (Φ_bar i (h4ConjParamV1 p) (conjVec w))))⁻¹)
        let Φ_std : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
          fun p pt => swapConjPhase (phiInv_st_bar i (h4ConjParamV1 p) (g5ConjPhasePt (Φ_sym p (phi_st j p pt))))
        let Φ_stdInv : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
          fun p z => phiInv_st j p (ΦInv_sym p (g5ConjPhasePt (phi_st_bar i (h4ConjParamV1 p) (swapConjPhase z))))
        let ψ_std : H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
          fun p S => straight j p (kQ j p (f1ZConj (straightInv_bar i (h4ConjParamV1 p) (h4LinearBaseOp swapM (f1ZConj S)))))
        let ψ_stdInv : H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
          fun p T => h4LinearBaseOp swapM (f1ZConj (straight_bar i (h4ConjParamV1 p) (f1ZConj (kInv j p (straightInv j p T)))))
        F.base.rootAtlas.index (c_st j) = ref j ∧
        (∀ p ∈ Ω_c, (p, (0 : MPt)) ∈ F.base.rootAtlas.X (c_st j) ∧
          (O p.1 p.2).modPatch (ref j) = (O p₀.1 p₀.2).modPatch (ref j)) ∧
        (0 < r_sq_ang j ∧ r_sq_ang j < r_mid j ∧ r_mid j < r_mod j ∧ V_mod ⊆ F.base.rootAtlas.V (c_st j)) ∧
        (0 < rZ_sq j ∧ rZ_sq j ≤ rZ_mid j ∧ rZ_mid j ≤ rZ_mod j ∧ rZ_mod j ≤ rZ_t1 j) ∧
        (0 < rTh_sq j ∧ rTh_sq j ≤ rTh_mid j ∧ rTh_mid j ≤ rTh_mod j ∧ rTh_mod j ≤ rTh_t1 j) ∧
        (rZ_mod_bar i ≤ rZ_s1 j ∧ rTh_mod_bar i ≤ rTh_s1 j) ∧
        IsOpen (U_st_rev j) ∧ f1IsConic (U_st_rev j) ∧ U_st_rev j ⊆ h2ConicTube (p9ToH2Pt (y_c j)) (r_tgt j) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phi_st j x.1 x.2)
          (Ω_c ×ˢ h3Tube V_mod (rZ_mod j) (rTh_mod j)) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phiInv_st j x.1 x.2)
          (Ω_c ×ˢ U_st_rev j) ∧
        (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ)
            (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen Ω'' → Ω'' ⊆ Ω_c →
          IsOpen V_src → f1IsConic V_src → (∀ p ∈ Ω'', V_src ⊆ (O p.1 p.2).UOp (ref j)) →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h3Tube V_mod (rZ_mod j) (rTh_mod j) →
          (∀ p ∈ Ω'', Set.MapsTo (phi_st j p) V_tgt V_src) →
          f4FamilyIsAnalytic m Ω'' V_src P →
          f4FamilyIsAnalytic m Ω'' V_tgt (fun p => straight j p (P p))) ∧
        (∀ p ∈ Ω_c,
          H1ChosenStraighteningV1 (O p.1 p.2) 0 (ref j) (q_c j 0, q_c j 1) V_mod (rZ_mod j) (rTh_mod j)
            (phi_st j p) (straight j p) (iso j p) (isoInv j p) ∧
          Set.MapsTo (phi_st j p) (h3Tube V_mod (rZ_mod j) (rTh_mod j)) (U_st_rev j) ∧
          Set.MapsTo (phi_st j p) (h3Tube V_sq (rZ_sq j) (rTh_sq j)) (h2ConicTube (p9ToH2Pt (y_c j)) (r_sq j)) ∧
          (∀ pt ∈ h3Tube V_mod (rZ_mod j) (rTh_mod j), phiInv_st j p (phi_st j p pt) = pt) ∧
          (∀ z ∈ U_st_rev j, phi_st j p (phiInv_st j p z) = z) ∧
          (∀ z ∈ U_st_rev j, ∀ c' : ℂ, c' ≠ 0 →
            phiInv_st j p (z.1, c' • z.2) = ((phiInv_st j p z).1, c' • (phiInv_st j p z).2)) ∧
          f1IsSheafLocalOpMap (h3Tube V_mod (rZ_mod j) (rTh_mod j))
            (U_st_rev j ∩ phiInv_st j p ⁻¹' h3Tube V_mod (rZ_mod j) (rTh_mod j))
            (straightInv j p) (phiInv_st j p) ∧
          (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_mod (rZ_mod j) (rTh_mod j) →
            ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight j p (straightInv j p Q)) Q) ∧
          (∀ q ∈ V_mod,
            let σ := (O p.1 p.2).modPatch (ref j)
            AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) (ref j) ∧
            atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) (ref j) ∈ Metric.ball (y_c j) (r_tgt j)) ∧
          (∀ q ∈ V_sq,
            let σ := (O p.1 p.2).modPatch (ref j)
            atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) (ref j) ∈ Metric.ball (y_c j) (r_sq j) ∧
            conjVec (Φ j p (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ.1 σ.2 (q 0, q 1)) (ref j))) ∈
              Metric.ball (u_c i) (r_sq_bar i)) ∧
          (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ V_mod →
            ∀ v : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') v →
              ∀ pt ∈ h1SymbolCone V',
                opModPrincipal 0 (iso j p v) pt.1 pt.2 =
                  opModPrincipal 0 (F.base.rootAtlas.standard (c_st j) (p, (0 : MPt)) v) pt.1 pt.2) ∧
          (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ V_mod →
            ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') w →
              ∀ pt ∈ h1SymbolCone V',
                opModPrincipal 0 (F.base.rootAtlas.standard (c_st j) (p, (0 : MPt)) (isoInv j p w)) pt.1 pt.2 =
                  opModPrincipal 0 w pt.1 pt.2)) ∧
        IsOpen (V_t1 j) ∧ V_mod ⊆ V_t1 j ∧ IsOpen (V_s1 j) ∧ conjAng ⁻¹' V_mod_bar ⊆ V_s1 j ∧
        0 < rZ_t1 j ∧ 0 < rTh_t1 j ∧ 0 < rZ_s1 j ∧ 0 < rTh_s1 j ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_std x.1 x.2)
          (Ω_c ×ˢ h3Tube (V_t1 j) (rZ_t1 j) (rTh_t1 j)) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_stdInv x.1 x.2)
          (Ω_c ×ˢ h3Tube (V_s1 j) (rZ_s1 j) (rTh_s1 j)) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χ j x.1 x.2) (Ω_c ×ˢ V_t1 j) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χInv j x.1 x.2) (Ω_c ×ˢ V_s1 j) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => J j x.1 x.2) (Ω_c ×ˢ V_t1 j) ∧
        h4JointModuleFamilyV1 Ω_c (V_t1 j) 0 (fun p => A j p opModGen0) ∧
        (∀ p ∈ Ω_c,
          Set.MapsTo (fun pt => Φ_sym p (phi_st j p pt)) (h3Tube V_mid (rZ_mid j) (rTh_mid j))
            (f1ConjPhaseSet (U_st_rev_bar i)) ∧
          Set.MapsTo (χ j p) V_mid (conjAng ⁻¹' V_mod_bar) ∧
          Set.MapsTo (Φ_std p) (h3Tube V_mid (rZ_mid j) (rTh_mid j))
            (h3Tube (conjAng ⁻¹' V_mod_bar) (rZ_mod_bar i) (rTh_mod_bar i)) ∧
          Set.MapsTo (χ j p) V_sq (conjAng ⁻¹' V_mid_bar) ∧
          Set.MapsTo (Φ_std p) (h3Tube V_sq (rZ_sq j) (rTh_sq j))
            (h3Tube (conjAng ⁻¹' V_mid_bar) (rZ_mid_bar i) (rTh_mid_bar i)) ∧
          (∀ q ∈ V_t1 j,
            χ j p q ∈ V_s1 j ∧ χInv j p (χ j p q) = q ∧ lam j p q ≠ 0 ∧ J j p q ≠ 0 ∧
            (J j p q) ^ 2 =
              (fderiv ℂ (fun w => χ j p w 0) q ![1, 0] * fderiv ℂ (fun w => χ j p w 1) q ![0, 1] -
               fderiv ℂ (fun w => χ j p w 0) q ![0, 1] * fderiv ℂ (fun w => χ j p w 1) q ![1, 0]) ∧
            ∀ t : ℂ, t ≠ 0 →
              Φ_std p (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ j p q 0, χ j p q 1], ![lam j p q * t, 0, 0])) ∧
          Set.MapsTo (Φ_std p) (h3Tube (V_t1 j) (rZ_t1 j) (rTh_t1 j)) (h3Tube (V_s1 j) (rZ_s1 j) (rTh_s1 j)) ∧
          (∀ pt ∈ h3Tube (V_t1 j) (rZ_t1 j) (rTh_t1 j), Φ_stdInv p (Φ_std p pt) = pt) ∧
          (∀ pt ∈ h3Tube (V_t1 j) (rZ_t1 j) (rTh_t1 j), ∀ c' : ℂ, c' ≠ 0 →
            Φ_std p (pt.1, c' • pt.2) = ((Φ_std p pt).1, c' • (Φ_std p pt).2)) ∧
          (∀ z ∈ h3Tube (V_s1 j) (rZ_s1 j) (rTh_s1 j), Φ_std p (Φ_stdInv p z) = z) ∧
          (∀ pt ∈ h1SymbolCone (V_t1 j), opModPrincipal 0 (A j p opModGen0) pt.1 pt.2 = J j p ![pt.1.1, pt.1.2]) ∧
          (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
            IsOpen V1 → V1 ⊆ V_s1 j → IsOpen V2 → V2 ⊆ V_t1 j →
            0 < rZ1 → rZ1 ≤ rZ_s1 j → 0 < rTh1 → rTh1 ≤ rTh_s1 j →
            0 < rZ2 → rZ2 ≤ rZ_t1 j → 0 < rTh2 → rTh2 ≤ rTh_t1 j →
            Set.MapsTo (χ j p) V2 V1 →
            Set.MapsTo (Φ_std p) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
            h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2)
              h4GermStdModAct h4GermStdModAct (ψ_std p) (A j p)) ∧
          (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
            IsOpen V1 → V1 ⊆ V_s1 j → IsOpen V2 → V2 ⊆ V_t1 j →
            0 < rZ1 → rZ1 ≤ rZ_s1 j → 0 < rTh1 → rTh1 ≤ rTh_s1 j →
            0 < rZ2 → rZ2 ≤ rZ_t1 j → 0 < rTh2 → rTh2 ≤ rTh_t1 j →
            Set.MapsTo (χInv j p) V1 V2 →
            Set.MapsTo (Φ_stdInv p) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
            h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1)
              h4GermStdModAct h4GermStdModAct (ψ_stdInv p) (AInv j p)) ∧
          (∀ (V1 V2 : Set H3ModQ),
            IsOpen V1 → V1 ⊆ V_s1 j → IsOpen V2 → V2 ⊆ V_t1 j →
            Set.MapsTo (χ j p) V2 V1 → Set.MapsTo (χInv j p) V1 V2 →
            (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v → opModEqOn (h1SymbolCone V1) (AInv j p (A j p v)) v) ∧
            (∀ d w, opModIsAnalytic d (h1SymbolCone V2) w → opModEqOn (h1SymbolCone V2) (A j p (AInv j p w)) w))) ∧
        (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V1 V2 : Set F1PhasePt) (m : ℤ)
            (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen Ω'' → Ω'' ⊆ Ω_c →
          IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube (V_s1 j) (rZ_s1 j) (rTh_s1 j) →
          IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (V_t1 j) (rZ_t1 j) (rTh_t1 j) →
          (∀ p ∈ Ω'', Set.MapsTo (Φ_std p) V2 V1) →
          f4FamilyIsAnalytic m Ω'' V1 P →
          f4FamilyIsAnalytic m Ω'' V2 (fun p => ψ_std p (P p)))) ∧
      -- (7) Symmetric barred straightenings, 3-level balls, & Direction-2 raw intertwiners on `Ω_c_bar`
      (∀ i : Fin n,
        let j := chartSwap i
        let V_mod_bar := Metric.ball (q_c_bar i) (r_mod_bar i)
        let V_mid_bar := Metric.ball (q_c_bar i) (r_mid_bar i)
        let V_sq_bar := Metric.ball (q_c_bar i) (r_sq_ang_bar i)
        let V_mod := Metric.ball (q_c j) (r_mod j)
        let V_mid := Metric.ball (q_c j) (r_mid j)
        let Φ_bar_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun pbar => f1ContactSymplect (Φ_bar i pbar) (c_bar i pbar)
        let ΦInv_bar_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun pbar =>
          f1ContactSymplect (fun w => conjVec (Φ j (h4ConjParamV1 pbar) (conjVec w)))
            (fun w => (c_bar i pbar (conjVec (Φ j (h4ConjParamV1 pbar) (conjVec w))))⁻¹)
        let Φ_std_bar : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
          fun pbar pt => swapConjPhase (phiInv_st j (h4ConjParamV1 pbar) (g5ConjPhasePt (Φ_bar_sym pbar (phi_st_bar i pbar pt))))
        let Φ_stdInv_bar : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
          fun pbar z => phiInv_st_bar i pbar (ΦInv_bar_sym pbar (g5ConjPhasePt (phi_st j (h4ConjParamV1 pbar) (swapConjPhase z))))
        let ψ_std_bar : H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
          fun pbar S => straight_bar i pbar (kQ_bar i pbar (f1ZConj (straightInv j (h4ConjParamV1 pbar) (h4LinearBaseOp swapM (f1ZConj S)))))
        let ψ_stdInv_bar : H1PassiveParameterV1 k → F1ZSym → F1ZSym :=
          fun pbar T => h4LinearBaseOp swapM (f1ZConj (straight j (h4ConjParamV1 pbar) (f1ZConj (kInv_bar i pbar (straightInv_bar i pbar T)))))
        F.base.rootAtlas.index (c_st_bar i) = refBar i ∧
        (∀ pbar ∈ Ω_c_bar, (pbar, (0 : MPt)) ∈ F.base.rootAtlas.X (c_st_bar i) ∧
          (O pbar.1 pbar.2).modPatch (refBar i) = (O p₀bar.1 p₀bar.2).modPatch (refBar i)) ∧
        (0 < r_sq_ang_bar i ∧ r_sq_ang_bar i < r_mid_bar i ∧ r_mid_bar i < r_mod_bar i ∧
          V_mod_bar ⊆ F.base.rootAtlas.V (c_st_bar i)) ∧
        (0 < rZ_sq_bar i ∧ rZ_sq_bar i ≤ rZ_mid_bar i ∧ rZ_mid_bar i ≤ rZ_mod_bar i ∧ rZ_mod_bar i ≤ rZ_t1_bar i) ∧
        (0 < rTh_sq_bar i ∧ rTh_sq_bar i ≤ rTh_mid_bar i ∧ rTh_mid_bar i ≤ rTh_mod_bar i ∧ rTh_mod_bar i ≤ rTh_t1_bar i) ∧
        (rZ_mod j ≤ rZ_s1_bar i ∧ rTh_mod j ≤ rTh_s1_bar i) ∧
        IsOpen (U_st_rev_bar i) ∧ f1IsConic (U_st_rev_bar i) ∧ U_st_rev_bar i ⊆ h2ConicTube (p9ToH2Pt (u_c i)) (r_tgt_bar i) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phi_st_bar i x.1 x.2)
          (Ω_c_bar ×ˢ h3Tube V_mod_bar (rZ_mod_bar i) (rTh_mod_bar i)) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phiInv_st_bar i x.1 x.2)
          (Ω_c_bar ×ˢ U_st_rev_bar i) ∧
        (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V_src V_tgt : Set F1PhasePt) (m : ℤ)
            (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen Ω'' → Ω'' ⊆ Ω_c_bar →
          IsOpen V_src → f1IsConic V_src → (∀ pbar ∈ Ω'', V_src ⊆ (O pbar.1 pbar.2).UOp (refBar i)) →
          IsOpen V_tgt → f1IsConic V_tgt → V_tgt ⊆ h3Tube V_mod_bar (rZ_mod_bar i) (rTh_mod_bar i) →
          (∀ pbar ∈ Ω'', Set.MapsTo (phi_st_bar i pbar) V_tgt V_src) →
          f4FamilyIsAnalytic m Ω'' V_src P →
          f4FamilyIsAnalytic m Ω'' V_tgt (fun pbar => straight_bar i pbar (P pbar))) ∧
        (∀ pbar ∈ Ω_c_bar,
          H1ChosenStraighteningV1 (O pbar.1 pbar.2) 0 (refBar i) (q_c_bar i 0, q_c_bar i 1) V_mod_bar (rZ_mod_bar i) (rTh_mod_bar i)
            (phi_st_bar i pbar) (straight_bar i pbar) (iso_bar i pbar) (isoInv_bar i pbar) ∧
          Set.MapsTo (phi_st_bar i pbar) (h3Tube V_mod_bar (rZ_mod_bar i) (rTh_mod_bar i)) (U_st_rev_bar i) ∧
          Set.MapsTo (phi_st_bar i pbar) (h3Tube V_sq_bar (rZ_sq_bar i) (rTh_sq_bar i)) (h2ConicTube (p9ToH2Pt (u_c i)) (r_sq_bar i)) ∧
          (∀ pt ∈ h3Tube V_mod_bar (rZ_mod_bar i) (rTh_mod_bar i), phiInv_st_bar i pbar (phi_st_bar i pbar pt) = pt) ∧
          (∀ z ∈ U_st_rev_bar i, phi_st_bar i pbar (phiInv_st_bar i pbar z) = z) ∧
          (∀ z ∈ U_st_rev_bar i, ∀ c' : ℂ, c' ≠ 0 →
            phiInv_st_bar i pbar (z.1, c' • z.2) = ((phiInv_st_bar i pbar z).1, c' • (phiInv_st_bar i pbar z).2)) ∧
          f1IsSheafLocalOpMap (h3Tube V_mod_bar (rZ_mod_bar i) (rTh_mod_bar i))
            (U_st_rev_bar i ∩ phiInv_st_bar i pbar ⁻¹' h3Tube V_mod_bar (rZ_mod_bar i) (rTh_mod_bar i))
            (straightInv_bar i pbar) (phiInv_st_bar i pbar) ∧
          (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube V_mod_bar (rZ_mod_bar i) (rTh_mod_bar i) →
            ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight_bar i pbar (straightInv_bar i pbar Q)) Q) ∧
          (∀ q ∈ V_mod_bar,
            let σ := (O pbar.1 pbar.2).modPatch (refBar i)
            AtlasInChart (O pbar.1 pbar.2).OY ((O pbar.1 pbar.2).Q 0 σ.1 σ.2 (q 0, q 1)) (refBar i) ∧
            atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 σ.1 σ.2 (q 0, q 1)) (refBar i) ∈ Metric.ball (u_c i) (r_tgt_bar i)) ∧
          (∀ q ∈ V_sq_bar,
            let σ := (O pbar.1 pbar.2).modPatch (refBar i)
            atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 σ.1 σ.2 (q 0, q 1)) (refBar i) ∈ Metric.ball (u_c i) (r_sq_bar i) ∧
            conjVec (Φ_bar i pbar (atlasCoord (O pbar.1 pbar.2).phiY ((O pbar.1 pbar.2).Q 0 σ.1 σ.2 (q 0, q 1)) (refBar i))) ∈
              Metric.ball (y_c j) (r_sq j)) ∧
          (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ V_mod_bar →
            ∀ v : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') v →
              ∀ pt ∈ h1SymbolCone V',
                opModPrincipal 0 (iso_bar i pbar v) pt.1 pt.2 =
                  opModPrincipal 0 (F.base.rootAtlas.standard (c_st_bar i) (pbar, (0 : MPt)) v) pt.1 pt.2) ∧
          (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ V_mod_bar →
            ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') w →
              ∀ pt ∈ h1SymbolCone V',
                opModPrincipal 0 (F.base.rootAtlas.standard (c_st_bar i) (pbar, (0 : MPt)) (isoInv_bar i pbar w)) pt.1 pt.2 =
                  opModPrincipal 0 w pt.1 pt.2)) ∧
        IsOpen (V_t1_bar i) ∧ V_mod_bar ⊆ V_t1_bar i ∧ IsOpen (V_s1_bar i) ∧ conjAng ⁻¹' V_mod ⊆ V_s1_bar i ∧
        0 < rZ_t1_bar i ∧ 0 < rTh_t1_bar i ∧ 0 < rZ_s1_bar i ∧ 0 < rTh_s1_bar i ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_std_bar x.1 x.2)
          (Ω_c_bar ×ˢ h3Tube (V_t1_bar i) (rZ_t1_bar i) (rTh_t1_bar i)) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_stdInv_bar x.1 x.2)
          (Ω_c_bar ×ˢ h3Tube (V_s1_bar i) (rZ_s1_bar i) (rTh_s1_bar i)) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χ_bar i x.1 x.2) (Ω_c_bar ×ˢ V_t1_bar i) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => χInv_bar i x.1 x.2) (Ω_c_bar ×ˢ V_s1_bar i) ∧
        AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × H3ModQ => J_bar i x.1 x.2) (Ω_c_bar ×ˢ V_t1_bar i) ∧
        h4JointModuleFamilyV1 Ω_c_bar (V_t1_bar i) 0 (fun pbar => A_bar i pbar opModGen0) ∧
        (∀ pbar ∈ Ω_c_bar,
          Set.MapsTo (fun pt => Φ_bar_sym pbar (phi_st_bar i pbar pt)) (h3Tube V_mid_bar (rZ_mid_bar i) (rTh_mid_bar i))
            (f1ConjPhaseSet (U_st_rev j)) ∧
          Set.MapsTo (χ_bar i pbar) V_mid_bar (conjAng ⁻¹' V_mod) ∧
          Set.MapsTo (Φ_std_bar pbar) (h3Tube V_mid_bar (rZ_mid_bar i) (rTh_mid_bar i))
            (h3Tube (conjAng ⁻¹' V_mod) (rZ_mod j) (rTh_mod j)) ∧
          Set.MapsTo (χ_bar i pbar) V_sq_bar (conjAng ⁻¹' V_mid) ∧
          Set.MapsTo (Φ_std_bar pbar) (h3Tube V_sq_bar (rZ_sq_bar i) (rTh_sq_bar i))
            (h3Tube (conjAng ⁻¹' V_mid) (rZ_mid j) (rTh_mid j)) ∧
          (∀ q ∈ V_t1_bar i,
            χ_bar i pbar q ∈ V_s1_bar i ∧ χInv_bar i pbar (χ_bar i pbar q) = q ∧ lam_bar i pbar q ≠ 0 ∧ J_bar i pbar q ≠ 0 ∧
            (J_bar i pbar q) ^ 2 =
              (fderiv ℂ (fun w => χ_bar i pbar w 0) q ![1, 0] * fderiv ℂ (fun w => χ_bar i pbar w 1) q ![0, 1] -
               fderiv ℂ (fun w => χ_bar i pbar w 0) q ![0, 1] * fderiv ℂ (fun w => χ_bar i pbar w 1) q ![1, 0]) ∧
            ∀ t : ℂ, t ≠ 0 →
              Φ_std_bar pbar (![0, q 0, q 1], ![t, 0, 0]) = (![0, χ_bar i pbar q 0, χ_bar i pbar q 1], ![lam_bar i pbar q * t, 0, 0])) ∧
          Set.MapsTo (Φ_std_bar pbar) (h3Tube (V_t1_bar i) (rZ_t1_bar i) (rTh_t1_bar i)) (h3Tube (V_s1_bar i) (rZ_s1_bar i) (rTh_s1_bar i)) ∧
          (∀ pt ∈ h3Tube (V_t1_bar i) (rZ_t1_bar i) (rTh_t1_bar i), Φ_stdInv_bar pbar (Φ_std_bar pbar pt) = pt) ∧
          (∀ pt ∈ h3Tube (V_t1_bar i) (rZ_t1_bar i) (rTh_t1_bar i), ∀ c' : ℂ, c' ≠ 0 →
            Φ_std_bar pbar (pt.1, c' • pt.2) = ((Φ_std_bar pbar pt).1, c' • (Φ_std_bar pbar pt).2)) ∧
          (∀ z ∈ h3Tube (V_s1_bar i) (rZ_s1_bar i) (rTh_s1_bar i), Φ_std_bar pbar (Φ_stdInv_bar pbar z) = z) ∧
          (∀ pt ∈ h1SymbolCone (V_t1_bar i), opModPrincipal 0 (A_bar i pbar opModGen0) pt.1 pt.2 = J_bar i pbar ![pt.1.1, pt.1.2]) ∧
          (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
            IsOpen V1 → V1 ⊆ V_s1_bar i → IsOpen V2 → V2 ⊆ V_t1_bar i →
            0 < rZ1 → rZ1 ≤ rZ_s1_bar i → 0 < rTh1 → rTh1 ≤ rTh_s1_bar i →
            0 < rZ2 → rZ2 ≤ rZ_t1_bar i → 0 < rTh2 → rTh2 ≤ rTh_t1_bar i →
            Set.MapsTo (χ_bar i pbar) V2 V1 →
            Set.MapsTo (Φ_std_bar pbar) (h3Tube V2 rZ2 rTh2) (h3Tube V1 rZ1 rTh1) →
            h4IsOpModSemiOn (h3Tube V1 rZ1 rTh1) (h1SymbolCone V1) (h1SymbolCone V2)
              h4GermStdModAct h4GermStdModAct (ψ_std_bar pbar) (A_bar i pbar)) ∧
          (∀ (V1 V2 : Set H3ModQ) (rZ1 rTh1 rZ2 rTh2 : ℝ),
            IsOpen V1 → V1 ⊆ V_s1_bar i → IsOpen V2 → V2 ⊆ V_t1_bar i →
            0 < rZ1 → rZ1 ≤ rZ_s1_bar i → 0 < rTh1 → rTh1 ≤ rTh_s1_bar i →
            0 < rZ2 → rZ2 ≤ rZ_t1_bar i → 0 < rTh2 → rTh2 ≤ rTh_t1_bar i →
            Set.MapsTo (χInv_bar i pbar) V1 V2 →
            Set.MapsTo (Φ_stdInv_bar pbar) (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2) →
            h4IsOpModSemiOn (h3Tube V2 rZ2 rTh2) (h1SymbolCone V2) (h1SymbolCone V1)
              h4GermStdModAct h4GermStdModAct (ψ_stdInv_bar pbar) (AInv_bar i pbar)) ∧
          (∀ (V1 V2 : Set H3ModQ),
            IsOpen V1 → V1 ⊆ V_s1_bar i → IsOpen V2 → V2 ⊆ V_t1_bar i →
            Set.MapsTo (χ_bar i pbar) V2 V1 → Set.MapsTo (χInv_bar i pbar) V1 V2 →
            (∀ d v, opModIsAnalytic d (h1SymbolCone V1) v → opModEqOn (h1SymbolCone V1) (AInv_bar i pbar (A_bar i pbar v)) v) ∧
            (∀ d w, opModIsAnalytic d (h1SymbolCone V2) w → opModEqOn (h1SymbolCone V2) (A_bar i pbar (AInv_bar i pbar w)) w))) ∧
        (∀ (Ω'' : Set (H1PassiveParameterV1 k)) (V1 V2 : Set F1PhasePt) (m : ℤ)
            (P : H1PassiveParameterV1 k → F1ZSym),
          IsOpen Ω'' → Ω'' ⊆ Ω_c_bar →
          IsOpen V1 → f1IsConic V1 → V1 ⊆ h3Tube (V_s1_bar i) (rZ_s1_bar i) (rTh_s1_bar i) →
          IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (V_t1_bar i) (rZ_t1_bar i) (rTh_t1_bar i) →
          (∀ pbar ∈ Ω'', Set.MapsTo (Φ_std_bar pbar) V2 V1) →
          f4FamilyIsAnalytic m Ω'' V1 P →
          f4FamilyIsAnalytic m Ω'' V2 (fun pbar => ψ_std_bar pbar (P pbar)))) ∧
      -- (6) `ε`-fineness: radii below `ε`, centres read off labelled compact cores at `p₀` / `p₀bar`
      (∀ j : Fin n, r_0 j < ε ∧ ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ) (v : H3ModQ),
        AtlasInChart (O p₀.1 p₀.2).OY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z) (ref j) ∧
        P1P1Same ab1 ab2 z ((O p₀.1 p₀.2).modPatch (ref j)).1 ((O p₀.1 p₀.2).modPatch (ref j)).2 (v 0, v 1) ∧
        ((p₀, (0 : MPt)), v) ∈ F.base.labelledCore (ref j) ∧
        y_c j = atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 ab1 ab2 z) (ref j)) ∧
      (∀ i : Fin n, r_0_bar i < ε ∧ ∃ (ab1 ab2 : Bool) (z : ℂ × ℂ) (v : H3ModQ),
        AtlasInChart (O p₀bar.1 p₀bar.2).OY ((O p₀bar.1 p₀bar.2).Q 0 ab1 ab2 z) (refBar i) ∧
        P1P1Same ab1 ab2 z ((O p₀bar.1 p₀bar.2).modPatch (refBar i)).1 ((O p₀bar.1 p₀bar.2).modPatch (refBar i)).2 (v 0, v 1) ∧
        ((p₀bar, (0 : MPt)), v) ∈ F.base.labelledCore (refBar i) ∧
        u_c i = atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 ab1 ab2 z) (refBar i))

end ProjectiveTwistorEinsteinGerms.Cards

end
