module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_one_dir_raw_and_iso_central_b2_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_ball_and_symplect_central_b2_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_straight_mod_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_raw_intertwiner_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Proof of S3 Helper S3.3b2b1a1 (`S_h_4c2d_lorentz_family_one_dir_raw_and_iso_central_b2_v1_projective_v1_v1`)
Proves `T_h_4c2d_lorentz_family_one_dir_raw_and_iso_central_b2_v1_projective_v1` from `s3-3b2b1a0`, `s3-3b1b`, and
`s3-3b2a1b`. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Small Conjugation, Tube, and Atlas Helpers -/

private lemma s33b2b1a1_conjVec_invol {m : ℕ} (v : Fin m → ℂ) : conjVec (conjVec v) = v :=
  funext fun l => star_star (v l)

private lemma s33b2b1a1_conjVec_cont {m : ℕ} : Continuous (conjVec (N := m)) :=
  continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l)

private lemma s33b2b1a1_conjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (s33b2b1a1_conjVec_invol p.1) (star_star p.2)

private lemma s33b2b1a1_conjParam_cont {k : ℕ} : Continuous (h4ConjParamV1 (k := k)) :=
  (s33b2b1a1_conjVec_cont.comp continuous_fst).prodMk (Complex.continuous_conj.comp continuous_snd)

private lemma s33b2b1a1_conjVec_dist {m : ℕ} (x y : Fin m → ℂ) : dist (conjVec x) (conjVec y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, Pi.norm_def, Pi.norm_def]
  congr 1
  refine Finset.sup_congr rfl fun l _ => ?_
  change ‖star (x l) - star (y l)‖₊ = ‖x l - y l‖₊
  rw [← star_sub, nnnorm_star]

private lemma s33b2b1a1_p2c_c2p (y : P9Pt) (t : ℂ) (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext l; fin_cases l
  · rfl
  · rfl
  · change (t * y 2) / t = y 2; exact mul_div_cancel_left₀ (y 2) ht
  · change (t * y 3) / t = y 3; exact mul_div_cancel_left₀ (y 3) ht
  · rfl

private lemma s33b2b1a1_c2p_p2c (q : F1PhasePt) (hq0 : q.2 0 ≠ 0) :
    f1ContactToPhase (f1PhaseToContact q) (q.2 0) = q :=
  Prod.ext (funext fun l => by fin_cases l <;> rfl)
    (funext fun l => by
      fin_cases l
      · rfl
      · change q.2 0 * (q.2 1 / q.2 0) = q.2 1; exact mul_div_cancel₀ _ hq0
      · change q.2 0 * (q.2 2 / q.2 0) = q.2 2; exact mul_div_cancel₀ _ hq0)

private lemma s33b2b1a1_p9ToH2_dist (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  have h1 : ∀ v : P9Pt, ‖p9ToH2Pt v‖ = ‖v‖ := fun v => by
    rw [show ‖p9ToH2Pt v‖ = max ‖v 0‖ (max (max ‖v 1‖ ‖v 4‖) (max ‖v 2‖ ‖v 3‖)) by
          simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ],
        show ‖v‖ = max ‖v 0‖ (max ‖v 1‖ (max ‖v 2‖ (max ‖v 3‖ ‖v 4‖))) by
          simp [Pi.norm_def, Fin.univ_succ]]
    simp only [max_assoc]; congr 1; ac_rfl
  rw [dist_eq_norm, ← h1 (x - y),
    show p9ToH2Pt (x - y) = p9ToH2Pt x - p9ToH2Pt y from
      Prod.ext rfl (Prod.ext (funext fun l => by fin_cases l <;> rfl) (funext fun l => by fin_cases l <;> rfl))]

private lemma s33b2b1a1_h2ConicTube_mem_iff (y₀ : P9Pt) (r : ℝ) (q : F1PhasePt) :
    q ∈ h2ConicTube (p9ToH2Pt y₀) r ↔ q.2 0 ≠ 0 ∧ f1PhaseToContact q ∈ Metric.ball y₀ r := by
  simp only [h2ConicTube, Metric.mem_ball, s33b2b1a1_p9ToH2_dist]; rfl

private lemma s33b2b1a1_h2ConicTube_open (y₀ : P9Pt) (r : ℝ) : IsOpen (h2ConicTube (p9ToH2Pt y₀) r) := by
  have hC : ContinuousOn f1PhaseToContact {q : F1PhasePt | q.2 0 ≠ 0} := by
    refine continuousOn_pi.mpr fun l => ?_
    fin_cases l <;> simp only [f1PhaseToContact]
    · exact ((continuous_apply 0).comp continuous_fst).continuousOn
    · exact ((continuous_apply 1).comp continuous_fst).continuousOn
    · exact (((continuous_apply 1).comp continuous_snd).continuousOn.div
        ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h)
    · exact (((continuous_apply 2).comp continuous_snd).continuousOn.div
        ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h)
    · exact ((continuous_apply 2).comp continuous_fst).continuousOn
  have hO0 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hEq : h2ConicTube (p9ToH2Pt y₀) r = {q : F1PhasePt | q.2 0 ≠ 0} ∩ f1PhaseToContact ⁻¹' Metric.ball y₀ r := by
    ext q; exact s33b2b1a1_h2ConicTube_mem_iff y₀ r q
  rw [hEq]; exact hC.isOpen_inter_preimage hO0 Metric.isOpen_ball

private lemma s33b2b1a1_h2ConicTube_conic (y₀ : P9Pt) (r : ℝ) : f1IsConic (h2ConicTube (p9ToH2Pt y₀) r) := by
  intro q hq c hc
  rw [s33b2b1a1_h2ConicTube_mem_iff] at hq ⊢
  refine ⟨mul_ne_zero hc hq.1, ?_⟩
  have hEq : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
    ext l; fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
  rw [hEq]; exact hq.2

private lemma s33b2b1a1_h2ConicTube_mono {y₀ : P9Pt} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    h2ConicTube (p9ToH2Pt y₀) r₁ ⊆ h2ConicTube (p9ToH2Pt y₀) r₂ := fun _ ⟨h0, hr⟩ => ⟨h0, hr.trans_le h⟩

private lemma s33b2b1a1_h3Tube_mono {V₁ V₂ : Set H3ModQ} {rZ₁ rZ₂ rTh₁ rTh₂ : ℝ}
    (hV : V₁ ⊆ V₂) (hZ : rZ₁ ≤ rZ₂) (hTh : rTh₁ ≤ rTh₂) :
    h3Tube V₁ rZ₁ rTh₁ ⊆ h3Tube V₂ rZ₂ rTh₂ :=
  fun _ ⟨h0, hv, hz, h1, h2⟩ => ⟨h0, hV hv, hz.trans_le hZ, h1.trans_le hTh, h2.trans_le hTh⟩

private lemma s33b2b1a1_h3Tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
    IsOpen (h3Tube V rZ rTh) := by
  have hO0 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} :=
    isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hOz : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} :=
    (isOpen_Iio (a := rZ)).preimage (continuous_norm.comp ((continuous_apply 0).comp continuous_fst))
  have hOv : IsOpen {q : F1PhasePt | (![q.1 1, q.1 2] : H3ModQ) ∈ V} :=
    hVo.preimage (continuous_pi fun l => by
      fin_cases l
      · exact (continuous_apply 1).comp continuous_fst
      · exact (continuous_apply 2).comp continuous_fst)
  have hC1 : ContinuousOn (fun q : F1PhasePt => ‖q.2 1 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    continuous_norm.comp_continuousOn (((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h)
  have hC2 : ContinuousOn (fun q : F1PhasePt => ‖q.2 2 / q.2 0‖) {q : F1PhasePt | q.2 0 ≠ 0} :=
    continuous_norm.comp_continuousOn (((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h)
  have hO1 := hC1.isOpen_inter_preimage hO0 (isOpen_Iio (a := rTh))
  have hO2 := hC2.isOpen_inter_preimage hO0 (isOpen_Iio (a := rTh))
  convert (((hO0.inter hOv).inter hOz).inter hO1).inter hO2 using 1
  ext q; simp only [h3Tube, h3BaseQ, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Iio]
  tauto

private lemma s33b2b1a1_h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) : f1IsConic (h3Tube V rZ rTh) := by
  intro q ⟨h0, hv, hz, h1, h2⟩ c hc
  refine ⟨mul_ne_zero hc h0, hv, hz, ?_, ?_⟩
  · simpa [mul_div_mul_left _ _ hc] using h1
  · simpa [mul_div_mul_left _ _ hc] using h2

private lemma s33b2b1a1_h3Tube_lam0_mem {V : Set H3ModQ} {q : H3ModQ} {rZ rTh : ℝ} {t : ℂ}
    (hq : q ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) (ht : t ≠ 0) :
    ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTh := by
  refine ⟨ht, ?_, by simpa using hrZ, by simpa using hrTh, by simpa using hrTh⟩
  have hEq : h3BaseQ ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) = q := by ext l; fin_cases l <;> rfl
  rwa [hEq]

private lemma s33b2b1a1_sheaf_restrict {U1 U2 V1 V2 : Set F1PhasePt} {op : F1ZSym → F1ZSym}
    {φ : F1PhasePt → F1PhasePt} (hS : f1IsSheafLocalOpMap U1 U2 op φ)
    (hV1sub : V1 ⊆ U1) (hV2sub : V2 ⊆ U2) :
    f1IsSheafLocalOpMap V1 V2 op φ :=
  fun W1 W2 hW1o hW1c hW1s hW2o hW2c hW2s hWM =>
    hS W1 W2 hW1o hW1c (hW1s.trans hV1sub) hW2o hW2c (hW2s.trans hV2sub) hWM

private lemma s33b2b1a1_f4Family_restrict {k : ℕ} {m : ℤ} {Ω₁ Ω₂ : Set (H1PassiveParameterV1 k)}
    {U₁ U₂ : Set F1PhasePt} {P : H1PassiveParameterV1 k → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω₁ U₁ P) (hΩ₂o : IsOpen Ω₂) (hΩsub : Ω₂ ⊆ Ω₁)
    (hU₂o : IsOpen U₂) (hU₂c : f1IsConic U₂) (hUsub : U₂ ⊆ U₁) :
    f4FamilyIsAnalytic m Ω₂ U₂ P :=
  ⟨⟨hΩ₂o, hU₂o, hU₂c,
    fun μ hμ r hr q hq => hP.1.2.2.2.1 μ (hΩsub hμ) r hr q (hUsub hq),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono (Set.prod_mono hΩsub hUsub),
      fun μ hμ q hq c hc => (hP.1.2.2.2.2 r).2 μ (hΩsub hμ) q (hUsub hq) c hc⟩⟩,
   fun S K hSc hSs hKc hKs => hP.2 S K hSc (hSs.trans hΩsub) hKc (hKs.trans hUsub)⟩

private lemma s33b2b1a1_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) :
    AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s33b2b1a1_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1)
  exact ⟨h.1, h.2.symm.trans (h1.2.symm ▸ h2.2)⟩

private lemma s33b2b1a1_conjAtlasSame_iff {ι : Type} (C : CalibratedAffineTuple ι) (p q : ι × P9Pt) :
    AtlasSame (conjCalibratedAffineTuple C).O (conjCalibratedAffineTuple C).phi p q ↔
      AtlasSame C.O C.phi (conjAtlasPt p) (conjAtlasPt q) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    dsimp only [conjCalibratedAffineTuple, conjAtlasPt] at h2 ⊢
    rw [← s33b2b1a1_conjVec_invol (C.phi p.1 q.1 (conjVec p.2)), h2]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    dsimp only [conjCalibratedAffineTuple, conjAtlasPt] at h2 ⊢
    rw [h2, s33b2b1a1_conjVec_invol]

private lemma s33b2b1a1_sigma_zero : LorentzWavePair.sigma (0 : MPt) = 0 := by
  ext l; fin_cases l <;> simp [LorentzWavePair.sigma]

private lemma s33b2b1a1_ball_shrink {k : ℕ} {Ω_in : Set (H1PassiveParameterV1 k)} {p₀ : H1PassiveParameterV1 k}
    {E : Type} [PseudoMetricSpace E] {x₀ : E} {r_max r_tgt : ℝ}
    {f : H1PassiveParameterV1 k → E → E} {y₀ : E}
    (hΩo : IsOpen Ω_in) (hp₀ : p₀ ∈ Ω_in) (hrm : 0 < r_max) (hrt : 0 < r_tgt)
    (hCont : ContinuousAt (fun z : H1PassiveParameterV1 k × E => f z.1 z.2) (p₀, x₀))
    (hAt : f p₀ x₀ = y₀) :
    ∃ (Ω' : Set (H1PassiveParameterV1 k)) (r' : ℝ),
      IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ω_in ∧ 0 < r' ∧ r' < r_max ∧
      ∀ p ∈ Ω', ∀ x ∈ Metric.closedBall x₀ r', f p x ∈ Metric.ball y₀ r_tgt := by
  obtain ⟨S1, hS1, S2, hS2, hSub⟩ := _root_.mem_nhds_prod_iff.mp
    (hCont.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (by rw [hAt]; exact Metric.mem_ball_self hrt)))
  obtain ⟨U1, hU1s, hU1o, hp0U1⟩ := _root_.mem_nhds_iff.mp hS1
  obtain ⟨U2, hU2s, hU2o, hx0U2⟩ := _root_.mem_nhds_iff.mp hS2
  obtain ⟨r2, hr2, hB2⟩ := Metric.isOpen_iff.mp hU2o x₀ hx0U2
  let r' : ℝ := min (r_max / 2) (r2 / 2)
  refine ⟨Ω_in ∩ U1, r', hΩo.inter hU1o, ⟨hp₀, hp0U1⟩, Set.inter_subset_left,
    lt_min (half_pos hrm) (half_pos hr2),
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hrm), fun p hp x hx => ?_⟩
  have hx2 : x ∈ U2 := hB2 (lt_of_le_of_lt (Metric.mem_closedBall.mp hx)
    (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hr2)))
  exact hSub (Set.mk_mem_prod (hU1s hp.2) (hU2s hx2))

private lemma s33b2b1a1_p1p1Same_eq {a b : Bool} {z1 z2 : ℂ × ℂ}
    (h : P1P1Same a b z1 a b z2) : z1 = z2 := by
  have h1 : ∀ {x : Bool} {u v : ℂ}, P1Same x u x v → u = v := fun h0 => by
    rcases h0 with ⟨_, huv⟩ | ⟨hneq, _, _⟩
    · exact huv
    · exact (hneq rfl).elim
  exact Prod.ext (h1 h.1) (h1 h.2)

/-! ### Section 2: Main Theorem -/

/-- Proof theorem for S3 Helper S3.3b2b1a1. -/
theorem S_h_4c2d_lorentz_family_one_dir_raw_and_iso_central_b2_v1_projective_v1_v1
    (hB1a0 : T_h_4c2d_lorentz_family_sky_ball_and_symplect_central_b2_v1_projective_v1)
    (hStM : T_h_4c2d_lorentz_family_sky_straight_mod_v1)
    (hRaw : T_h_4c2d_lorentz_family_raw_intertwiner_v1) :
    T_h_4c2d_lorentz_family_one_dir_raw_and_iso_central_b2_v1_projective_v1 := by
  dsimp only [T_h_4c2d_lorentz_family_one_dir_raw_and_iso_central_b2_v1_projective_v1]
  refine ⟨?_, ?_⟩
  · -- Clause (1): Fiberwise module straightening `(iso, isoInv)` via `s3-3b1b`
    intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F c Ω_in q₀
      rV0 rZ0 rTh0 rV rZ rTh U_rev phi_st phiInv_st straight straightInv
      hΩParam hXmem hrV0 hV0sub hrZ0 hrTh0 hrV hrVle hrZ hrZle hrTh hrThle
      hUrevO hUrevC hUrevSub hPhiAn hPhiInvAn hFib
    have hPerP : ∀ p : H1PassiveParameterV1 k, ∃ iso_p isoInv_p : OpModSec → OpModSec,
        p ∈ Ω_in →
          H1ChosenStraighteningV1 (O p.1 p.2) 0 (F.base.rootAtlas.index c) (q₀ 0, q₀ 1)
            (Metric.ball q₀ rV) rZ rTh (phi_st p) (straight p) iso_p isoInv_p ∧
          (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Metric.ball q₀ rV →
            ∀ v : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') v →
              ∀ pt ∈ h1SymbolCone V',
                opModPrincipal 0 (iso_p v) pt.1 pt.2 =
                  opModPrincipal 0 (F.base.rootAtlas.standard c (p, (0 : MPt)) v) pt.1 pt.2) ∧
          (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Metric.ball q₀ rV →
            ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') w →
              ∀ pt ∈ h1SymbolCone V',
                opModPrincipal 0 (F.base.rootAtlas.standard c (p, (0 : MPt)) (isoInv_p w)) pt.1 pt.2 =
                  opModPrincipal 0 w pt.1 pt.2) := fun p => by
      by_cases hp : p ∈ Ω_in
      · have hFp := hFib p hp
        have hT0o := s33b2b1a1_h3Tube_open (Metric.isOpen_ball (x := q₀) (ε := rV0)) rZ0 rTh0
        let T0 := h3Tube (Metric.ball q₀ rV0) rZ0 rTh0
        let U_st_p := U_rev ∩ phiInv_st p ⁻¹' T0
        have hPhiP : AnalyticOnNhd ℂ (phi_st p) T0 := fun q hq =>
          AnalyticAt.comp (g := fun x : H1PassiveParameterV1 k × F1PhasePt => phi_st x.1 x.2)
            (f := fun q : F1PhasePt => (p, q)) (hPhiAn (p, q) ⟨hp, hq⟩) (analyticAt_const.prod analyticAt_id)
        have hPhiInvP : AnalyticOnNhd ℂ (phiInv_st p) U_rev := fun z hz =>
          AnalyticAt.comp (g := fun x : H1PassiveParameterV1 k × F1PhasePt => phiInv_st x.1 x.2)
            (f := fun z : F1PhasePt => (p, z)) (hPhiInvAn (p, z) ⟨hp, hz⟩) (analyticAt_const.prod analyticAt_id)
        have hUstO : IsOpen U_st_p := hPhiInvP.continuousOn.isOpen_inter_preimage hUrevO hT0o
        have hUstC : f1IsConic U_st_p := fun z ⟨hz1, hz2⟩ c' hc' =>
          ⟨hUrevC z hz1 c' hc', by
            simp only [Set.mem_preimage, hFp.2.2.2.2.1 z hz1 c' hc']
            exact s33b2b1a1_h3Tube_conic _ _ _ _ hz2 c' hc'⟩
        obtain ⟨q_c, rZ_c, rTh_c, phi_c, st_c, inv_c, hStC⟩ := F.base.atlas_standard c (p, (0 : MPt)) (hXmem p hp)
        have hOp := F.base.fibre p (F.param_subset (hΩParam hp))
        have hq0Eq : (![q₀ 0, q₀ 1] : H3ModQ) = q₀ := funext fun l => by fin_cases l <;> rfl
        obtain ⟨iso_p, isoInv_p, hSt0, hM1, hM2⟩ := hStM.1 (O p.1 p.2) 0 (F.base.rootAtlas.index c)
          (fun j => (hOp.2.2.2.2.1 j).1)
          (F.base.locally_standard (p, (0 : MPt)) (F.base.rootParent_inside c (hXmem p hp)))
          q_c (F.base.rootAtlas.V c) rZ_c rTh_c phi_c st_c (F.base.rootAtlas.standard c (p, (0 : MPt))) inv_c hStC
          (q₀ 0, q₀ 1) (Metric.ball q₀ rV0) rZ0 rTh0 U_st_p (phi_st p) (phiInv_st p) (straight p) (straightInv p)
          Metric.isOpen_ball (convex_ball q₀ rV0).isPreconnected (hq0Eq.symm ▸ Metric.mem_ball_self hrV0) hV0sub
          hrZ0 hrTh0 hUstO hUstC (Set.inter_subset_left.trans (hUrevSub p hp)) hPhiP
          (hPhiInvP.mono Set.inter_subset_left)
          (fun q hq => ⟨hFp.1 hq, by simp only [Set.mem_preimage, hFp.2.1 q hq]; exact hq⟩)
          (fun z hz => hz.2) hFp.2.1 (fun z hz => hFp.2.2.1 z hz.1) hFp.2.2.2.1
          (fun z hz => hFp.2.2.2.2.1 z hz.1) hFp.2.2.2.2.2.1 hFp.2.2.2.2.2.2.1
          hFp.2.2.2.2.2.2.2.1 hFp.2.2.2.2.2.2.2.2.1 hFp.2.2.2.2.2.2.2.2.2.1 hFp.2.2.2.2.2.2.2.2.2.2
        have hBsub : Metric.ball q₀ rV ⊆ Metric.ball q₀ rV0 := Metric.ball_subset_ball hrVle
        refine ⟨iso_p, isoInv_p, fun _ =>
          ⟨hB1a0.2.2.2.1 hSt0 Metric.isOpen_ball (convex_ball q₀ rV).isPreconnected
            (hq0Eq.symm ▸ Metric.mem_ball_self hrV) hBsub hrZ hrZle hrTh hrThle,
           fun V' hV'o hV's => hM1 V' hV'o (hV's.trans hBsub),
           fun V' hV'o hV's => hM2 V' hV'o (hV's.trans hBsub)⟩⟩
      · exact ⟨id, id, fun h => (hp h).elim⟩
    choose iso isoInv hRes using hPerP
    exact ⟨iso, isoInv, fun p hp => hRes p hp⟩
  · -- Clause (2): One-direction raw paired standard-coordinate intertwiner via `s3-3b2b1a0` & `s3-3b2a1b`
    intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F Ω_m Ω_all Ω_in ρ_base
      J_aff_orig J_aff_orig_bar p₀ c_t c_s q_t q_s_raw r_0 r_ov r_0_bar r_tgt_bar
      Φ Φ_bar c U_src_q U_tgt_q U_rev_q U_inv_q kQ kInv
      rV_t rZ_t rTh_t rV_s rZ_s rTh_s U_t U_s phi_st phiInv_st phi_st_bar phiInv_st_bar
      straight straightInv straight_bar straightInv_bar
      hΩo hp₀ hΩsubM hΩmSub hΩbarSub hΩallO hΩallF hp₀barCore hJComp hHaus hXt hXs
      hr_ov hr_ov_le hr_tgt_bar hr_tgt_bar_le hrVt hVtSub hrZt hrTht hrVs hVsSub hrZs hrThs
      hUtO hUtC hUtSec hUsO hUsC hUsSec hΦAn hΦBarAn hcAn hΦAt0 hΦProps hTubeInQ hkQFib hkQAn
      hStTAn hStTInvAn hStTFib hStTCoord hStSAn hStSInvAn hStSFib hStSCoord
    set p₀bar := h4ConjParamV1 p₀
    set i := F.base.rootAtlas.index c_t
    set j := F.base.rootAtlas.index c_s
    set σ_t := (O p₀.1 p₀.2).modPatch i
    set σ_s := (O p₀bar.1 p₀bar.2).modPatch j
    set y_s := atlasCoord (O p₀.1 p₀.2).phiY ((O p₀.1 p₀.2).Q 0 σ_t.1 σ_t.2 (q_t 0, q_t 1)) i
    set u_s := atlasCoord (O p₀bar.1 p₀bar.2).phiY ((O p₀bar.1 p₀bar.2).Q 0 σ_s.1 σ_s.2 (q_s_raw 0, q_s_raw 1)) j
    have hInBar0 : AtlasInChart (O p₀bar.1 p₀bar.2).OY ((O p₀bar.1 p₀bar.2).Q 0 σ_s.1 σ_s.2 (q_s_raw 0, q_s_raw 1)) j := by
      have hp0barX := (hXs p₀bar (by simpa [p₀bar, s33b2b1a1_conjParam_invol] using hp₀)).1
      obtain ⟨_, _, _, _, _, _, hSt⟩ := F.base.atlas_standard c_s (p₀bar, (0 : MPt)) hp0barX
      have hM := hSt.2.2.2.2.2.1 q_s_raw (hVsSub (Metric.mem_ball_self hrVs)) 1 one_ne_zero
      exact ((F.base.locally_standard (p₀bar, (0 : MPt)) (F.base.rootParent_inside c_s hp0barX)).2.1
        j (q_s_raw 0, q_s_raw 1) 1).mp hM |>.2
    obtain ⟨Ω_sky_bar, r_sky_bar, hΩskyO, hp0barSky, _, hrSky, hSkyBar⟩ :=
      hB1a0.2.2.2.2 F Ω_all p₀bar j q_s_raw (Metric.ball q_s_raw rV_s) hΩallO hΩallF
        (hΩbarSub (by simpa [p₀bar, s33b2b1a1_conjParam_invol] using hΩsubM hp₀)) hp₀barCore hHaus
        Metric.isOpen_ball (Metric.mem_ball_self hrVs) hInBar0
    let r_bar_use : ℝ := min r_sky_bar r_tgt_bar
    have hrbuse : 0 < r_bar_use := lt_min hrSky hr_tgt_bar
    have hPhi0Lam : ∃ t0 : ℂ, t0 ≠ 0 ∧ phi_st p₀ (![0, q_t 0, q_t 1], ![1, 0, 0]) = f1ContactToPhase y_s t0 := by
      have hT0 := s33b2b1a1_h3Tube_lam0_mem (V := Metric.ball q_t rV_t) (q := q_t)
        (Metric.mem_ball_self hrVt) hrZt hrTht one_ne_zero
      exact (hStTFib p₀ hp₀).2.2.2.2.2.2.1 _ ⟨hT0, rfl, rfl, rfl, one_ne_zero⟩
    obtain ⟨Ω_c1, r_pre, hΩc1O, hp0c1, hΩc1sub, hrpre, hrpre_lt, hΦPre⟩ :=
      s33b2b1a1_ball_shrink (f := fun p y => conjVec (Φ p y)) (x₀ := y_s) (y₀ := u_s) hΩo hp₀ hr_ov hrbuse
        (s33b2b1a1_conjVec_cont.continuousAt.comp
          (hΦAn (p₀, y_s) ⟨hp₀, Metric.mem_ball_self (hr_ov.trans_le hr_ov_le)⟩).continuousAt)
        (by rw [hΦAt0, s33b2b1a1_conjVec_invol])
    obtain ⟨Ω_c2, rV_sub, rZ_pre, rTh_pre, hΩc2O, hp0c2, hΩc2sub, hrVsub, hVsubSub, hrZpre, _, hrThpre, _, hPhiStPre⟩ :=
      hB1a0.1 hΩc1O hp0c1 Metric.isOpen_ball (Metric.mem_ball_self hrVt) hrZt hrTht
        (s33b2b1a1_h2ConicTube_open y_s r_pre) (s33b2b1a1_h2ConicTube_conic y_s r_pre)
        (hStTAn (p₀, (![0, q_t 0, q_t 1], ![1, 0, 0]))
          ⟨hp₀, s33b2b1a1_h3Tube_lam0_mem (Metric.mem_ball_self hrVt) hrZt hrTht one_ne_zero⟩).continuousAt
        (fun p hp => (hStTFib p (hΩc1sub hp)).2.2.2.1)
        (by
          obtain ⟨t0, ht0, hEq⟩ := hPhi0Lam
          rw [s33b2b1a1_h2ConicTube_mem_iff, hEq]
          refine ⟨ht0, ?_⟩
          have hPC : f1PhaseToContact (f1ContactToPhase y_s t0) = y_s := by
            ext l; fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht0]
          rw [hPC]; exact Metric.mem_ball_self hrpre)
    let Ω_work : Set (H1PassiveParameterV1 k) := Ω_c2 ∩ h4ConjParamV1 ⁻¹' Ω_sky_bar
    have hΩwO : IsOpen Ω_work := hΩc2O.inter (hΩskyO.preimage s33b2b1a1_conjParam_cont)
    have hp0w : p₀ ∈ Ω_work := ⟨hp0c2, hp0barSky⟩
    have hΩwSub : Ω_work ⊆ Ω_in := fun _ hp => hΩc1sub (hΩc2sub hp.1)
    have hΩwBarSub : h4ConjParamV1 ⁻¹' Ω_work ⊆ h4ConjParamV1 ⁻¹' Ω_in := fun _ hp => hΩwSub hp
    let U_J_tgt : Set F1PhasePt := h2ConicTube (p9ToH2Pt y_s) r_ov
    let U_J_src : Set F1PhasePt := h2ConicTube (p9ToH2Pt (conjVec u_s)) r_tgt_bar
    let Φ_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p => f1ContactSymplect (Φ p) (c p)
    let ΦInv_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
      fun p => f1ContactSymplect (fun w => conjVec (Φ_bar (h4ConjParamV1 p) (conjVec w)))
        (fun w => (c p (conjVec (Φ_bar (h4ConjParamV1 p) (conjVec w))))⁻¹)
    have hΦSymAn : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_sym x.1 x.2) (Ω_work ×ˢ U_J_tgt) :=
      hB1a0.2.1.2.1 (hΦAn.mono (Set.prod_mono hΩwSub (Metric.ball_subset_ball hr_ov_le)))
        (hcAn.mono (Set.prod_mono hΩwSub (Metric.ball_subset_ball hr_ov_le)))
        (fun p hp y hy => (hΦProps p (hΩwSub hp)).2.2.1 y (Metric.ball_subset_ball hr_ov_le hy) |>.2.1)
    have hΦInvP9An : AnalyticOnNhd ℂ
        (fun x : H1PassiveParameterV1 k × P9Pt => conjVec (Φ_bar (h4ConjParamV1 x.1) (conjVec x.2)))
        (Ω_work ×ˢ Metric.ball (conjVec u_s) r_tgt_bar) :=
      hB1a0.2.1.1 (hΦBarAn.mono (Set.prod_mono hΩwBarSub (Metric.ball_subset_ball hr_tgt_bar_le)))
    have hcInvAn : AnalyticOnNhd ℂ
        (fun x : H1PassiveParameterV1 k × P9Pt => (c x.1 (conjVec (Φ_bar (h4ConjParamV1 x.1) (conjVec x.2))))⁻¹)
        (Ω_work ×ˢ Metric.ball (conjVec u_s) r_tgt_bar) := fun x hx => by
      have hU : conjVec x.2 ∈ Metric.ball u_s r_tgt_bar := by
        rw [Metric.mem_ball, ← s33b2b1a1_conjVec_dist, s33b2b1a1_conjVec_invol]; exact Metric.mem_ball.mp hx.2
      have hY : conjVec (Φ_bar (h4ConjParamV1 x.1) (conjVec x.2)) ∈ Metric.ball y_s r_0 :=
        (hΦProps x.1 (hΩwSub hx.1)).2.1 _ hU
      have hComp : AnalyticAt ℂ (fun z : H1PassiveParameterV1 k × P9Pt =>
          c z.1 (conjVec (Φ_bar (h4ConjParamV1 z.1) (conjVec z.2)))) x :=
        AnalyticAt.comp (g := fun z : H1PassiveParameterV1 k × P9Pt => c z.1 z.2)
          (f := fun z : H1PassiveParameterV1 k × P9Pt => (z.1, conjVec (Φ_bar (h4ConjParamV1 z.1) (conjVec z.2))))
          (hcAn (x.1, conjVec (Φ_bar (h4ConjParamV1 x.1) (conjVec x.2))) ⟨hΩwSub hx.1, hY⟩)
          ((ContinuousLinearMap.fst ℂ (H1PassiveParameterV1 k) P9Pt |>.analyticAt x).prod (hΦInvP9An x hx))
      exact hComp.inv ((hΦProps x.1 (hΩwSub hx.1)).2.2.1 _ hY |>.2.1)
    have hΦInvSymAn : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => ΦInv_sym x.1 x.2) (Ω_work ×ˢ U_J_src) :=
      hB1a0.2.1.2.1 (Φ := fun p w => conjVec (Φ_bar (h4ConjParamV1 p) (conjVec w)))
        hΦInvP9An hcInvAn fun p hp w hw => by
        have hU : conjVec w ∈ Metric.ball u_s r_tgt_bar := by
          rw [Metric.mem_ball, ← s33b2b1a1_conjVec_dist, s33b2b1a1_conjVec_invol]; exact Metric.mem_ball.mp hw
        exact inv_ne_zero ((hΦProps p (hΩwSub hp)).2.2.1 _ ((hΦProps p (hΩwSub hp)).2.1 _ hU) |>.2.1)
    have hLam0Map : ∀ p ∈ Ω_work, ∀ q ∈ Metric.ball q_t rV_sub,
        let pt0 : F1PhasePt := (![0, q 0, q 1], ![1, 0, 0])
        ∃ q' ∈ Metric.ball q_s_raw rV_s, ∃ t_out : ℂ, t_out ≠ 0 ∧
          phi_st p pt0 ∈ U_J_tgt ∧
          Φ_sym p (phi_st p pt0) ∈ f1ConjPhaseSet U_s ∧
          (![star ((phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (Φ_sym p (phi_st p pt0)))).1 0),
             star ((phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (Φ_sym p (phi_st p pt0)))).1 2),
             star ((phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (Φ_sym p (phi_st p pt0)))).1 1)],
           ![star ((phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (Φ_sym p (phi_st p pt0)))).2 0),
             star ((phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (Φ_sym p (phi_st p pt0)))).2 2),
             star ((phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (Φ_sym p (phi_st p pt0)))).2 1)]) =
            (![0, star (q' 1), star (q' 0)], ![t_out, 0, 0]) ∧
          (p = p₀ → q = q_t → q' = q_s_raw) := fun p hp q hq => by
      dsimp only
      have hpIn : p ∈ Ω_in := hΩwSub hp
      have hpbarIn : h4ConjParamV1 p ∈ h4ConjParamV1 ⁻¹' Ω_in := by
        simpa [Set.mem_preimage, s33b2b1a1_conjParam_invol] using hpIn
      have hqVt : q ∈ Metric.ball q_t rV_t := hVsubSub hq
      have hT : (![0, q 0, q 1], ![1, 0, 0]) ∈ h3Tube (Metric.ball q_t rV_t) rZ_t rTh_t :=
        s33b2b1a1_h3Tube_lam0_mem hqVt hrZt hrTht one_ne_zero
      obtain ⟨t_y, ht_y, hPhiY⟩ := (hStTFib p hpIn).2.2.2.2.2.2.1 _ ⟨hT, rfl, rfl, rfl, one_ne_zero⟩
      set y_q := atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ_t.1 σ_t.2 (q 0, q 1)) i
      have hPhiY' : phi_st p (![0, q 0, q 1], ![1, 0, 0]) = f1ContactToPhase y_q t_y := by
        have hBase : (h3BaseQ ((![0, q 0, q 1], ![1, 0, 0]) : F1PhasePt) 0,
            h3BaseQ ((![0, q 0, q 1], ![1, 0, 0]) : F1PhasePt) 1) = (q 0, q 1) := rfl
        rw [hBase, (hXt p hpIn).2] at hPhiY; exact hPhiY
      have hMemPre := hPhiStPre p hp.1 (s33b2b1a1_h3Tube_lam0_mem hq hrZpre hrThpre one_ne_zero)
      have hYqPre : y_q ∈ Metric.ball y_s r_pre := by
        have h1 := (s33b2b1a1_h2ConicTube_mem_iff y_s r_pre _).mp hMemPre |>.2
        rw [hPhiY', s33b2b1a1_p2c_c2p y_q t_y ht_y] at h1; exact h1
      have hYq0 : y_q ∈ Metric.ball y_s r_0 := Metric.ball_subset_ball (hrpre_lt.le.trans hr_ov_le) hYqPre
      have hUbarMem : conjVec (Φ p y_q) ∈ Metric.ball u_s r_bar_use :=
        hΦPre p (hΩc2sub hp.1) y_q (Metric.ball_subset_closedBall hYqPre)
      have hMapF := (hΦProps p hpIn).2.2.1 y_q hYq0 |>.1
      have hcNeY : c p y_q ≠ 0 := (hΦProps p hpIn).2.2.1 y_q hYq0 |>.2.1
      have hModQ : ((q 0, q 1), (1 : ℂ)) ∈ (O p.1 p.2).modDom 0 i := by
        obtain ⟨_, _, _, _, _, _, hSt⟩ := F.base.atlas_standard c_t (p, (0 : MPt)) (hXt p hpIn).1
        exact hSt.2.2.2.2.2.1 q (hVtSub hqVt) 1 one_ne_zero
      have hInQ : AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 σ_t.1 σ_t.2 (q 0, q 1)) i := by
        have h1 := ((F.base.locally_standard (p, (0 : MPt)) (F.base.rootParent_inside c_t (hXt p hpIn).1)).2.1
          i (q 0, q 1) 1).mp hModQ |>.2
        rwa [(hXt p hpIn).2] at h1
      have hJCompP := (hJComp.2.2.2.1 p (hΩsubM hpIn)).1
      obtain ⟨r1, r2, hr12⟩ := hJCompP.2.2.2.2.2.2.2.2.2.2.2.2.self_of_nhds
      let a1 := (r1 σ_t.1 (q 0)).1
      let b1 := (r2 σ_t.2 (q 1)).1
      let z1 := ((r1 σ_t.1 (q 0)).2, (r2 σ_t.2 (q 1)).2)
      have hSkyMap := (hr12 σ_t.1 σ_t.2 (q 0, q 1)).1
      rw [hJCompP.2.1] at hSkyMap
      have hOp := F.base.fibre p (F.param_subset (hΩallF (hΩmSub (hΩsubM hpIn))))
      have hOpBar := F.base.fibre (h4ConjParamV1 p)
        (F.param_subset (hΩallF (hΩbarSub (by simpa [Set.mem_preimage, s33b2b1a1_conjParam_invol] using hΩsubM hpIn))))
      have hAtP : IsHoloAtlas 5 (O p.1 p.2).UY (O p.1 p.2).OY (O p.1 p.2).phiY :=
        hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
      have hAtBar : IsHoloAtlas 5 (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).UY
          (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).OY (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).phiY :=
        hOpBar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
      have hSkyBarAt := (hOpBar.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2).self_of_nhds
      dsimp only [opToCalibratedAffine] at hSkyBarAt
      obtain ⟨p1, hS1, hy1V, hIm1⟩ := hSkyMap
      obtain ⟨p2, hS2, hy2V, hIm2⟩ := hMapF
      have hSame12 : AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY p1 p2 :=
        s33b2b1a1_atlasSame_trans hAtP (s33b2b1a1_atlasSame_symm hAtP hS1)
          (s33b2b1a1_atlasSame_trans hAtP
            (⟨hInQ, rfl⟩ : AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY
              ((O p.1 p.2).Q 0 σ_t.1 σ_t.2 (q 0, q 1))
              (i, atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ_t.1 σ_t.2 (q 0, q 1)) i)) hS2)
      have hImSame := hJCompP.2.2.2.2.2.1.1 p1 p2 hy1V hy2V hSame12
      let Cbar := opToCalibratedAffine (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2)
      have hIm1' := (s33b2b1a1_conjAtlasSame_iff Cbar _ _).mp hIm1
      have hImSame' := (s33b2b1a1_conjAtlasSame_iff Cbar _ _).mp hImSame
      have hIm2' := (s33b2b1a1_conjAtlasSame_iff Cbar _ _).mp hIm2
      have hConjQEq : conjAtlasPt ((conjCalibratedAffineTuple Cbar).Q 0 a1 b1 z1) =
          (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).Q 0 b1 a1 (conjAngular z1) := by
        simp [conjCalibratedAffineTuple, Cbar, opToCalibratedAffine, conjAtlasPt,
          s33b2b1a1_sigma_zero, s33b2b1a1_conjVec_invol]
      rw [hConjQEq] at hIm1'
      have hQBarSame : AtlasSame (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).OY
          (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).phiY
          ((O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).Q 0 b1 a1 (conjAngular z1)) (j, conjVec (Φ p y_q)) :=
        s33b2b1a1_atlasSame_trans hAtBar (s33b2b1a1_atlasSame_symm hAtBar hIm1')
          (s33b2b1a1_atlasSame_trans hAtBar hImSame' hIm2')
      obtain ⟨q', hq'Ball, hP1q'⟩ := hSkyBar (h4ConjParamV1 p) hp.2 b1 a1 (conjAngular z1) hQBarSame.1
        (by
          rw [show atlasCoord (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).phiY
              ((O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).Q 0 b1 a1 (conjAngular z1)) j =
              conjVec (Φ p y_q) from hQBarSame.2]
          exact Metric.ball_subset_ball (min_le_left _ _) hUbarMem)
      have hCoordQ' : atlasCoord (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).phiY
          ((O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).Q 0 σ_s.1 σ_s.2 (q' 0, q' 1)) j = conjVec (Φ p y_q) := by
        have hTr := s33b2b1a1_atlasSame_trans hAtBar
          (s33b2b1a1_atlasSame_symm hAtBar (hSkyBarAt.1 _ _ _ _ _ _ hP1q')) hQBarSame
        exact hTr.2
      have hTs' : (![0, q' 0, q' 1], ![1, 0, 0]) ∈ h3Tube (Metric.ball q_s_raw rV_s) rZ_s rTh_s :=
        s33b2b1a1_h3Tube_lam0_mem hq'Ball hrZs hrThs one_ne_zero
      obtain ⟨t_s, ht_s, hPhiBarEq⟩ := (hStSFib _ hpbarIn).2.2.2.2.2.2.1 _ ⟨hTs', rfl, rfl, rfl, one_ne_zero⟩
      have hPhiBarEq' : phi_st_bar (h4ConjParamV1 p) (![0, q' 0, q' 1], ![1, 0, 0]) =
          f1ContactToPhase (conjVec (Φ p y_q)) t_s := by
        have hBase' : (h3BaseQ ((![0, q' 0, q' 1], ![1, 0, 0]) : F1PhasePt) 0,
            h3BaseQ ((![0, q' 0, q' 1], ![1, 0, 0]) : F1PhasePt) 1) = (q' 0, q' 1) := rfl
        rw [hBase', (hXs _ hpbarIn).2, hCoordQ'] at hPhiBarEq; exact hPhiBarEq
      have hPhiSymEq : g5ConjPhasePt (Φ_sym p (phi_st p (![0, q 0, q 1], ![1, 0, 0]))) =
          f1ContactToPhase (conjVec (Φ p y_q)) (star ((c p y_q)⁻¹ * t_y)) := by
        rw [hPhiY']
        have hPC := s33b2b1a1_p2c_c2p y_q t_y ht_y
        refine Prod.ext (funext fun l => by
          fin_cases l
          · change star (Φ p (f1PhaseToContact (f1ContactToPhase y_q t_y)) 0) = conjVec (Φ p y_q) 0
            rw [hPC]; rfl
          · change star (Φ p (f1PhaseToContact (f1ContactToPhase y_q t_y)) 1) = conjVec (Φ p y_q) 1
            rw [hPC]; rfl
          · change star (Φ p (f1PhaseToContact (f1ContactToPhase y_q t_y)) 4) = conjVec (Φ p y_q) 4
            rw [hPC]; rfl)
          (funext fun l => by
            fin_cases l
            · change star ((c p (f1PhaseToContact (f1ContactToPhase y_q t_y)))⁻¹ * t_y) = star ((c p y_q)⁻¹ * t_y)
              rw [hPC]
            · change star ((c p (f1PhaseToContact (f1ContactToPhase y_q t_y)))⁻¹ * t_y *
                  Φ p (f1PhaseToContact (f1ContactToPhase y_q t_y)) 2) =
                star ((c p y_q)⁻¹ * t_y) * conjVec (Φ p y_q) 2
              rw [hPC, star_mul']; rfl
            · change star ((c p (f1PhaseToContact (f1ContactToPhase y_q t_y)))⁻¹ * t_y *
                  Φ p (f1PhaseToContact (f1ContactToPhase y_q t_y)) 3) =
                star ((c p y_q)⁻¹ * t_y) * conjVec (Φ p y_q) 3
              rw [hPC, star_mul']; rfl)
      let lam_u : ℂ := star ((c p y_q)⁻¹ * t_y) / t_s
      have hlam_ne : lam_u ≠ 0 := div_ne_zero (star_ne_zero.mpr (mul_ne_zero (inv_ne_zero hcNeY) ht_y)) ht_s
      have hScaled : g5ConjPhasePt (Φ_sym p (phi_st p (![0, q 0, q 1], ![1, 0, 0]))) =
          ((phi_st_bar (h4ConjParamV1 p) (![0, q' 0, q' 1], ![1, 0, 0])).1,
            lam_u • (phi_st_bar (h4ConjParamV1 p) (![0, q' 0, q' 1], ![1, 0, 0])).2) := by
        rw [hPhiSymEq, hPhiBarEq']
        refine Prod.ext rfl (funext fun l => by
          fin_cases l
          · change star ((c p y_q)⁻¹ * t_y) = lam_u * t_s
            exact (div_mul_cancel₀ _ ht_s).symm
          · change star ((c p y_q)⁻¹ * t_y) * conjVec (Φ p y_q) 2 = lam_u * (t_s * conjVec (Φ p y_q) 2)
            rw [← mul_assoc, div_mul_cancel₀ _ ht_s]
          · change star ((c p y_q)⁻¹ * t_y) * conjVec (Φ p y_q) 3 = lam_u * (t_s * conjVec (Φ p y_q) 3)
            rw [← mul_assoc, div_mul_cancel₀ _ ht_s])
      have hInUs : g5ConjPhasePt (Φ_sym p (phi_st p (![0, q 0, q 1], ![1, 0, 0]))) ∈ U_s := by
        rw [hScaled]
        exact hUsC _ ((hStSFib _ hpbarIn).1 hTs') lam_u hlam_ne
      have hInvEq : phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (Φ_sym p (phi_st p (![0, q 0, q 1], ![1, 0, 0])))) =
          (![0, q' 0, q' 1], ![lam_u, 0, 0]) := by
        rw [hScaled, (hStSFib _ hpbarIn).2.2.2.2.1 _ ((hStSFib _ hpbarIn).1 hTs') lam_u hlam_ne,
          (hStSFib _ hpbarIn).2.1 _ hTs']
        exact Prod.ext rfl (funext fun l => by fin_cases l <;> simp)
      refine ⟨q', hq'Ball, star lam_u, star_ne_zero.mpr hlam_ne,
        s33b2b1a1_h2ConicTube_mono hrpre_lt.le hMemPre, hInUs, ?_, fun hp0 hqt => ?_⟩
      · rw [hInvEq]; refine Prod.ext (funext fun l => by fin_cases l <;> simp) (funext fun l => by fin_cases l <;> simp)
      · have hEqU : conjVec (Φ p y_q) = u_s := by
          have hyq_eq : y_q = y_s := by simp only [y_q, y_s, hp0, hqt]
          rw [hp0, hyq_eq, hΦAt0, s33b2b1a1_conjVec_invol]
        have hpbar_eq : h4ConjParamV1 p = p₀bar := by rw [hp0]
        have hSameQ0 : AtlasSame (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).OY
            (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).phiY
            ((O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).Q 0 σ_s.1 σ_s.2 (q' 0, q' 1))
            ((O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).Q 0 σ_s.1 σ_s.2 (q_s_raw 0, q_s_raw 1)) := by
          have h1 := s33b2b1a1_atlasSame_trans hAtBar (s33b2b1a1_atlasSame_symm hAtBar (hSkyBarAt.1 _ _ _ _ _ _ hP1q')) hQBarSame
          have h2 : AtlasSame (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).OY
              (O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).phiY (j, u_s)
              ((O (h4ConjParamV1 p).1 (h4ConjParamV1 p).2).Q 0 σ_s.1 σ_s.2 (q_s_raw 0, q_s_raw 1)) := by
            rw [hpbar_eq]
            exact s33b2b1a1_atlasSame_symm (by rwa [hpbar_eq] at hAtBar) ⟨hInBar0, rfl⟩
          exact s33b2b1a1_atlasSame_trans hAtBar (by simpa only [hEqU] using h1) h2
        have hEqPair := s33b2b1a1_p1p1Same_eq (hSkyBarAt.2.1.1 _ _ _ _ _ _ hSameQ0)
        ext l; fin_cases l
        · exact congrArg Prod.fst hEqPair
        · exact congrArg Prod.snd hEqPair
    -- Verify the hypotheses of `hRaw` (`s3-3b2a1b`)
    have hTsubTube : h3Tube (Metric.ball q_t rV_sub) rZ_t rTh_t ⊆ h3Tube (Metric.ball q_t rV_t) rZ_t rTh_t :=
      s33b2b1a1_h3Tube_mono hVsubSub le_rfl le_rfl
    obtain ⟨q0', _, t0_out, ht0_out, h0Tgt, h0Us, h0Eq, h0Id⟩ :=
      hLam0Map p₀ hp0w q_t (Metric.mem_ball_self hrVsub)
    have hq0'_eq : q0' = q_s_raw := h0Id rfl rfl
    have hUJtSubQ : U_J_tgt ⊆ U_inv_q := (s33b2b1a1_h2ConicTube_mono hr_ov_le).trans hTubeInQ.1
    have hUJsSubQ : U_J_src ⊆ U_rev_q := (s33b2b1a1_h2ConicTube_mono hr_tgt_bar_le).trans hTubeInQ.2.2.1
    obtain ⟨Ω', V_t', V_s', rZ_t', rTh_t', rZ_s', rTh_s', χ, χInv, lam, J, A, AInv, hRes⟩ :=
      hRaw p₀ Ω_work (Metric.ball q_t rV_sub) q_t rZ_t rTh_t U_t phi_st phiInv_st straight straightInv
        (Metric.ball q_s_raw rV_s) q_s_raw rZ_s rTh_s U_s phi_st_bar phiInv_st_bar straight_bar straightInv_bar
        U_J_src U_J_tgt Φ_sym ΦInv_sym kQ kInv
        hΩwO hp0w Metric.isOpen_ball (Metric.mem_ball_self hrVsub) hrZt hrTht hUtO hUtC hUtSec
        (hStTAn.mono (Set.prod_mono hΩwSub hTsubTube)) (hStTInvAn.mono (Set.prod_mono hΩwSub Subset.rfl))
        (fun p hp => by
          have hF := hStTFib p (hΩwSub hp)
          exact ⟨fun q hq => hF.1 (hTsubTube hq), fun q hq => hF.2.1 q (hTsubTube hq), hF.2.2.1,
            fun q hq => hF.2.2.2.1 q (hTsubTube hq), hF.2.2.2.2.1, fun q hq => hF.2.2.2.2.2.1 q (hTsubTube hq),
            s33b2b1a1_sheaf_restrict hF.2.2.2.2.2.2.2.1 Subset.rfl hTsubTube,
            s33b2b1a1_sheaf_restrict hF.2.2.2.2.2.2.2.2.1 hTsubTube (fun z hz => ⟨hz.1, hTsubTube hz.2⟩),
            fun V1 h1 h2 h3 => hF.2.2.2.2.2.2.2.2.2.1 V1 h1 h2 (h3.trans (fun z hz => ⟨hz.1, hTsubTube hz.2⟩)),
            fun V2 h1 h2 h3 => hF.2.2.2.2.2.2.2.2.2.2 V2 h1 h2 (h3.trans hTsubTube)⟩)
        (fun l => s33b2b1a1_f4Family_restrict (hStTCoord l) hΩwO hΩwSub
          (s33b2b1a1_h3Tube_open Metric.isOpen_ball rZ_t rTh_t) (s33b2b1a1_h3Tube_conic _ _ _) hTsubTube)
        Metric.isOpen_ball (Metric.mem_ball_self hrVs) hrZs hrThs hUsO hUsC hUsSec
        (hStSAn.mono (Set.prod_mono hΩwBarSub Subset.rfl)) (hStSInvAn.mono (Set.prod_mono hΩwBarSub Subset.rfl))
        (fun pbar hpbar => by
          have hF := hStSFib pbar (hΩwBarSub hpbar)
          exact ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1,
            hF.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2⟩)
        (fun l => s33b2b1a1_f4Family_restrict (hStSCoord l) (hΩwO.preimage s33b2b1a1_conjParam_cont) hΩwBarSub
          (s33b2b1a1_h3Tube_open Metric.isOpen_ball rZ_s rTh_s) (s33b2b1a1_h3Tube_conic _ _ _) Subset.rfl)
        (s33b2b1a1_h2ConicTube_open (conjVec u_s) r_tgt_bar) (s33b2b1a1_h2ConicTube_conic (conjVec u_s) r_tgt_bar)
        (fun _ h => h.1)
        (s33b2b1a1_h2ConicTube_open y_s r_ov) (s33b2b1a1_h2ConicTube_conic y_s r_ov) (fun _ h => h.1)
        hΦSymAn hΦInvSymAn
        (fun p hp => by
          have hpIn := hΩwSub hp
          have hPP := hΦProps p hpIn
          have hkF := hkQFib p hpIn
          have hMapsF : Set.MapsTo (Φ_sym p) U_J_tgt U_J_src := fun q hq => by
            rw [s33b2b1a1_h2ConicTube_mem_iff] at hq ⊢
            have hy0 := Metric.ball_subset_ball hr_ov_le hq.2
            have hcNe := (hPP.2.2.1 _ hy0).2.1
            have ht' : (c p (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hcNe) hq.1
            refine ⟨ht', ?_⟩
            have hPC : f1PhaseToContact (Φ_sym p q) = Φ p (f1PhaseToContact q) :=
              s33b2b1a1_p2c_c2p (Φ p (f1PhaseToContact q)) ((c p (f1PhaseToContact q))⁻¹ * q.2 0) ht'
            rw [hPC, Metric.mem_ball, ← s33b2b1a1_conjVec_dist, s33b2b1a1_conjVec_invol]
            exact Metric.mem_ball.mp (hPP.1 _ hq.2)
          have hLeft : ∀ q ∈ U_J_tgt, ΦInv_sym p (Φ_sym p q) = q := fun q hq => by
            rw [s33b2b1a1_h2ConicTube_mem_iff] at hq
            have hy0 := Metric.ball_subset_ball hr_ov_le hq.2
            have hcNe := (hPP.2.2.1 _ hy0).2.1
            have ht' : (c p (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hcNe) hq.1
            have hPC : f1PhaseToContact (Φ_sym p q) = Φ p (f1PhaseToContact q) :=
              s33b2b1a1_p2c_c2p (Φ p (f1PhaseToContact q)) ((c p (f1PhaseToContact q))⁻¹ * q.2 0) ht'
            have hInvY : conjVec (Φ_bar (h4ConjParamV1 p) (conjVec (Φ p (f1PhaseToContact q)))) = f1PhaseToContact q :=
              (hPP.2.2.1 _ hy0).2.2.2
            have hT : ((c p (f1PhaseToContact q))⁻¹)⁻¹ * ((c p (f1PhaseToContact q))⁻¹ * q.2 0) = q.2 0 := by
              rw [inv_inv, mul_inv_cancel_left₀ hcNe]
            simp only [ΦInv_sym, f1ContactSymplect, hPC, hInvY]
            have hQ2 : (Φ_sym p q).2 0 = (c p (f1PhaseToContact q))⁻¹ * q.2 0 := rfl
            rw [hQ2, hT]; exact s33b2b1a1_c2p_p2c q hq.1
          have hRight : ∀ z ∈ U_J_src, Φ_sym p (ΦInv_sym p z) = z := fun z hz => by
            rw [s33b2b1a1_h2ConicTube_mem_iff] at hz
            have hU : conjVec (f1PhaseToContact z) ∈ Metric.ball u_s r_tgt_bar := by
              rw [Metric.mem_ball, ← s33b2b1a1_conjVec_dist, s33b2b1a1_conjVec_invol]; exact Metric.mem_ball.mp hz.2
            have hY0 := hPP.2.1 _ hU
            have hcNe := (hPP.2.2.1 _ hY0).2.1
            have ht' : ((c p (conjVec (Φ_bar (h4ConjParamV1 p) (conjVec (f1PhaseToContact z)))))⁻¹)⁻¹ * z.2 0 ≠ 0 := by
              rw [inv_inv]; exact mul_ne_zero hcNe hz.1
            have hPC : f1PhaseToContact (ΦInv_sym p z) = conjVec (Φ_bar (h4ConjParamV1 p) (conjVec (f1PhaseToContact z))) :=
              s33b2b1a1_p2c_c2p _ _ ht'
            have hFwdW : Φ p (conjVec (Φ_bar (h4ConjParamV1 p) (conjVec (f1PhaseToContact z)))) = f1PhaseToContact z := by
              have h1 := hPP.2.2.2 _ (Metric.ball_subset_ball hr_tgt_bar_le hU)
              rw [← s33b2b1a1_conjVec_invol (Φ p _), h1, s33b2b1a1_conjVec_invol]
            have hT : (c p (conjVec (Φ_bar (h4ConjParamV1 p) (conjVec (f1PhaseToContact z)))))⁻¹ *
                (((c p (conjVec (Φ_bar (h4ConjParamV1 p) (conjVec (f1PhaseToContact z)))))⁻¹)⁻¹ * z.2 0) = z.2 0 := by
              rw [inv_inv, inv_mul_cancel_left₀ hcNe]
            simp only [Φ_sym, f1ContactSymplect, hPC, hFwdW]
            have hZ2 : (ΦInv_sym p z).2 0 =
                ((c p (conjVec (Φ_bar (h4ConjParamV1 p) (conjVec (f1PhaseToContact z)))))⁻¹)⁻¹ * z.2 0 := rfl
            rw [hZ2, hT]; exact s33b2b1a1_c2p_p2c z hz.1
          have hΦd : DifferentiableOn ℂ (Φ p) (Metric.ball y_s r_ov) := fun y hy =>
            (AnalyticAt.comp (g := fun x : H1PassiveParameterV1 k × P9Pt => Φ x.1 x.2)
              (f := fun y : P9Pt => (p, y)) (hΦAn (p, y) ⟨hpIn, Metric.ball_subset_ball hr_ov_le hy⟩)
              (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt
          have hcd : DifferentiableOn ℂ (c p) (Metric.ball y_s r_ov) := fun y hy =>
            (AnalyticAt.comp (g := fun x : H1PassiveParameterV1 k × P9Pt => c x.1 x.2)
              (f := fun y : P9Pt => (p, y)) (hcAn (p, y) ⟨hpIn, Metric.ball_subset_ball hr_ov_le hy⟩)
              (analyticAt_const.prod analyticAt_id)).differentiableAt.differentiableWithinAt
          have hΦSymCont : ContinuousOn (Φ_sym p) U_J_tgt := fun q hq =>
            (AnalyticAt.comp (g := fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_sym x.1 x.2)
              (f := fun q : F1PhasePt => (p, q)) (hΦSymAn (p, q) ⟨hp, hq⟩)
              (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt
          have hΦInvCont : ContinuousOn (ΦInv_sym p) U_J_src := fun z hz =>
            (AnalyticAt.comp (g := fun x : H1PassiveParameterV1 k × F1PhasePt => ΦInv_sym x.1 x.2)
              (f := fun z : F1PhasePt => (p, z)) (hΦInvSymAn (p, z) ⟨hp, hz⟩)
              (analyticAt_const.prod analyticAt_id)).continuousAt.continuousWithinAt
          exact ⟨hMapsF, hLeft, hRight, fun q _ t ht => hB1a0.2.1.2.2.1 q t ht, fun z _ t ht => hB1a0.2.1.2.2.1 z t ht,
            fun q hq v => hB1a0.2.1.2.2.2 hΦd hcd (fun y hy => (hPP.2.2.1 y (Metric.ball_subset_ball hr_ov_le hy)).2.1)
              (fun y hy => (hPP.2.2.1 y (Metric.ball_subset_ball hr_ov_le hy)).2.2.1) q hq v,
            s33b2b1a1_sheaf_restrict hkF.1 (hUJsSubQ.trans hTubeInQ.2.2.2) (hUJtSubQ.trans hTubeInQ.2.1),
            s33b2b1a1_sheaf_restrict hkF.2.1 (hUJtSubQ.trans hTubeInQ.2.1) (Set.inter_subset_left.trans hUJsSubQ),
            fun V1 h1 h2 h3 m P hP => hkF.2.2.1 V1 (U_J_tgt ∩ Φ_sym p ⁻¹' V1) V1
              h1 h2 ((h3.trans Set.inter_subset_left).trans (hUJsSubQ.trans hTubeInQ.2.2.2))
              (hΦSymCont.isOpen_inter_preimage (s33b2b1a1_h2ConicTube_open y_s r_ov) h1)
              (fun q ⟨hq1, hq2⟩ t ht => ⟨s33b2b1a1_h2ConicTube_conic y_s r_ov q hq1 t ht,
                by change f1ContactSymplect (Φ p) (c p) (q.1, t • q.2) ∈ V1; rw [hB1a0.2.1.2.2.1 q t ht]; exact h2 _ hq2 t ht⟩)
              (Set.inter_subset_left.trans (hUJtSubQ.trans hTubeInQ.2.1))
              h1 h2 ((h3.trans Set.inter_subset_left).trans hUJsSubQ) Subset.rfl
              (fun _ hq => hq.2)
              (fun z hz => ⟨(h3 hz).2, by
                change Φ_sym p (ΦInv_sym p z) ∈ V1; rw [hRight z (h3 hz).1]; exact hz⟩) m P hP,
            fun V2 h1 h2 h3 m Q hQ => hkF.2.2.2 V2 (U_J_src ∩ ΦInv_sym p ⁻¹' V2) V2
              h1 h2 (h3.trans (hUJtSubQ.trans hTubeInQ.2.1))
              (hΦInvCont.isOpen_inter_preimage (s33b2b1a1_h2ConicTube_open (conjVec u_s) r_tgt_bar) h1)
              (fun z ⟨hz1, hz2⟩ t ht => ⟨s33b2b1a1_h2ConicTube_conic (conjVec u_s) r_tgt_bar z hz1 t ht,
                by
                  change f1ContactSymplect (fun w => conjVec (Φ_bar (h4ConjParamV1 p) (conjVec w)))
                    (fun w => (c p (conjVec (Φ_bar (h4ConjParamV1 p) (conjVec w))))⁻¹) (z.1, t • z.2) ∈ V2
                  rw [hB1a0.2.1.2.2.1 z t ht]; exact h2 _ hz2 t ht⟩)
              (Set.inter_subset_left.trans hUJsSubQ)
              h1 h2 (h3.trans hUJtSubQ) Subset.rfl
              (fun _ hz => hz.2)
              (fun q hq => ⟨hMapsF (h3 hq), by
                change ΦInv_sym p (Φ_sym p q) ∈ V2; rw [hLeft q (h3 hq)]; exact hq⟩) m Q hQ⟩)
        (fun l => hkQAn Ω_work U_J_src U_J_tgt 0 (fun _ => f1ZCoordY l) hΩwO hΩwSub
          (s33b2b1a1_h2ConicTube_open (conjVec u_s) r_tgt_bar) (s33b2b1a1_h2ConicTube_conic (conjVec u_s) r_tgt_bar)
          (hUJsSubQ.trans hTubeInQ.2.2.2) (s33b2b1a1_h2ConicTube_open y_s r_ov) (s33b2b1a1_h2ConicTube_conic y_s r_ov)
          (hUJtSubQ.trans hTubeInQ.2.1)
          (fun p hp q hq => by
            rw [s33b2b1a1_h2ConicTube_mem_iff] at hq ⊢
            have hPP := hΦProps p (hΩwSub hp)
            have hcNe := (hPP.2.2.1 _ (Metric.ball_subset_ball hr_ov_le hq.2)).2.1
            have ht' : (c p (f1PhaseToContact q))⁻¹ * q.2 0 ≠ 0 := mul_ne_zero (inv_ne_zero hcNe) hq.1
            refine ⟨ht', ?_⟩
            have hPC : f1PhaseToContact (Φ_sym p q) = Φ p (f1PhaseToContact q) :=
              s33b2b1a1_p2c_c2p (Φ p (f1PhaseToContact q)) ((c p (f1PhaseToContact q))⁻¹ * q.2 0) ht'
            rw [hPC, Metric.mem_ball, ← s33b2b1a1_conjVec_dist, s33b2b1a1_conjVec_invol]
            exact Metric.mem_ball.mp (hPP.1 _ hq.2))
          (hB1a0.2.2.1 Ω_work U_J_src hΩwO (s33b2b1a1_h2ConicTube_open (conjVec u_s) r_tgt_bar)
            (s33b2b1a1_h2ConicTube_conic (conjVec u_s) r_tgt_bar) l))
        h0Tgt h0Us (by have h2 := congrArg Prod.snd h0Eq; dsimp only at h2 ⊢; rw [h2]; exact ht0_out)
        (by dsimp only; rw [h0Eq, hq0'_eq]; ext l; fin_cases l <;> rfl)
        (fun p hp q hq _ _ => by
          obtain ⟨q', _, _, _, _, _, hEq, _⟩ := hLam0Map p hp q hq
          have h1 := congrArg Prod.fst hEq; have h2 := congrArg Prod.snd hEq
          dsimp only at h1 h2 ⊢; rw [h1, h2]; exact ⟨rfl, rfl, rfl⟩)
    refine ⟨Ω', V_t', V_s', rZ_t', rTh_t', rZ_s', rTh_s', χ, χInv, lam, J, A, AInv,
      hRes.1, hRes.2.1, hRes.2.2.1.trans hΩwSub, hRes.2.2.2.1, hRes.2.2.2.2.1, hRes.2.2.2.2.2.1,
      hRes.2.2.2.2.2.2.1.trans hVsubSub, hRes.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.1,
      hRes.2.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.2.2.1,
      hRes.2.2.2.2.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      fun p hp =>
        let hF := hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 p hp
        ⟨hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, fun z hz => (hF.2.2.2.2.2 z hz).2.2.2⟩,
      hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hRes.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
