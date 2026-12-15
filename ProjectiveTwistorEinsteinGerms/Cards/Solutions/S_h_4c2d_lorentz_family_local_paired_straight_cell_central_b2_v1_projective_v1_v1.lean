module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_paired_straight_cell_central_b2_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_ball_and_symplect_central_b2_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_one_dir_raw_and_iso_central_b2_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_paired_raw_cell_central_b2_v1_projective_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! # Proof of S3 Helper S3.3b2b1a (`S_h_4c2d_lorentz_family_local_paired_straight_cell_central_b2_v1_projective_v1_v1`)
Proves `T_h_4c2d_lorentz_family_local_paired_straight_cell_central_b2_v1_projective_v1` from `s3-3b2b1a0`, `s3-3b2b1a1`,
and `s3-3b2b1a2` (local paired raw cell). -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Small Utilities -/

private def s33b2b1a_conjAng (q : H3ModQ) : H3ModQ := ![star (q 1), star (q 0)]

private lemma s33b2b1a_conjVec_invol {m : ℕ} (v : Fin m → ℂ) : conjVec (conjVec v) = v :=
  funext fun l => star_star (v l)

private lemma s33b2b1a_conjVec_cont {m : ℕ} : Continuous (conjVec (N := m)) :=
  continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l)

private lemma s33b2b1a_conjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (s33b2b1a_conjVec_invol p.1) (star_star p.2)

private lemma s33b2b1a_conjParam_cont {k : ℕ} : Continuous (h4ConjParamV1 (k := k)) :=
  (s33b2b1a_conjVec_cont.comp continuous_fst).prodMk (Complex.continuous_conj.comp continuous_snd)

private lemma s33b2b1a_conjAng_cont : Continuous s33b2b1a_conjAng :=
  continuous_pi fun l => by
    fin_cases l
    · exact Complex.continuous_conj.comp (continuous_apply 1)
    · exact Complex.continuous_conj.comp (continuous_apply 0)

private lemma s33b2b1a_conjAng_invol (q : H3ModQ) : s33b2b1a_conjAng (s33b2b1a_conjAng q) = q := by
  ext l; fin_cases l <;> simp [s33b2b1a_conjAng]

private lemma s33b2b1a_sym_open {k : ℕ} (p₀ : H1PassiveParameterV1 k)
    (S : Set (H1PassiveParameterV1 k)) (hSo : IsOpen S) (hp₀ : p₀ ∈ S) :
    ∃ Ω : Set (H1PassiveParameterV1 k),
      IsOpen Ω ∧ p₀ ∈ Ω ∧ Ω ⊆ S ∧ (h4ConjParamV1 p₀ = p₀ → h4ConjParamV1 ⁻¹' Ω = Ω) := by
  by_cases h : h4ConjParamV1 p₀ = p₀
  · exact ⟨S ∩ h4ConjParamV1 ⁻¹' S, hSo.inter (hSo.preimage s33b2b1a_conjParam_cont),
      ⟨hp₀, by simpa [Set.mem_preimage, h] using hp₀⟩, fun _ hp => hp.1,
      fun _ => by ext p; simp [Set.mem_preimage, s33b2b1a_conjParam_invol, and_comm]⟩
  · exact ⟨S, hSo, hp₀, subset_rfl, fun h' => (h h').elim⟩

private lemma s33b2b1a_p9ToH2_dist (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  have h1 : ∀ v : P9Pt, ‖p9ToH2Pt v‖ = ‖v‖ := fun v => by
    rw [show ‖p9ToH2Pt v‖ = max ‖v 0‖ (max (max ‖v 1‖ ‖v 4‖) (max ‖v 2‖ ‖v 3‖)) by
          simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ],
        show ‖v‖ = max ‖v 0‖ (max ‖v 1‖ (max ‖v 2‖ (max ‖v 3‖ ‖v 4‖))) by
          simp [Pi.norm_def, Fin.univ_succ]]
    simp only [max_assoc]; congr 1; ac_rfl
  rw [dist_eq_norm, ← h1 (x - y),
    show p9ToH2Pt (x - y) = p9ToH2Pt x - p9ToH2Pt y from
      Prod.ext rfl (Prod.ext (funext fun l => by fin_cases l <;> rfl) (funext fun l => by fin_cases l <;> rfl))]

private lemma s33b2b1a_h2ConicTube_mem_iff (y₀ : P9Pt) (r : ℝ) (q : F1PhasePt) :
    q ∈ h2ConicTube (p9ToH2Pt y₀) r ↔ q.2 0 ≠ 0 ∧ f1PhaseToContact q ∈ Metric.ball y₀ r := by
  simp only [h2ConicTube, Metric.mem_ball, s33b2b1a_p9ToH2_dist]; rfl

private lemma s33b2b1a_h2ConicTube_open (y₀ : P9Pt) (r : ℝ) : IsOpen (h2ConicTube (p9ToH2Pt y₀) r) := by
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
    ext q; exact s33b2b1a_h2ConicTube_mem_iff y₀ r q
  rw [hEq]; exact hC.isOpen_inter_preimage hO0 Metric.isOpen_ball

private lemma s33b2b1a_h2ConicTube_conic (y₀ : P9Pt) (r : ℝ) : f1IsConic (h2ConicTube (p9ToH2Pt y₀) r) := by
  intro q hq c hc
  rw [s33b2b1a_h2ConicTube_mem_iff] at hq ⊢
  refine ⟨mul_ne_zero hc hq.1, ?_⟩
  have hEq : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
    ext l; fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
  rw [hEq]; exact hq.2

private lemma s33b2b1a_h2ConicTube_mono {y₀ : P9Pt} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    h2ConicTube (p9ToH2Pt y₀) r₁ ⊆ h2ConicTube (p9ToH2Pt y₀) r₂ := fun _ ⟨h0, hr⟩ => ⟨h0, hr.trans_le h⟩

private lemma s33b2b1a_conjPhaseSet_open {U : Set F1PhasePt} (hUo : IsOpen U) : IsOpen (f1ConjPhaseSet U) :=
  hUo.preimage ((s33b2b1a_conjVec_cont.comp continuous_fst).prodMk (s33b2b1a_conjVec_cont.comp continuous_snd))

private lemma s33b2b1a_conjPhaseSet_conic {U : Set F1PhasePt} (hUc : f1IsConic U) : f1IsConic (f1ConjPhaseSet U) := by
  intro q hq c hc
  have h1 := hUc _ hq (star c) (star_ne_zero.mpr hc)
  have hEq : (conjVec q.1, star c • conjVec q.2) = (conjVec q.1, conjVec (c • q.2)) :=
    Prod.ext rfl (funext fun l => by simp [conjVec, star_mul'])
  rwa [hEq] at h1

private lemma s33b2b1a_h3Tube_mono {V₁ V₂ : Set H3ModQ} {rZ₁ rZ₂ rTh₁ rTh₂ : ℝ}
    (hV : V₁ ⊆ V₂) (hZ : rZ₁ ≤ rZ₂) (hTh : rTh₁ ≤ rTh₂) :
    h3Tube V₁ rZ₁ rTh₁ ⊆ h3Tube V₂ rZ₂ rTh₂ :=
  fun _ ⟨h0, hv, hz, h1, h2⟩ => ⟨h0, hV hv, hz.trans_le hZ, h1.trans_le hTh, h2.trans_le hTh⟩

private lemma s33b2b1a_h3Tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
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

private lemma s33b2b1a_h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) : f1IsConic (h3Tube V rZ rTh) := by
  intro q ⟨h0, hv, hz, h1, h2⟩ c hc
  refine ⟨mul_ne_zero hc h0, hv, hz, ?_, ?_⟩
  · simpa [mul_div_mul_left _ _ hc] using h1
  · simpa [mul_div_mul_left _ _ hc] using h2

private lemma s33b2b1a_h3Tube_lam0_mem {V : Set H3ModQ} {q : H3ModQ} {rZ rTh : ℝ} {t : ℂ}
    (hq : q ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) (ht : t ≠ 0) :
    ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTh := by
  refine ⟨ht, ?_, by simpa using hrZ, by simpa using hrTh, by simpa using hrTh⟩
  have hEq : h3BaseQ ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) = q := by ext l; fin_cases l <;> rfl
  rwa [hEq]

private lemma s33b2b1a_sheaf_restrict {U1 U2 V1 V2 : Set F1PhasePt} {op : F1ZSym → F1ZSym}
    {φ : F1PhasePt → F1PhasePt} (hS : f1IsSheafLocalOpMap U1 U2 op φ)
    (hV1sub : V1 ⊆ U1) (hV2sub : V2 ⊆ U2) :
    f1IsSheafLocalOpMap V1 V2 op φ :=
  fun W1 W2 hW1o hW1c hW1s hW2o hW2c hW2s hWM =>
    hS W1 W2 hW1o hW1c (hW1s.trans hV1sub) hW2o hW2c (hW2s.trans hV2sub) hWM

private lemma s33b2b1a_f4Family_restrict {k : ℕ} {m : ℤ} {Ω₁ Ω₂ : Set (H1PassiveParameterV1 k)}
    {U₁ U₂ : Set F1PhasePt} {P : H1PassiveParameterV1 k → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω₁ U₁ P) (hΩ₂o : IsOpen Ω₂) (hΩsub : Ω₂ ⊆ Ω₁)
    (hU₂o : IsOpen U₂) (hU₂c : f1IsConic U₂) (hUsub : U₂ ⊆ U₁) :
    f4FamilyIsAnalytic m Ω₂ U₂ P :=
  ⟨⟨hΩ₂o, hU₂o, hU₂c,
    fun μ hμ r hr q hq => hP.1.2.2.2.1 μ (hΩsub hμ) r hr q (hUsub hq),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono (Set.prod_mono hΩsub hUsub),
      fun μ hμ q hq c hc => (hP.1.2.2.2.2 r).2 μ (hΩsub hμ) q (hUsub hq) c hc⟩⟩,
   fun S K hSc hSs hKc hKs => hP.2 S K hSc (hSs.trans hΩsub) hKc (hKs.trans hUsub)⟩

private lemma s33b2b1a_p2c_c2p (y : P9Pt) (t : ℂ) (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext l; fin_cases l
  · rfl
  · rfl
  · change (t * y 2) / t = y 2; exact mul_div_cancel_left₀ (y 2) ht
  · change (t * y 3) / t = y 3; exact mul_div_cancel_left₀ (y 3) ht
  · rfl

private lemma s33b2b1a_g5_symplect {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ} {y u : P9Pt} {t0 t0s : ℂ}
    (ht0 : t0 ≠ 0) (ht0s : t0s ≠ 0) (hΦ : Φ y = conjVec u) :
    g5ConjPhasePt (f1ContactSymplect Φ c (f1ContactToPhase y t0)) =
      ((f1ContactToPhase u t0s).1, (star ((c y)⁻¹ * t0) / t0s) • (f1ContactToPhase u t0s).2) := by
  have hPC := s33b2b1a_p2c_c2p y t0 ht0
  refine Prod.ext (funext fun l => by
    fin_cases l
    · change star (Φ (f1PhaseToContact (f1ContactToPhase y t0)) 0) = u 0
      rw [hPC, hΦ]; simp [conjVec]
    · change star (Φ (f1PhaseToContact (f1ContactToPhase y t0)) 1) = u 1
      rw [hPC, hΦ]; simp [conjVec]
    · change star (Φ (f1PhaseToContact (f1ContactToPhase y t0)) 4) = u 4
      rw [hPC, hΦ]; simp [conjVec])
    (funext fun l => by
      fin_cases l
      · change star ((c (f1PhaseToContact (f1ContactToPhase y t0)))⁻¹ * t0) = (star ((c y)⁻¹ * t0) / t0s) * t0s
        rw [hPC, div_mul_cancel₀ _ ht0s]
      · change star ((c (f1PhaseToContact (f1ContactToPhase y t0)))⁻¹ * t0 * Φ (f1PhaseToContact (f1ContactToPhase y t0)) 2) =
          (star ((c y)⁻¹ * t0) / t0s) * (t0s * u 2)
        rw [hPC, hΦ, star_mul', ← mul_assoc, div_mul_cancel₀ _ ht0s]; simp [conjVec]
      · change star ((c (f1PhaseToContact (f1ContactToPhase y t0)))⁻¹ * t0 * Φ (f1PhaseToContact (f1ContactToPhase y t0)) 3) =
          (star ((c y)⁻¹ * t0) / t0s) * (t0s * u 3)
        rw [hPC, hΦ, star_mul', ← mul_assoc, div_mul_cancel₀ _ ht0s]; simp [conjVec])

private lemma s33b2b1a_ball_radius_le {q : H3ModQ} {r₁ r₂ : ℝ} (hr₂ : 0 < r₂)
    (hSub : Metric.ball q r₁ ⊆ Metric.ball q r₂) : r₁ ≤ r₂ := by
  by_contra hlt; push Not at hlt
  have hN : ‖(![1, 0] : H3ModQ)‖ = 1 := by simp [Pi.norm_def, Fin.univ_succ]
  have hMem : q + (r₂ : ℂ) • (![1, 0] : H3ModQ) ∈ Metric.ball q r₁ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg hr₂.le, hN, mul_one]; exact hlt
  have hBad := hSub hMem
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg hr₂.le, hN, mul_one] at hBad
  linarith

private lemma s33b2b1a_hide {P : Prop} (h : ∀ G : Prop, (P → G) → G) : P := h P id

private def s33b2b1a_swapConjPhase (q : F1PhasePt) : F1PhasePt :=
  (![star (q.1 0), star (q.1 2), star (q.1 1)], ![star (q.2 0), star (q.2 2), star (q.2 1)])

private lemma s33b2b1a_shrink_mid_one
    (hB1a0 : T_h_4c2d_lorentz_family_sky_ball_and_symplect_central_b2_v1_projective_v1)
    {k : ℕ} {Ω_raw : Set (H1PassiveParameterV1 k)} {p₀ : H1PassiveParameterV1 k}
    {q_t q_s_raw : H3ModQ} {y_s u_s : P9Pt} {r_0 r_tgt : ℝ}
    {Φ : H1PassiveParameterV1 k → P9Pt → P9Pt} {c : H1PassiveParameterV1 k → P9Pt → ℂ}
    {rV_st rZ_st rTh_st : ℝ}
    {U_st_rev U_st_rev_bar : Set F1PhasePt}
    {phi_st phi_st_bar phiInv_st_bar : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt}
    {V_t1 : Set H3ModQ} {rZ_t1 rTh_t1 : ℝ}
    {χ : H1PassiveParameterV1 k → H3ModQ → H3ModQ} {lam : H1PassiveParameterV1 k → H3ModQ → ℂ}
    {r_mod rZ_mod rTh_mod r_mod_bar rZ_mod_bar rTh_mod_bar : ℝ}
    (hΩrawO : IsOpen Ω_raw) (hp0raw : p₀ ∈ Ω_raw) (hr0 : 0 < r_0) (hrtgt_lt : r_tgt < r_0)
    (hΦ0 : Φ p₀ y_s = conjVec u_s)
    (hrVst : 0 < rV_st) (hrZst : 0 < rZ_st) (hrThst : 0 < rTh_st)
    (hrmod : 0 < r_mod) (hrZmod : 0 < rZ_mod) (hrThmod : 0 < rTh_mod)
    (hrmodB : 0 < r_mod_bar) (hrZmodB : 0 < rZ_mod_bar) (hrThmodB : 0 < rTh_mod_bar)
    (hqtVt1 : q_t ∈ V_t1) (hrZt1 : 0 < rZ_t1) (hrTht1 : 0 < rTh_t1)
    (hVmodVt1 : Metric.ball q_t r_mod ⊆ V_t1) (hVmodRst : Metric.ball q_t r_mod ⊆ Metric.ball q_t rV_st)
    (hrZmodVt1 : rZ_mod ≤ rZ_t1) (hrThmodVt1 : rTh_mod ≤ rTh_t1)
    (hrZt1le : rZ_t1 ≤ rZ_st) (hrTht1le : rTh_t1 ≤ rTh_st)
    (hΦAn : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => Φ x.1 x.2) (Ω_raw ×ˢ Metric.ball y_s r_0))
    (hcAn : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => c x.1 x.2) (Ω_raw ×ˢ Metric.ball y_s r_0))
    (hcNe : ∀ p ∈ Ω_raw, ∀ y ∈ Metric.ball y_s r_0, c p y ≠ 0)
    (hUrevStSub : U_st_rev ⊆ h2ConicTube (p9ToH2Pt y_s) r_tgt)
    (hUrevStBO : IsOpen U_st_rev_bar) (hUrevStBC : f1IsConic U_st_rev_bar)
    (hPhiStAn : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phi_st x.1 x.2)
      (Ω_raw ×ˢ h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st))
    (hPhiStT0 : phi_st p₀ (![0, q_t 0, q_t 1], ![1, 0, 0]) ∈ U_st_rev ∧
      ∃ t0 : ℂ, t0 ≠ 0 ∧ phi_st p₀ (![0, q_t 0, q_t 1], ![1, 0, 0]) = f1ContactToPhase y_s t0)
    (hPhiStConic : ∀ p ∈ Ω_raw, ∀ pt ∈ h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st, ∀ c' : ℂ, c' ≠ 0 →
      phi_st p (pt.1, c' • pt.2) = ((phi_st p pt).1, c' • (phi_st p pt).2))
    (hPhiStBT0 : phi_st_bar (h4ConjParamV1 p₀) (![0, q_s_raw 0, q_s_raw 1], ![1, 0, 0]) ∈ U_st_rev_bar ∧
      (∃ t0s : ℂ, t0s ≠ 0 ∧ phi_st_bar (h4ConjParamV1 p₀) (![0, q_s_raw 0, q_s_raw 1], ![1, 0, 0]) = f1ContactToPhase u_s t0s) ∧
      (∀ z ∈ U_st_rev_bar, ∀ c' : ℂ, c' ≠ 0 →
        phiInv_st_bar (h4ConjParamV1 p₀) (z.1, c' • z.2) = ((phiInv_st_bar (h4ConjParamV1 p₀) z).1, c' • (phiInv_st_bar (h4ConjParamV1 p₀) z).2)) ∧
      phiInv_st_bar (h4ConjParamV1 p₀) (phi_st_bar (h4ConjParamV1 p₀) (![0, q_s_raw 0, q_s_raw 1], ![1, 0, 0])) = (![0, q_s_raw 0, q_s_raw 1], ![1, 0, 0]))
    (hΦStdAn : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt =>
      s33b2b1a_swapConjPhase (phiInv_st_bar (h4ConjParamV1 x.1) (g5ConjPhasePt (f1ContactSymplect (Φ x.1) (c x.1) (phi_st x.1 x.2)))))
      (Ω_raw ×ˢ h3Tube V_t1 rZ_t1 rTh_t1))
    (hΦStdAt0 : lam p₀ q_t ≠ 0 ∧
      s33b2b1a_swapConjPhase (phiInv_st_bar (h4ConjParamV1 p₀) (g5ConjPhasePt (f1ContactSymplect (Φ p₀) (c p₀) (phi_st p₀ (![0, q_t 0, q_t 1], ![1, 0, 0]))))) =
        (![0, χ p₀ q_t 0, χ p₀ q_t 1], ![lam p₀ q_t * 1, 0, 0]))
    (hΦStdConic : ∀ p ∈ Ω_raw, ∀ pt ∈ h3Tube V_t1 rZ_t1 rTh_t1, ∀ c' : ℂ, c' ≠ 0 →
      s33b2b1a_swapConjPhase (phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (f1ContactSymplect (Φ p) (c p) (phi_st p (pt.1, c' • pt.2))))) =
        ((s33b2b1a_swapConjPhase (phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (f1ContactSymplect (Φ p) (c p) (phi_st p pt))))).1,
          c' • (s33b2b1a_swapConjPhase (phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (f1ContactSymplect (Φ p) (c p) (phi_st p pt))))).2)) :
    χ p₀ q_t = s33b2b1a_conjAng q_s_raw ∧
    ∃ (Ω_m : Set (H1PassiveParameterV1 k)) (r_mid rZ_mid rTh_mid : ℝ),
      IsOpen Ω_m ∧ p₀ ∈ Ω_m ∧ Ω_m ⊆ Ω_raw ∧
      0 < r_mid ∧ r_mid < r_mod ∧ 0 < rZ_mid ∧ rZ_mid ≤ rZ_mod ∧ 0 < rTh_mid ∧ rTh_mid ≤ rTh_mod ∧
      (∀ p ∈ Ω_m, Set.MapsTo (fun pt => s33b2b1a_swapConjPhase (phiInv_st_bar (h4ConjParamV1 p)
        (g5ConjPhasePt (f1ContactSymplect (Φ p) (c p) (phi_st p pt)))))
        (h3Tube (Metric.ball q_t r_mid) rZ_mid rTh_mid)
        (h3Tube (s33b2b1a_conjAng ⁻¹' Metric.ball q_s_raw r_mod_bar) rZ_mod_bar rTh_mod_bar)) ∧
      (∀ p ∈ Ω_m, Set.MapsTo (fun pt => f1ContactSymplect (Φ p) (c p) (phi_st p pt))
        (h3Tube (Metric.ball q_t r_mid) rZ_mid rTh_mid) (f1ConjPhaseSet U_st_rev_bar)) := by
  let Φ_sym : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt := fun p => f1ContactSymplect (Φ p) (c p)
  let Φ_std : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
    fun p pt => s33b2b1a_swapConjPhase (phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (Φ_sym p (phi_st p pt))))
  have hT0 : ((![0, q_t 0, q_t 1], ![1, 0, 0]) : F1PhasePt) ∈ h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st :=
    s33b2b1a_h3Tube_lam0_mem (Metric.mem_ball_self hrVst) hrZst hrThst one_ne_zero
  obtain ⟨t0, ht0, hEqT⟩ := hPhiStT0.2
  obtain ⟨t0s, ht0s, hEqS⟩ := hPhiStBT0.2.1
  have hcNe0 : c p₀ y_s ≠ 0 := hcNe p₀ hp0raw y_s (Metric.mem_ball_self hr0)
  have hScNe : star ((c p₀ y_s)⁻¹ * t0) / t0s ≠ 0 := div_ne_zero (star_ne_zero.mpr (mul_ne_zero (inv_ne_zero hcNe0) ht0)) ht0s
  have hG5 : g5ConjPhasePt (Φ_sym p₀ (phi_st p₀ (![0, q_t 0, q_t 1], ![1, 0, 0]))) =
      ((phi_st_bar (h4ConjParamV1 p₀) (![0, q_s_raw 0, q_s_raw 1], ![1, 0, 0])).1,
        (star ((c p₀ y_s)⁻¹ * t0) / t0s) • (phi_st_bar (h4ConjParamV1 p₀) (![0, q_s_raw 0, q_s_raw 1], ![1, 0, 0])).2) := by
    rw [hEqT, hEqS]; exact s33b2b1a_g5_symplect ht0 ht0s hΦ0
  have hχ0 : χ p₀ q_t = s33b2b1a_conjAng q_s_raw := by
    have hInv := hPhiStBT0.2.2.1 _ hPhiStBT0.1 _ hScNe
    have hLeft := hPhiStBT0.2.2.2
    have hStd0 : Φ_std p₀ (![0, q_t 0, q_t 1], ![1, 0, 0]) =
        (![0, star (q_s_raw 1), star (q_s_raw 0)], ![star (star ((c p₀ y_s)⁻¹ * t0) / t0s), 0, 0]) := by
      dsimp only [Φ_std]; rw [hG5, hInv, hLeft]
      refine Prod.ext (funext fun l => by fin_cases l <;> simp [s33b2b1a_swapConjPhase])
        (funext fun l => by fin_cases l <;> simp [s33b2b1a_swapConjPhase])
    have hEq := hΦStdAt0.2.symm.trans hStd0
    ext l; fin_cases l
    · exact congrArg (fun z : F1PhasePt => z.1 1) hEq
    · exact congrArg (fun z : F1PhasePt => z.1 2) hEq
  obtain ⟨Ω_m1, r_m1, rZ_m1, rTh_m1, hΩm1O, hp0m1, hΩm1s, hrm1, hBm1Sub, hrZm1, hrZm1le, hrThm1, hrThm1le, hMapMid1⟩ :=
    hB1a0.1 (f := Φ_std) hΩrawO hp0raw Metric.isOpen_ball (Metric.mem_ball_self hrmod) hrZmod hrThmod
      (s33b2b1a_h3Tube_open ((Metric.isOpen_ball (x := q_s_raw) (ε := r_mod_bar)).preimage s33b2b1a_conjAng_cont) rZ_mod_bar rTh_mod_bar)
      (s33b2b1a_h3Tube_conic _ _ _)
      (hΦStdAn (p₀, (![0, q_t 0, q_t 1], ![1, 0, 0]))
        ⟨hp0raw, s33b2b1a_h3Tube_lam0_mem hqtVt1 hrZt1 hrTht1 one_ne_zero⟩).continuousAt
      (fun p hp pt hpt => hΦStdConic p hp pt (s33b2b1a_h3Tube_mono hVmodVt1 hrZmodVt1 hrThmodVt1 hpt))
      (by
        have h0 : Φ_std p₀ (![0, q_t 0, q_t 1], ![1, 0, 0]) = (![0, χ p₀ q_t 0, χ p₀ q_t 1], ![lam p₀ q_t * 1, 0, 0]) := hΦStdAt0.2
        rw [h0, mul_one]
        refine s33b2b1a_h3Tube_lam0_mem ?_ hrZmodB hrThmodB hΦStdAt0.1
        simp only [Set.mem_preimage, hχ0, s33b2b1a_conjAng_invol]; exact Metric.mem_ball_self hrmodB)
  have hΦSymPhiCont0 : ContinuousAt (fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_sym x.1 (phi_st x.1 x.2))
      (p₀, (![0, q_t 0, q_t 1], ![1, 0, 0])) := by
    have hPhiAnAt := hPhiStAn (p₀, (![0, q_t 0, q_t 1], ![1, 0, 0])) ⟨hp0raw, hT0⟩
    have hInTube : phi_st p₀ (![0, q_t 0, q_t 1], ![1, 0, 0]) ∈ h2ConicTube (p9ToH2Pt y_s) r_0 :=
      (s33b2b1a_h2ConicTube_mono hrtgt_lt.le) (hUrevStSub hPhiStT0.1)
    have hSymAn := hB1a0.2.1.2.1 hΦAn hcAn hcNe
    exact (AnalyticAt.comp (g := fun x : H1PassiveParameterV1 k × F1PhasePt => Φ_sym x.1 x.2)
      (f := fun x : H1PassiveParameterV1 k × F1PhasePt => (x.1, phi_st x.1 x.2))
      (hSymAn (p₀, phi_st p₀ (![0, q_t 0, q_t 1], ![1, 0, 0])) ⟨hp0raw, hInTube⟩)
      ((ContinuousLinearMap.fst ℂ (H1PassiveParameterV1 k) F1PhasePt |>.analyticAt _).prod hPhiAnAt)).continuousAt
  have hΦSymAt0InUs : Φ_sym p₀ (phi_st p₀ (![0, q_t 0, q_t 1], ![1, 0, 0])) ∈ f1ConjPhaseSet U_st_rev_bar := by
    change g5ConjPhasePt _ ∈ U_st_rev_bar; rw [hG5]; exact hUrevStBC _ hPhiStBT0.1 _ hScNe
  obtain ⟨Ω_m2, r_m2, rZ_m2, rTh_m2, hΩm2O, hp0m2, hΩm2s, hrm2, hBm2Sub, hrZm2, hrZm2le, hrThm2, hrThm2le, hMapMid2⟩ :=
    hB1a0.1 (f := fun p pt => Φ_sym p (phi_st p pt)) hΩm1O hp0m1 Metric.isOpen_ball (Metric.mem_ball_self hrm1) hrZm1 hrThm1
      (s33b2b1a_conjPhaseSet_open hUrevStBO) (s33b2b1a_conjPhaseSet_conic hUrevStBC)
      hΦSymPhiCont0
      (fun p hp pt hpt c' hc' => by
        have hT := s33b2b1a_h3Tube_mono (fun q hq => hVmodRst (hBm1Sub hq))
          (hrZm1le.trans (hrZmodVt1.trans hrZt1le)) (hrThm1le.trans (hrThmodVt1.trans hrTht1le)) hpt
        rw [hPhiStConic p (hΩm1s hp) pt hT c' hc']; exact hB1a0.2.1.2.2.1 _ c' hc')
      hΦSymAt0InUs
  let r_mid : ℝ := min r_m2 (r_mod / 2)
  exact ⟨hχ0, Ω_m2, r_mid, rZ_m2, rTh_m2, hΩm2O, hp0m2, hΩm2s.trans hΩm1s,
    lt_min hrm2 (half_pos hrmod), lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrmod),
    hrZm2, hrZm2le.trans hrZm1le, hrThm2, hrThm2le.trans hrThm1le,
    fun p hp pt hpt => hMapMid1 p (hΩm2s hp) (s33b2b1a_h3Tube_mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hBm2Sub) hrZm2le hrThm2le hpt),
    fun p hp pt hpt => hMapMid2 p hp (s33b2b1a_h3Tube_mono (Metric.ball_subset_ball (min_le_left _ _)) le_rfl le_rfl hpt)⟩

private lemma s33b2b1a_shrink_sq_one
    (hB1a0 : T_h_4c2d_lorentz_family_sky_ball_and_symplect_central_b2_v1_projective_v1)
    {k : ℕ} {Ω_raw Ω_m : Set (H1PassiveParameterV1 k)} {p₀ : H1PassiveParameterV1 k}
    {q_t q_s_raw : H3ModQ} {y_s : P9Pt} {r_pre_sq : ℝ}
    {Φ : H1PassiveParameterV1 k → P9Pt → P9Pt} {c : H1PassiveParameterV1 k → P9Pt → ℂ}
    {rV_st rZ_st rTh_st : ℝ}
    {phi_st phiInv_st_bar : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt}
    {V_t1 : Set H3ModQ} {rZ_t1 rTh_t1 : ℝ}
    {χ : H1PassiveParameterV1 k → H3ModQ → H3ModQ} {lam : H1PassiveParameterV1 k → H3ModQ → ℂ}
    {r_mod rZ_mod rTh_mod r_mid rZ_mid rTh_mid r_mid_bar rZ_mid_bar rTh_mid_bar : ℝ}
    (hΩmO : IsOpen Ω_m) (hp0m : p₀ ∈ Ω_m) (hΩmRaw : Ω_m ⊆ Ω_raw)
    (hrpreSq : 0 < r_pre_sq)
    (hrVst : 0 < rV_st) (hrZst : 0 < rZ_st) (hrThst : 0 < rTh_st)
    (hrmid : 0 < r_mid) (hrmid_lt : r_mid < r_mod) (hrZmid : 0 < rZ_mid) (hrZmid_le : rZ_mid ≤ rZ_mod)
    (hrThmid : 0 < rTh_mid) (hrThmid_le : rTh_mid ≤ rTh_mod)
    (hrmidB : 0 < r_mid_bar) (hrZmidB : 0 < rZ_mid_bar) (hrThmidB : 0 < rTh_mid_bar)
    (hqtVt1 : q_t ∈ V_t1) (hrZt1 : 0 < rZ_t1) (hrTht1 : 0 < rTh_t1)
    (hVmodVt1 : Metric.ball q_t r_mod ⊆ V_t1) (hVmodRst : Metric.ball q_t r_mod ⊆ Metric.ball q_t rV_st)
    (hrZmodVt1 : rZ_mod ≤ rZ_t1) (hrThmodVt1 : rTh_mod ≤ rTh_t1)
    (hrZt1le : rZ_t1 ≤ rZ_st) (hrTht1le : rTh_t1 ≤ rTh_st)
    (hχ0 : χ p₀ q_t = s33b2b1a_conjAng q_s_raw)
    (hPhiStAn : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => phi_st x.1 x.2)
      (Ω_raw ×ˢ h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st))
    (hPhiStT0 : ∃ t0 : ℂ, t0 ≠ 0 ∧ phi_st p₀ (![0, q_t 0, q_t 1], ![1, 0, 0]) = f1ContactToPhase y_s t0)
    (hPhiStConic : ∀ p ∈ Ω_raw, ∀ pt ∈ h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st, ∀ c' : ℂ, c' ≠ 0 →
      phi_st p (pt.1, c' • pt.2) = ((phi_st p pt).1, c' • (phi_st p pt).2))
    (hΦStdAn : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt =>
      s33b2b1a_swapConjPhase (phiInv_st_bar (h4ConjParamV1 x.1) (g5ConjPhasePt (f1ContactSymplect (Φ x.1) (c x.1) (phi_st x.1 x.2)))))
      (Ω_raw ×ˢ h3Tube V_t1 rZ_t1 rTh_t1))
    (hΦStdAt0 : lam p₀ q_t ≠ 0 ∧
      s33b2b1a_swapConjPhase (phiInv_st_bar (h4ConjParamV1 p₀) (g5ConjPhasePt (f1ContactSymplect (Φ p₀) (c p₀) (phi_st p₀ (![0, q_t 0, q_t 1], ![1, 0, 0]))))) =
        (![0, χ p₀ q_t 0, χ p₀ q_t 1], ![lam p₀ q_t * 1, 0, 0]))
    (hΦStdConic : ∀ p ∈ Ω_raw, ∀ pt ∈ h3Tube V_t1 rZ_t1 rTh_t1, ∀ c' : ℂ, c' ≠ 0 →
      s33b2b1a_swapConjPhase (phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (f1ContactSymplect (Φ p) (c p) (phi_st p (pt.1, c' • pt.2))))) =
        ((s33b2b1a_swapConjPhase (phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (f1ContactSymplect (Φ p) (c p) (phi_st p pt))))).1,
          c' • (s33b2b1a_swapConjPhase (phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (f1ContactSymplect (Φ p) (c p) (phi_st p pt))))).2)) :
    ∃ (Ω_s : Set (H1PassiveParameterV1 k)) (r_sq rZ_sq rTh_sq : ℝ),
      IsOpen Ω_s ∧ p₀ ∈ Ω_s ∧ Ω_s ⊆ Ω_m ∧
      0 < r_sq ∧ r_sq < r_mid ∧ 0 < rZ_sq ∧ rZ_sq ≤ rZ_mid ∧ 0 < rTh_sq ∧ rTh_sq ≤ rTh_mid ∧
      (∀ p ∈ Ω_s, Set.MapsTo (fun pt => s33b2b1a_swapConjPhase (phiInv_st_bar (h4ConjParamV1 p)
        (g5ConjPhasePt (f1ContactSymplect (Φ p) (c p) (phi_st p pt)))))
        (h3Tube (Metric.ball q_t r_sq) rZ_sq rTh_sq)
        (h3Tube (s33b2b1a_conjAng ⁻¹' Metric.ball q_s_raw r_mid_bar) rZ_mid_bar rTh_mid_bar)) ∧
      (∀ p ∈ Ω_s, Set.MapsTo (phi_st p) (h3Tube (Metric.ball q_t r_sq) rZ_sq rTh_sq)
        (h2ConicTube (p9ToH2Pt y_s) r_pre_sq)) := by
  let Φ_std : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt :=
    fun p pt => s33b2b1a_swapConjPhase (phiInv_st_bar (h4ConjParamV1 p) (g5ConjPhasePt (f1ContactSymplect (Φ p) (c p) (phi_st p pt))))
  have hp0raw : p₀ ∈ Ω_raw := hΩmRaw hp0m
  have hT0 : ((![0, q_t 0, q_t 1], ![1, 0, 0]) : F1PhasePt) ∈ h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st :=
    s33b2b1a_h3Tube_lam0_mem (Metric.mem_ball_self hrVst) hrZst hrThst one_ne_zero
  obtain ⟨Ω_s1, r_s1, rZ_s1', rTh_s1', hΩs1O, hp0s1, hΩs1s, hrs1, hBs1Sub, hrZs1', hrZs1'le, hrThs1', hrThs1'le, hMapSq1⟩ :=
    hB1a0.1 (f := Φ_std) hΩmO hp0m Metric.isOpen_ball (Metric.mem_ball_self hrmid) hrZmid hrThmid
      (s33b2b1a_h3Tube_open ((Metric.isOpen_ball (x := q_s_raw) (ε := r_mid_bar)).preimage s33b2b1a_conjAng_cont) rZ_mid_bar rTh_mid_bar)
      (s33b2b1a_h3Tube_conic _ _ _)
      (hΦStdAn (p₀, (![0, q_t 0, q_t 1], ![1, 0, 0]))
        ⟨hp0raw, s33b2b1a_h3Tube_lam0_mem hqtVt1 hrZt1 hrTht1 one_ne_zero⟩).continuousAt
      (fun p hp pt hpt => hΦStdConic p (hΩmRaw hp) pt
        (s33b2b1a_h3Tube_mono (fun q hq => hVmodVt1 (Metric.ball_subset_ball hrmid_lt.le hq))
          (hrZmid_le.trans hrZmodVt1) (hrThmid_le.trans hrThmodVt1) hpt))
      (by
        have h0 : Φ_std p₀ (![0, q_t 0, q_t 1], ![1, 0, 0]) = (![0, χ p₀ q_t 0, χ p₀ q_t 1], ![lam p₀ q_t * 1, 0, 0]) := hΦStdAt0.2
        rw [h0, mul_one]
        refine s33b2b1a_h3Tube_lam0_mem ?_ hrZmidB hrThmidB hΦStdAt0.1
        simp only [Set.mem_preimage, hχ0, s33b2b1a_conjAng_invol]; exact Metric.mem_ball_self hrmidB)
  obtain ⟨Ω_s2, r_s2, rZ_sq, rTh_sq, hΩs2O, hp0s2, hΩs2s, hrs2, hBs2Sub, hrZsq, hrZsqle, hrThsq, hrThsqle, hMapSq2⟩ :=
    hB1a0.1 (f := phi_st) hΩs1O hp0s1 Metric.isOpen_ball (Metric.mem_ball_self hrs1) hrZs1' hrThs1'
      (s33b2b1a_h2ConicTube_open y_s r_pre_sq) (s33b2b1a_h2ConicTube_conic y_s r_pre_sq)
      (hPhiStAn (p₀, (![0, q_t 0, q_t 1], ![1, 0, 0])) ⟨hp0raw, hT0⟩).continuousAt
      (fun p hp pt hpt => hPhiStConic p (hΩmRaw (hΩs1s hp)) pt
        (s33b2b1a_h3Tube_mono (fun q hq => hVmodRst (Metric.ball_subset_ball hrmid_lt.le (hBs1Sub hq)))
          (hrZs1'le.trans (hrZmid_le.trans (hrZmodVt1.trans hrZt1le)))
          (hrThs1'le.trans (hrThmid_le.trans (hrThmodVt1.trans hrTht1le))) hpt))
      (by
        obtain ⟨t0, ht0, hEq⟩ := hPhiStT0
        rw [s33b2b1a_h2ConicTube_mem_iff, hEq, s33b2b1a_p2c_c2p y_s t0 ht0]
        exact ⟨ht0, Metric.mem_ball_self hrpreSq⟩)
  let r_sq : ℝ := min r_s2 (r_mid / 2)
  exact ⟨Ω_s2, r_sq, rZ_sq, rTh_sq, hΩs2O, hp0s2, hΩs2s.trans hΩs1s,
    lt_min hrs2 (half_pos hrmid), lt_of_le_of_lt (min_le_right _ _) (half_lt_self hrmid),
    hrZsq, hrZsqle.trans hrZs1'le, hrThsq, hrThsqle.trans hrThs1'le,
    fun p hp pt hpt => hMapSq1 p (hΩs2s hp) (s33b2b1a_h3Tube_mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hBs2Sub) hrZsqle hrThsqle hpt),
    fun p hp pt hpt => hMapSq2 p hp (s33b2b1a_h3Tube_mono (Metric.ball_subset_ball (min_le_left _ _)) le_rfl le_rfl hpt)⟩

private lemma s33b2b1a_st_fib_one
    {k : ℕ} {ι V E U C α β : Type} [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)} (F : H1BoundedIndependentFamilyRelativeV2 (α := α) (β := β) a Tin Rrad D L O sites)
    {c_t : α} {p : H1PassiveParameterV1 k} {σ_t : Bool × Bool} {q_t : H3ModQ} {y_s u_s : P9Pt}
    {r_tgt r_ov r_ov_bar r_pre_sq rV_st rZ_st rTh_st r_mod rZ_mod rTh_mod r_sq_ang rZ_sq rTh_sq : ℝ}
    {U_st_rev : Set F1PhasePt} {Φ : P9Pt → P9Pt}
    {phi_st phiInv_st : F1PhasePt → F1PhasePt} {straight straightInv : F1ZSym → F1ZSym}
    {iso isoInv : OpModSec → OpModSec}
    (hCtx : (p, (0 : MPt)) ∈ F.base.rootAtlas.X c_t ∧ (O p.1 p.2).modPatch (F.base.rootAtlas.index c_t) = σ_t)
    (hrpreSq_lt : r_pre_sq < r_ov / 2 / 2)
    (hUrevStSub : U_st_rev ⊆ h2ConicTube (p9ToH2Pt y_s) r_tgt)
    (hrZmod : 0 < rZ_mod) (hrThmod : 0 < rTh_mod) (hrZsq : 0 < rZ_sq) (hrThsq : 0 < rTh_sq)
    (hSqMod : h3Tube (Metric.ball q_t r_sq_ang) rZ_sq rTh_sq ⊆ h3Tube (Metric.ball q_t r_mod) rZ_mod rTh_mod)
    (hModTubeSub : h3Tube (Metric.ball q_t r_mod) rZ_mod rTh_mod ⊆ h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st)
    (hMapPreSq : ∀ y ∈ Metric.closedBall y_s r_pre_sq, conjVec (Φ y) ∈ Metric.ball u_s (r_ov_bar / 2 / 2))
    (hMapSq2 : Set.MapsTo phi_st (h3Tube (Metric.ball q_t r_sq_ang) rZ_sq rTh_sq) (h2ConicTube (p9ToH2Pt y_s) r_pre_sq))
    (hF1 : Set.MapsTo phi_st (h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st) U_st_rev)
    (hF2 : ∀ pt ∈ h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st, phiInv_st (phi_st pt) = pt)
    (hF3 : ∀ z ∈ U_st_rev, phi_st (phiInv_st z) = z)
    (hF5 : ∀ z ∈ U_st_rev, ∀ c' : ℂ, c' ≠ 0 → phiInv_st (z.1, c' • z.2) = ((phiInv_st z).1, c' • (phiInv_st z).2))
    (hF7 : ∀ pt ∈ h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st ∩ {z | z.1 0 = 0 ∧ z.2 1 = 0 ∧ z.2 2 = 0 ∧ z.2 0 ≠ 0},
      let σ := (O p.1 p.2).modPatch (F.base.rootAtlas.index c_t)
      ∃ t : ℂ, t ≠ 0 ∧ phi_st pt = f1ContactToPhase (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ.1 σ.2 (pt.1 1, pt.1 2)) (F.base.rootAtlas.index c_t)) t)
    (hF9 : f1IsSheafLocalOpMap (h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st) (U_st_rev ∩ phiInv_st ⁻¹' h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st) straightInv phiInv_st)
    (hF11 : ∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st → ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight (straightInv Q)) Q)
    (hI : H1ChosenStraighteningV1 (O p.1 p.2) 0 (F.base.rootAtlas.index c_t) (q_t 0, q_t 1)
        (Metric.ball q_t r_mod) rZ_mod rTh_mod phi_st straight iso isoInv ∧
      (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Metric.ball q_t r_mod → ∀ v : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') v →
        ∀ pt ∈ h1SymbolCone V', opModPrincipal 0 (iso v) pt.1 pt.2 = opModPrincipal 0 (F.base.rootAtlas.standard c_t (p, (0 : MPt)) v) pt.1 pt.2) ∧
      (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Metric.ball q_t r_mod → ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') w →
        ∀ pt ∈ h1SymbolCone V', opModPrincipal 0 (F.base.rootAtlas.standard c_t (p, (0 : MPt)) (isoInv w)) pt.1 pt.2 = opModPrincipal 0 w pt.1 pt.2)) :
    let i := F.base.rootAtlas.index c_t
    H1ChosenStraighteningV1 (O p.1 p.2) 0 i (q_t 0, q_t 1) (Metric.ball q_t r_mod) rZ_mod rTh_mod phi_st straight iso isoInv ∧
    Set.MapsTo phi_st (h3Tube (Metric.ball q_t r_mod) rZ_mod rTh_mod) U_st_rev ∧
    Set.MapsTo phi_st (h3Tube (Metric.ball q_t r_sq_ang) rZ_sq rTh_sq) (h2ConicTube (p9ToH2Pt y_s) (r_ov / 2 / 2)) ∧
    (∀ pt ∈ h3Tube (Metric.ball q_t r_mod) rZ_mod rTh_mod, phiInv_st (phi_st pt) = pt) ∧
    (∀ z ∈ U_st_rev, phi_st (phiInv_st z) = z) ∧
    (∀ z ∈ U_st_rev, ∀ c' : ℂ, c' ≠ 0 → phiInv_st (z.1, c' • z.2) = ((phiInv_st z).1, c' • (phiInv_st z).2)) ∧
    f1IsSheafLocalOpMap (h3Tube (Metric.ball q_t r_mod) rZ_mod rTh_mod)
      (U_st_rev ∩ phiInv_st ⁻¹' h3Tube (Metric.ball q_t r_mod) rZ_mod rTh_mod) straightInv phiInv_st ∧
    (∀ V2 : Set F1PhasePt, IsOpen V2 → f1IsConic V2 → V2 ⊆ h3Tube (Metric.ball q_t r_mod) rZ_mod rTh_mod →
      ∀ m Q, f1ZIsAnalytic m V2 Q → f1ZEqOn V2 (straight (straightInv Q)) Q) ∧
    (∀ q ∈ Metric.ball q_t r_mod, AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 σ_t.1 σ_t.2 (q 0, q 1)) i ∧
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ_t.1 σ_t.2 (q 0, q 1)) i ∈ Metric.ball y_s r_tgt) ∧
    (∀ q ∈ Metric.ball q_t r_sq_ang,
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ_t.1 σ_t.2 (q 0, q 1)) i ∈ Metric.ball y_s (r_ov / 2 / 2) ∧
      conjVec (Φ (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ_t.1 σ_t.2 (q 0, q 1)) i)) ∈ Metric.ball u_s (r_ov_bar / 2 / 2)) ∧
    (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Metric.ball q_t r_mod → ∀ v : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') v →
      ∀ pt ∈ h1SymbolCone V', opModPrincipal 0 (iso v) pt.1 pt.2 = opModPrincipal 0 (F.base.rootAtlas.standard c_t (p, (0 : MPt)) v) pt.1 pt.2) ∧
    (∀ V' : Set H3ModQ, IsOpen V' → V' ⊆ Metric.ball q_t r_mod → ∀ w : OpModSec, opModIsAnalytic 0 (h1SymbolCone V') w →
      ∀ pt ∈ h1SymbolCone V', opModPrincipal 0 (F.base.rootAtlas.standard c_t (p, (0 : MPt)) (isoInv w)) pt.1 pt.2 = opModPrincipal 0 w pt.1 pt.2) := by
  let i := F.base.rootAtlas.index c_t
  have hQmod : ∀ q ∈ Metric.ball q_t r_mod, AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 σ_t.1 σ_t.2 (q 0, q 1)) i ∧
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ_t.1 σ_t.2 (q 0, q 1)) i ∈ Metric.ball y_s r_tgt := fun q hq => by
    have hModQ := hI.1.2.2.2.2.2.1 q hq 1 one_ne_zero
    have hInQ : AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 σ_t.1 σ_t.2 (q 0, q 1)) i := by
      have h1 := ((F.base.locally_standard (p, (0 : MPt)) (F.base.rootParent_inside c_t hCtx.1)).2.1 i (q 0, q 1) 1).mp hModQ |>.2
      rwa [hCtx.2] at h1
    have hT := s33b2b1a_h3Tube_lam0_mem hq hrZmod hrThmod one_ne_zero
    obtain ⟨t', ht', hEq⟩ := hF7 _ ⟨hModTubeSub hT, rfl, rfl, rfl, one_ne_zero⟩
    have hInTgt := (s33b2b1a_h2ConicTube_mem_iff y_s r_tgt _).mp (hUrevStSub (hF1 (hModTubeSub hT))) |>.2
    rw [hEq, hCtx.2, s33b2b1a_p2c_c2p _ t' ht'] at hInTgt; exact ⟨hInQ, hInTgt⟩
  have hQsq : ∀ q ∈ Metric.ball q_t r_sq_ang,
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ_t.1 σ_t.2 (q 0, q 1)) i ∈ Metric.ball y_s (r_ov / 2 / 2) ∧
      conjVec (Φ (atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 σ_t.1 σ_t.2 (q 0, q 1)) i)) ∈ Metric.ball u_s (r_ov_bar / 2 / 2) := fun q hq => by
    have hT := s33b2b1a_h3Tube_lam0_mem hq hrZsq hrThsq one_ne_zero
    obtain ⟨t', ht', hEq⟩ := hF7 _ ⟨hModTubeSub (hSqMod hT), rfl, rfl, rfl, one_ne_zero⟩
    have hInPre := (s33b2b1a_h2ConicTube_mem_iff y_s r_pre_sq _).mp (hMapSq2 hT) |>.2
    rw [hEq, hCtx.2, s33b2b1a_p2c_c2p _ t' ht'] at hInPre
    exact ⟨Metric.ball_subset_ball hrpreSq_lt.le hInPre, hMapPreSq _ (Metric.ball_subset_closedBall hInPre)⟩
  exact ⟨hI.1, fun pt hpt => hF1 (hModTubeSub hpt),
    fun pt hpt => s33b2b1a_h2ConicTube_mono hrpreSq_lt.le (hMapSq2 hpt),
    fun pt hpt => hF2 pt (hModTubeSub hpt), hF3, hF5,
    s33b2b1a_sheaf_restrict hF9 hModTubeSub (fun z hz => ⟨hz.1, hModTubeSub hz.2⟩),
    fun V2 h1 h2 h3 => hF11 V2 h1 h2 (h3.trans hModTubeSub),
    hQmod, hQsq, hI.2.1, hI.2.2⟩

private lemma s33b2b1a_chi_maps
    {Φ_std : F1PhasePt → F1PhasePt} {χ : H3ModQ → H3ModQ} {lam : H3ModQ → ℂ}
    {V1 V2 V_t1 : Set H3ModQ} {rZ1 rTh1 rZ2 rTh2 : ℝ}
    (hrZ1 : 0 < rZ1) (hrTh1 : 0 < rTh1) (hSub : V1 ⊆ V_t1)
    (hMap : Set.MapsTo Φ_std (h3Tube V1 rZ1 rTh1) (h3Tube V2 rZ2 rTh2))
    (hAct : ∀ q ∈ V_t1, Φ_std (![0, q 0, q 1], ![1, 0, 0]) = (![0, χ q 0, χ q 1], ![lam q * 1, 0, 0])) :
    Set.MapsTo χ V1 V2 := fun q hq => by
  have hIn := (hMap (s33b2b1a_h3Tube_lam0_mem hq hrZ1 hrTh1 one_ne_zero)).2.1
  rw [hAct q (hSub hq)] at hIn
  have hB : h3BaseQ (![0, χ q 0, χ q 1], ![lam q * 1, 0, 0]) = χ q := by ext l; fin_cases l <;> rfl
  rwa [hB] at hIn

/-! ### Section 2: Main Theorem -/

set_option maxHeartbeats 400000 in
theorem S_h_4c2d_lorentz_family_local_paired_straight_cell_central_b2_v1_projective_v1_v1
    (hB1a0 : T_h_4c2d_lorentz_family_sky_ball_and_symplect_central_b2_v1_projective_v1)
    (hB1a1 : T_h_4c2d_lorentz_family_one_dir_raw_and_iso_central_b2_v1_projective_v1)
    (hRawCell : T_h_4c2d_lorentz_family_local_paired_raw_cell_central_b2_v1_projective_v1) :
    T_h_4c2d_lorentz_family_local_paired_straight_cell_central_b2_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F Ω_m ρ_base
    J_aff_orig J_aff_orig_bar p₀ c_t c_s q_t q_s_raw r_cap r_cap_bar
    Ωbar_m p₀bar i j σ_t σ_s Cf CfBar y_s u_s
    hΩmF hΩbarF hp₀m hp₀pc hp₀barpc hReal hRealBar hHaus hCoreT hCoreS
    hrcap hrcapB hMap0 hMap0Bar
  apply s33b2b1a_hide; intro G hG
  refine (hRawCell F Ω_m ρ_base J_aff_orig J_aff_orig_bar p₀ c_t c_s q_t q_s_raw r_cap r_cap_bar
      hΩmF hΩbarF hp₀m hp₀pc hp₀barpc hReal hRealBar hHaus hCoreT hCoreS hrcap hrcapB hMap0 hMap0Bar).elim
    fun Ω_raw h => h.elim fun r_0 h => h.elim fun r_tgt h => h.elim fun r_ov h => h.elim fun r_pre_sq h =>
    h.elim fun r_0_bar h => h.elim fun r_tgt_bar h => h.elim fun r_ov_bar h => h.elim fun r_pre_sq_bar h =>
    h.elim fun Φ h => h.elim fun Φ_bar h => h.elim fun c h => h.elim fun c_bar h =>
    h.elim fun U_src_q h => h.elim fun U_tgt_q h => h.elim fun U_rev_q h => h.elim fun U_inv_q h =>
    h.elim fun U_src_q_bar h => h.elim fun U_tgt_q_bar h => h.elim fun U_rev_q_bar h => h.elim fun U_inv_q_bar h =>
    h.elim fun kQ h => h.elim fun kInv h => h.elim fun kQ_bar h => h.elim fun kInv_bar h =>
    h.elim fun rV_st h => h.elim fun rZ_st h => h.elim fun rTh_st h => h.elim fun rV_st_bar h => h.elim fun rZ_st_bar h => h.elim fun rTh_st_bar h =>
    h.elim fun U_st_rev h => h.elim fun U_st_rev_bar h =>
    h.elim fun phi_st h => h.elim fun phiInv_st h => h.elim fun phi_st_bar h => h.elim fun phiInv_st_bar h =>
    h.elim fun straight h => h.elim fun straightInv h => h.elim fun straight_bar h => h.elim fun straightInv_bar h =>
    h.elim fun V_t1 h => h.elim fun V_s1 h => h.elim fun V_s2 h => h.elim fun V_t2 h =>
    h.elim fun rZ_t1 h => h.elim fun rTh_t1 h => h.elim fun rZ_s1 h => h.elim fun rTh_s1 h =>
    h.elim fun rZ_s2 h => h.elim fun rTh_s2 h => h.elim fun rZ_t2 h => h.elim fun rTh_t2 h =>
    h.elim fun χ h => h.elim fun χInv h => h.elim fun χ_bar h => h.elim fun χInv_bar h =>
    h.elim fun lam h => h.elim fun J h => h.elim fun lam_bar h => h.elim fun J_bar h =>
    h.elim fun A h => h.elim fun AInv h => h.elim fun A_bar h => h.elim fun AInv_bar hRaw => ?_
  have hRaw1 := hRaw.1; have hRaw2 := hRaw.2.1; have hRaw3 := hRaw.2.2.1
  have hRaw4 := hRaw.2.2.2.1; have hRaw5 := hRaw.2.2.2.2.1; have hRaw6 := hRaw.2.2.2.2.2
  have hΩrawO := hRaw1.1; have hp0raw := hRaw1.2.1; have hΩrawSub := hRaw1.2.2.1
  have hCtxT := hRaw1.2.2.2.1; have hCtxS := hRaw1.2.2.2.2.1
  have hRad1 := hRaw1.2.2.2.2.2.1; have hRad1B := hRaw1.2.2.2.2.2.2.1
  have hrpreSq := hRad1.1; have hrpreSq_lt := hRad1.2.1; have hrov := hRad1.2.2.1
  have hrov_lt := hRad1.2.2.2.1; have hrtgt_lt := hRad1.2.2.2.2.1; have hr0Cap := hRad1.2.2.2.2.2
  have hrpreSqB := hRad1B.1; have hrpreSqB_lt := hRad1B.2.1; have hrovB := hRad1B.2.2.1
  have hrovB_lt := hRad1B.2.2.2.1; have hrtgtB_lt := hRad1B.2.2.2.2.1; have hr0BCap := hRad1B.2.2.2.2.2
  have hR1b := hRaw1.2.2.2.2.2.2.2
  have hΦ0 := hR1b.1; have hΦBar0 := hR1b.2.1; have hcAn := hR1b.2.2.1; have hcBarAn := hR1b.2.2.2.1
  have hMapPreSq := hR1b.2.2.2.2.1; have hMapPreSqB := hR1b.2.2.2.2.2.1
  have hStR := hR1b.2.2.2.2.2.2.1; have hStRB := hR1b.2.2.2.2.2.2.2
  have hrVst := hStR.1; have hVstSub := hStR.2.1; have hrZst := hStR.2.2.1; have hrThst := hStR.2.2.2
  have hrVstB := hStRB.1; have hVstBSub := hStRB.2.1; have hrZstB := hStRB.2.2.1; have hrThstB := hStRB.2.2.2
  have hΦAn := hRaw2.1; have hQFib := hRaw2.2.1; have hR2a := hRaw2.2.2
  have hUsrcO := hR2a.1; have hUsrcC := hR2a.2.1; have hUsrcS := hR2a.2.2.1
  have hUtgtO := hR2a.2.2.2.1; have hUtgtC := hR2a.2.2.2.2.1; have hUtgtS := hR2a.2.2.2.2.2.1
  have hR2b := hR2a.2.2.2.2.2.2
  have hUrevO := hR2b.1; have hUrevC := hR2b.2.1; have hUrevS := hR2b.2.2.1
  have hUinvO := hR2b.2.2.2.1; have hUinvC := hR2b.2.2.2.2.1; have hUinvS := hR2b.2.2.2.2.2.1
  have hR2c := hR2b.2.2.2.2.2.2
  have hTubeInv := hR2c.1; have hTubeRev := hR2c.2.1; have hkQFib := hR2c.2.2.1; have hkQAn := hR2c.2.2.2.1; have hkInvAn := hR2c.2.2.2.2
  have hΦBarAn := hRaw3.1; have hQBarFib := hRaw3.2.1; have hR3a := hRaw3.2.2
  have hUsrcBO := hR3a.1; have hUsrcBC := hR3a.2.1; have hUsrcBS := hR3a.2.2.1
  have hUtgtBO := hR3a.2.2.2.1; have hUtgtBC := hR3a.2.2.2.2.1; have hUtgtBS := hR3a.2.2.2.2.2.1
  have hR3b := hR3a.2.2.2.2.2.2
  have hUrevBO := hR3b.1; have hUrevBC := hR3b.2.1; have hUrevBS := hR3b.2.2.1
  have hUinvBO := hR3b.2.2.2.1; have hUinvBC := hR3b.2.2.2.2.1; have hUinvBS := hR3b.2.2.2.2.2.1
  have hR3c := hR3b.2.2.2.2.2.2
  have hTubeInvB := hR3c.1; have hTubeRevB := hR3c.2.1; have hkQBarFib := hR3c.2.2.1; have hkQBarAn := hR3c.2.2.2.1; have hkInvBarAn := hR3c.2.2.2.2
  have hUrevStO := hRaw4.1; have hUrevStC := hRaw4.2.1; have hUrevStSub := hRaw4.2.2.1
  have hPhiStAn := hRaw4.2.2.2.1; have hPhiInvStAn := hRaw4.2.2.2.2.1; have hSubSt := hRaw4.2.2.2.2.2.1; have hPhiStFib := hRaw4.2.2.2.2.2.2.1
  have hR4b := hRaw4.2.2.2.2.2.2.2
  have hUrevStBO := hR4b.1; have hUrevStBC := hR4b.2.1; have hUrevStBSub := hR4b.2.2.1
  have hPhiStBAn := hR4b.2.2.2.1; have hPhiInvStBAn := hR4b.2.2.2.2.1; have hSubStB := hR4b.2.2.2.2.2.1; have hPhiStBFib := hR4b.2.2.2.2.2.2
  have hVt1O := hRaw5.1; have hqtVt1 := hRaw5.2.1; have hVs1O := hRaw5.2.2.1; have hqsVs1 := hRaw5.2.2.2.1
  have hR5a := hRaw5.2.2.2.2
  have hrZt1 := hR5a.1; have hrZt1le := hR5a.2.1; have hrTht1 := hR5a.2.2.1; have hrTht1le := hR5a.2.2.2.1
  have hrZs1 := hR5a.2.2.2.2.1; have hrThs1 := hR5a.2.2.2.2.2.2.1
  have hR5b := hR5a.2.2.2.2.2.2.2.2
  have hΦStdAn := hR5b.1; have hΦStdInvAn := hR5b.2.1; have hχAn := hR5b.2.2.1; have hχInvAn := hR5b.2.2.2.1
  have hJAn := hR5b.2.2.2.2.1; have hA1Fam := hR5b.2.2.2.2.2.1; have hRaw1Fib := hR5b.2.2.2.2.2.2.1; have hPsi1An := hR5b.2.2.2.2.2.2.2
  have hVs2O := hRaw6.1; have hqsVs2 := hRaw6.2.1; have hVt2O := hRaw6.2.2.1; have hqtVt2 := hRaw6.2.2.2.1
  have hR6a := hRaw6.2.2.2.2
  have hrZs2 := hR6a.1; have hrZs2le := hR6a.2.1; have hrThs2 := hR6a.2.2.1; have hrThs2le := hR6a.2.2.2.1
  have hrZt2 := hR6a.2.2.2.2.1; have hrTht2 := hR6a.2.2.2.2.2.2.1
  have hR6b := hR6a.2.2.2.2.2.2.2.2
  have hΦStdBarAn := hR6b.1; have hΦStdInvBarAn := hR6b.2.1; have hχBarAn := hR6b.2.2.1; have hχInvBarAn := hR6b.2.2.2.1
  have hJBarAn := hR6b.2.2.2.2.1; have hA2Fam := hR6b.2.2.2.2.2.1; have hRaw2Fib := hR6b.2.2.2.2.2.2.1; have hPsi2An := hR6b.2.2.2.2.2.2.2
  have hr0 : 0 < r_0 := hrov.trans (hrov_lt.trans hrtgt_lt)
  have hr0B : 0 < r_0_bar := hrovB.trans (hrovB_lt.trans hrtgtB_lt)
  have hΩrawBO : IsOpen (h4ConjParamV1 ⁻¹' Ω_raw) := hΩrawO.preimage s33b2b1a_conjParam_cont
  have hp0rawB : p₀bar ∈ h4ConjParamV1 ⁻¹' Ω_raw := by simpa [p₀bar, Set.mem_preimage, s33b2b1a_conjParam_invol] using hp0raw
  obtain ⟨r_mod, hrmod, hVmodSubAll⟩ := Metric.isOpen_iff.mp
    ((hVt1O.inter (hVt2O.preimage s33b2b1a_conjAng_cont)).inter Metric.isOpen_ball) q_t ⟨⟨hqtVt1, hqtVt2⟩, Metric.mem_ball_self hrVst⟩
  obtain ⟨r_mod_bar, hrmodB, hVmodBSubAll⟩ := Metric.isOpen_iff.mp
    ((hVs2O.inter (hVs1O.preimage s33b2b1a_conjAng_cont)).inter Metric.isOpen_ball) q_s_raw ⟨⟨hqsVs2, hqsVs1⟩, Metric.mem_ball_self hrVstB⟩
  let rZ_mod : ℝ := min rZ_t1 rZ_t2; let rTh_mod : ℝ := min rTh_t1 rTh_t2
  let rZ_mod_bar : ℝ := min rZ_s1 rZ_s2; let rTh_mod_bar : ℝ := min rTh_s1 rTh_s2
  have hrZmod : 0 < rZ_mod := lt_min hrZt1 hrZt2; have hrThmod : 0 < rTh_mod := lt_min hrTht1 hrTht2
  have hrZmodB : 0 < rZ_mod_bar := lt_min hrZs1 hrZs2; have hrThmodB : 0 < rTh_mod_bar := lt_min hrThs1 hrThs2
  have hVmodSubRst : r_mod ≤ rV_st := s33b2b1a_ball_radius_le hrVst (fun _ h => (hVmodSubAll h).2)
  have hVmodBSubRst : r_mod_bar ≤ rV_st_bar := s33b2b1a_ball_radius_le hrVstB (fun _ h => (hVmodBSubAll h).2)
  have hT0 : ((![0, q_t 0, q_t 1], ![1, 0, 0]) : F1PhasePt) ∈ h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st :=
    s33b2b1a_h3Tube_lam0_mem (Metric.mem_ball_self hrVst) hrZst hrThst one_ne_zero
  have hT0s : ((![0, q_s_raw 0, q_s_raw 1], ![1, 0, 0]) : F1PhasePt) ∈ h3Tube (Metric.ball q_s_raw rV_st_bar) rZ_st_bar rTh_st_bar :=
    s33b2b1a_h3Tube_lam0_mem (Metric.mem_ball_self hrVstB) hrZstB hrThstB one_ne_zero
  have hT0_F : phi_st p₀ (![0, q_t 0, q_t 1], ![1, 0, 0]) ∈ U_st_rev ∧
      ∃ t0 : ℂ, t0 ≠ 0 ∧ phi_st p₀ (![0, q_t 0, q_t 1], ![1, 0, 0]) = f1ContactToPhase y_s t0 :=
    ⟨(hPhiStFib p₀ hp0raw).1 hT0, (hPhiStFib p₀ hp0raw).2.2.2.2.2.2.1 _ ⟨hT0, rfl, rfl, rfl, one_ne_zero⟩⟩
  have hT0_B : phi_st_bar p₀bar (![0, q_s_raw 0, q_s_raw 1], ![1, 0, 0]) ∈ U_st_rev_bar ∧
      ∃ t0s : ℂ, t0s ≠ 0 ∧ phi_st_bar p₀bar (![0, q_s_raw 0, q_s_raw 1], ![1, 0, 0]) = f1ContactToPhase u_s t0s :=
    ⟨(hPhiStBFib p₀bar hp0rawB).1 hT0s, (hPhiStBFib p₀bar hp0rawB).2.2.2.2.2.2.1 _ ⟨hT0s, rfl, rfl, rfl, one_ne_zero⟩⟩
  obtain ⟨hχ0, Ω_m, r_mid, rZ_mid, rTh_mid, hΩmO, hp0m, hΩmRaw, hrmid, hrmid_lt, hrZmid, hrZmidle, hrThmid, hrThmidle, hMapMid1, hMapMid2⟩ :=
    s33b2b1a_shrink_mid_one hB1a0 hΩrawO hp0raw hr0 hrtgt_lt hΦ0 hrVst hrZst hrThst hrmod hrZmod hrThmod hrmodB hrZmodB hrThmodB
      hqtVt1 hrZt1 hrTht1 (fun _ h => (hVmodSubAll h).1.1) (fun _ h => (hVmodSubAll h).2) (min_le_left _ _) (min_le_left _ _) hrZt1le hrTht1le
      hΦAn hcAn (fun p hp y hy => ((hQFib p hp).2.2.2.2 y hy).2.2.1) hUrevStSub hUrevStBO hUrevStBC hPhiStAn hT0_F
      (fun p hp => (hPhiStFib p hp).2.2.2.1)
      ⟨hT0_B.1, hT0_B.2, (hPhiStBFib p₀bar hp0rawB).2.2.2.2.1, (hPhiStBFib p₀bar hp0rawB).2.1 _ hT0s⟩
      hΦStdAn ⟨((hRaw1Fib p₀ hp0raw).1 q_t hqtVt1).2.2.1, ((hRaw1Fib p₀ hp0raw).1 q_t hqtVt1).2.2.2.2.2 1 one_ne_zero⟩
      (fun p hp => (hRaw1Fib p hp).2.2.2.1)
  obtain ⟨hχBar0, Ω_mb, r_mid_bar, rZ_mid_bar, rTh_mid_bar, hΩmbO, hp0mb, hΩmbRaw, hrmidB, hrmidB_lt, hrZmidB, hrZmidBle, hrThmidB, hrThmidBle, hMapMid1B, hMapMid2B⟩ :=
    s33b2b1a_shrink_mid_one hB1a0 hΩrawBO hp0rawB hr0B hrtgtB_lt hΦBar0 hrVstB hrZstB hrThstB hrmodB hrZmodB hrThmodB hrmod hrZmod hrThmod
      hqsVs2 hrZs2 hrThs2 (fun _ h => (hVmodBSubAll h).1.1) (fun _ h => (hVmodBSubAll h).2) (min_le_right _ _) (min_le_right _ _) hrZs2le hrThs2le
      hΦBarAn hcBarAn (fun pbar hpbar u hu => ((hQBarFib pbar hpbar).2.2.2.2 u hu).2.2.1) hUrevStBSub hUrevStO hUrevStC hPhiStBAn hT0_B
      (fun pbar hpbar => (hPhiStBFib pbar hpbar).2.2.2.1)
      (by rw [show h4ConjParamV1 p₀bar = p₀ from s33b2b1a_conjParam_invol p₀]
          exact ⟨hT0_F.1, hT0_F.2, (hPhiStFib p₀ hp0raw).2.2.2.2.1, (hPhiStFib p₀ hp0raw).2.1 _ hT0⟩)
      hΦStdBarAn ⟨((hRaw2Fib p₀bar hp0rawB).1 q_s_raw hqsVs2).2.2.1, ((hRaw2Fib p₀bar hp0rawB).1 q_s_raw hqsVs2).2.2.2.2.2 1 one_ne_zero⟩
      (fun pbar hpbar => (hRaw2Fib pbar hpbar).2.2.2.1)
  obtain ⟨Ω_s, r_sq_ang, rZ_sq, rTh_sq, hΩsO, hp0s, hΩsM, hrsqAng, hrsqAng_lt, hrZsq, hrZsqle, hrThsq, hrThsqle, hMapSq1, hMapSq2⟩ :=
    s33b2b1a_shrink_sq_one hB1a0 hΩmO hp0m hΩmRaw hrpreSq hrVst hrZst hrThst hrmid hrmid_lt hrZmid hrZmidle hrThmid hrThmidle
      hrmidB hrZmidB hrThmidB hqtVt1 hrZt1 hrTht1 (fun _ h => (hVmodSubAll h).1.1) (fun _ h => (hVmodSubAll h).2)
      (min_le_left _ _) (min_le_left _ _) hrZt1le hrTht1le hχ0 hPhiStAn hT0_F.2 (fun p hp => (hPhiStFib p hp).2.2.2.1)
      hΦStdAn ⟨((hRaw1Fib p₀ hp0raw).1 q_t hqtVt1).2.2.1, ((hRaw1Fib p₀ hp0raw).1 q_t hqtVt1).2.2.2.2.2 1 one_ne_zero⟩
      (fun p hp => (hRaw1Fib p hp).2.2.2.1)
  obtain ⟨Ω_sb, r_sq_ang_bar, rZ_sq_bar, rTh_sq_bar, hΩsbO, hp0sb, hΩsbM, hrsqAngB, hrsqAngB_lt, hrZsqB, hrZsqBle, hrThsqB, hrThsqBle, hMapSq1B, hMapSq2B⟩ :=
    s33b2b1a_shrink_sq_one hB1a0 hΩmbO hp0mb hΩmbRaw hrpreSqB hrVstB hrZstB hrThstB hrmidB hrmidB_lt hrZmidB hrZmidBle hrThmidB hrThmidBle
      hrmid hrZmid hrThmid hqsVs2 hrZs2 hrThs2 (fun _ h => (hVmodBSubAll h).1.1) (fun _ h => (hVmodBSubAll h).2)
      (min_le_right _ _) (min_le_right _ _) hrZs2le hrThs2le hχBar0 hPhiStBAn hT0_B.2 (fun pbar hpbar => (hPhiStBFib pbar hpbar).2.2.2.1)
      hΦStdBarAn ⟨((hRaw2Fib p₀bar hp0rawB).1 q_s_raw hqsVs2).2.2.1, ((hRaw2Fib p₀bar hp0rawB).1 q_s_raw hqsVs2).2.2.2.2.2 1 one_ne_zero⟩
      (fun pbar hpbar => (hRaw2Fib pbar hpbar).2.2.2.1)
  obtain ⟨Ω_loc, hΩlocO, hp0loc, hΩlocSub, hΩlocSym⟩ := s33b2b1a_sym_open p₀ (Ω_s ∩ h4ConjParamV1 ⁻¹' Ω_sb)
    (hΩsO.inter (hΩsbO.preimage s33b2b1a_conjParam_cont)) ⟨hp0s, hp0sb⟩
  let Ω_loc_bar : Set (H1PassiveParameterV1 k) := h4ConjParamV1 ⁻¹' Ω_loc
  have hLocS : Ω_loc ⊆ Ω_s := hΩlocSub.trans Set.inter_subset_left
  have hLocM : Ω_loc ⊆ Ω_m := hLocS.trans hΩsM
  have hLocRaw : Ω_loc ⊆ Ω_raw := hLocM.trans hΩmRaw
  have hLocBarS : Ω_loc_bar ⊆ Ω_sb := fun pbar hpbar => by have h1 := (hΩlocSub hpbar).2; rwa [Set.mem_preimage, s33b2b1a_conjParam_invol] at h1
  have hLocBarM : Ω_loc_bar ⊆ Ω_mb := hLocBarS.trans hΩsbM
  have hLocBarRaw : Ω_loc_bar ⊆ h4ConjParamV1 ⁻¹' Ω_raw := hLocBarM.trans hΩmbRaw
  obtain ⟨iso, isoInv, hIso⟩ := hB1a1.1 F c_t Ω_loc q_t rV_st rZ_st rTh_st r_mod rZ_mod rTh_mod
    U_st_rev phi_st phiInv_st straight straightInv (hLocRaw.trans (hΩrawSub.trans hΩmF))
    (fun p hp => (hCtxT p (hLocRaw hp)).1) hrVst hVstSub hrZst hrThst hrmod hVmodSubRst
    hrZmod ((min_le_left _ _).trans hrZt1le) hrThmod ((min_le_left _ _).trans hrTht1le)
    hUrevStO hUrevStC (fun p hp => (hUrevStSub.trans (s33b2b1a_h2ConicTube_mono hrtgt_lt.le)).trans (hQFib p (hLocRaw hp)).2.1)
    (hPhiStAn.mono (Set.prod_mono hLocRaw Subset.rfl)) (hPhiInvStAn.mono (Set.prod_mono hLocRaw Subset.rfl))
    (fun p hp => hPhiStFib p (hLocRaw hp))
  obtain ⟨iso_bar, isoInv_bar, hIsoBar⟩ := hB1a1.1 F c_s Ω_loc_bar q_s_raw
    rV_st_bar rZ_st_bar rTh_st_bar r_mod_bar rZ_mod_bar rTh_mod_bar
    U_st_rev_bar phi_st_bar phiInv_st_bar straight_bar straightInv_bar
    (fun pbar hpbar => hΩbarF (hΩrawSub (hLocRaw hpbar)))
    (fun pbar hpbar => (hCtxS pbar (hLocBarRaw hpbar)).1) hrVstB hVstBSub hrZstB hrThstB hrmodB hVmodBSubRst
    hrZmodB ((min_le_right _ _).trans hrZs2le) hrThmodB ((min_le_right _ _).trans hrThs2le)
    hUrevStBO hUrevStBC (fun pbar hpbar => (hUrevStBSub.trans (s33b2b1a_h2ConicTube_mono hrtgtB_lt.le)).trans (hQBarFib pbar (hLocBarRaw hpbar)).2.1)
    (hPhiStBAn.mono (Set.prod_mono hLocBarRaw Subset.rfl)) (hPhiInvStBAn.mono (Set.prod_mono hLocBarRaw Subset.rfl))
    (fun pbar hpbar => hPhiStBFib pbar (hLocBarRaw hpbar))
  have hModTubeSub : h3Tube (Metric.ball q_t r_mod) rZ_mod rTh_mod ⊆ h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st :=
    s33b2b1a_h3Tube_mono (Metric.ball_subset_ball hVmodSubRst) ((min_le_left _ _).trans hrZt1le) ((min_le_left _ _).trans hrTht1le)
  have hModTubeBSub : h3Tube (Metric.ball q_s_raw r_mod_bar) rZ_mod_bar rTh_mod_bar ⊆ h3Tube (Metric.ball q_s_raw rV_st_bar) rZ_st_bar rTh_st_bar :=
    s33b2b1a_h3Tube_mono (Metric.ball_subset_ball hVmodBSubRst) ((min_le_right _ _).trans hrZs2le) ((min_le_right _ _).trans hrThs2le)
  have hSubVs1 : s33b2b1a_conjAng ⁻¹' Metric.ball q_s_raw r_mod_bar ⊆ V_s1 := fun q hq => by
    have h1 := (hVmodBSubAll hq).1.2; change s33b2b1a_conjAng (s33b2b1a_conjAng q) ∈ V_s1 at h1; rwa [s33b2b1a_conjAng_invol] at h1
  have hSubVt2 : s33b2b1a_conjAng ⁻¹' Metric.ball q_t r_mod ⊆ V_t2 := fun q hq => by
    have h1 := (hVmodSubAll hq).1.2; change s33b2b1a_conjAng (s33b2b1a_conjAng q) ∈ V_t2 at h1; rwa [s33b2b1a_conjAng_invol] at h1
  exact hG ⟨((Ω_loc, r_0, r_tgt, r_ov, r_0_bar, r_tgt_bar, r_ov_bar),
    (Φ, Φ_bar, c, c_bar,
     U_src_q, U_tgt_q, U_rev_q, U_inv_q, U_src_q_bar, U_tgt_q_bar, U_rev_q_bar, U_inv_q_bar,
     kQ, kInv, kQ_bar, kInv_bar),
    (r_mod, r_mid, r_sq_ang, r_mod_bar, r_mid_bar, r_sq_ang_bar,
     rZ_mod, rTh_mod, rZ_mid, rTh_mid, rZ_sq, rTh_sq,
     rZ_mod_bar, rTh_mod_bar, rZ_mid_bar, rTh_mid_bar, rZ_sq_bar, rTh_sq_bar),
    (U_st_rev, U_st_rev_bar, phi_st, phiInv_st, phi_st_bar, phiInv_st_bar,
     straight, straightInv, straight_bar, straightInv_bar, iso, isoInv, iso_bar, isoInv_bar),
    (V_t1, V_s1, V_s2, V_t2, rZ_t1, rTh_t1, rZ_s1, rTh_s1, rZ_s2, rTh_s2, rZ_t2, rTh_t2),
    (χ, χInv, χ_bar, χInv_bar, lam, J, lam_bar, J_bar, A, AInv, A_bar, AInv_bar)),
    ⟨hΩlocO, hp0loc, hLocRaw.trans hΩrawSub, hΩlocSym,
    fun p hp => hCtxT p (hLocRaw hp), fun pbar hpbar => hCtxS pbar (hLocBarRaw hpbar),
    ⟨hrov, hrov_lt, hrtgt_lt, hr0Cap⟩, ⟨hrovB, hrovB_lt, hrtgtB_lt, hr0BCap⟩,
    ⟨hrsqAng, hrsqAng_lt, hrmid_lt, (Metric.ball_subset_ball hVmodSubRst).trans hVstSub⟩,
    ⟨hrsqAngB, hrsqAngB_lt, hrmidB_lt, (Metric.ball_subset_ball hVmodBSubRst).trans hVstBSub⟩,
    ⟨hrZsq, hrZsqle, hrZmidle, min_le_left _ _, min_le_right _ _⟩,
    ⟨hrThsq, hrThsqle, hrThmidle, min_le_left _ _, min_le_right _ _⟩,
    ⟨hrZsqB, hrZsqBle, hrZmidBle, min_le_left _ _, min_le_right _ _⟩,
    ⟨hrThsqB, hrThsqBle, hrThmidBle, min_le_left _ _, min_le_right _ _⟩⟩,
    ⟨hΦAn.mono (Set.prod_mono hLocRaw Subset.rfl), fun p hp => hQFib p (hLocRaw hp),
    hUsrcO, hUsrcC, hUsrcS, hUtgtO, hUtgtC, hUtgtS, hUrevO, hUrevC, hUrevS, hUinvO, hUinvC, hUinvS,
    hTubeInv, hTubeRev, fun p hp => hkQFib p (hLocRaw hp),
    fun Ω'' V_src V_tgt m P h1 h2 => hkQAn Ω'' V_src V_tgt m P h1 (h2.trans hLocRaw),
    fun Ω'' V_tgt V_rev m P h1 h2 => hkInvAn Ω'' V_tgt V_rev m P h1 (h2.trans hLocRaw)⟩,
    ⟨hΦBarAn.mono (Set.prod_mono hLocBarRaw Subset.rfl), fun pbar hpbar => hQBarFib pbar (hLocBarRaw hpbar),
    hUsrcBO, hUsrcBC, hUsrcBS, hUtgtBO, hUtgtBC, hUtgtBS, hUrevBO, hUrevBC, hUrevBS, hUinvBO, hUinvBC, hUinvBS,
    hTubeInvB, hTubeRevB, fun pbar hpbar => hkQBarFib pbar (hLocBarRaw hpbar),
    fun Ω'' V_src V_tgt m P h1 h2 => hkQBarAn Ω'' V_src V_tgt m P h1 (h2.trans hLocBarRaw),
    fun Ω'' V_tgt V_rev m P h1 h2 => hkInvBarAn Ω'' V_tgt V_rev m P h1 (h2.trans hLocBarRaw)⟩,
    ⟨hUrevStO, hUrevStC, hUrevStSub, hPhiStAn.mono (Set.prod_mono hLocRaw hModTubeSub), hPhiInvStAn.mono (Set.prod_mono hLocRaw Subset.rfl),
    fun Ω'' V_src V_tgt m P hΩ''o hΩ''s hVso hVsc _ hVto hVtc hVtSub hMaps hP =>
      hSubSt Ω'' (V_src ∩ U_st_rev) V_tgt m P hΩ''o (hΩ''s.trans hLocRaw) (hVso.inter hUrevStO)
        (fun z ⟨h1, h2⟩ c' hc' => ⟨hVsc z h1 c' hc', hUrevStC z h2 c' hc'⟩) Set.inter_subset_right hVto hVtc (hVtSub.trans hModTubeSub)
        (fun p hp q hq => ⟨hMaps p hp hq, (hPhiStFib p (hLocRaw (hΩ''s hp))).1 (hModTubeSub (hVtSub hq))⟩)
        (s33b2b1a_f4Family_restrict hP hΩ''o Subset.rfl (hVso.inter hUrevStO) (fun z ⟨h1, h2⟩ c' hc' => ⟨hVsc z h1 c' hc', hUrevStC z h2 c' hc'⟩) Set.inter_subset_left),
    fun p hp => let hF := hPhiStFib p (hLocRaw hp); s33b2b1a_st_fib_one F (hCtxT p (hLocRaw hp)) hrpreSq_lt hUrevStSub hrZmod hrThmod hrZsq hrThsq
      (s33b2b1a_h3Tube_mono (Metric.ball_subset_ball (hrsqAng_lt.le.trans hrmid_lt.le)) (hrZsqle.trans hrZmidle) (hrThsqle.trans hrThmidle))
      hModTubeSub (hMapPreSq p (hLocRaw hp)) (hMapSq2 p (hLocS hp)) hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.2.1 hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.2 (hIso p hp),
    hUrevStBO, hUrevStBC, hUrevStBSub, hPhiStBAn.mono (Set.prod_mono hLocBarRaw hModTubeBSub), hPhiInvStBAn.mono (Set.prod_mono hLocBarRaw Subset.rfl),
    fun Ω'' V_src V_tgt m P hΩ''o hΩ''s hVso hVsc _ hVto hVtc hVtSub hMaps hP =>
      hSubStB Ω'' (V_src ∩ U_st_rev_bar) V_tgt m P hΩ''o (hΩ''s.trans hLocBarRaw) (hVso.inter hUrevStBO)
        (fun z ⟨h1, h2⟩ c' hc' => ⟨hVsc z h1 c' hc', hUrevStBC z h2 c' hc'⟩) Set.inter_subset_right hVto hVtc (hVtSub.trans hModTubeBSub)
        (fun pbar hpbar q hq => ⟨hMaps pbar hpbar hq, (hPhiStBFib pbar (hLocBarRaw (hΩ''s hpbar))).1 (hModTubeBSub (hVtSub hq))⟩)
        (s33b2b1a_f4Family_restrict hP hΩ''o Subset.rfl (hVso.inter hUrevStBO) (fun z ⟨h1, h2⟩ c' hc' => ⟨hVsc z h1 c' hc', hUrevStBC z h2 c' hc'⟩) Set.inter_subset_left),
    fun pbar hpbar => let hF := hPhiStBFib pbar (hLocBarRaw hpbar); s33b2b1a_st_fib_one F (hCtxS pbar (hLocBarRaw hpbar)) hrpreSqB_lt hUrevStBSub hrZmodB hrThmodB hrZsqB hrThsqB
      (s33b2b1a_h3Tube_mono (Metric.ball_subset_ball (hrsqAngB_lt.le.trans hrmidB_lt.le)) (hrZsqBle.trans hrZmidBle) (hrThsqBle.trans hrThmidBle))
      hModTubeBSub (hMapPreSqB pbar (hLocBarRaw hpbar)) (hMapSq2B pbar (hLocBarS hpbar)) hF.1 hF.2.1 hF.2.2.1 hF.2.2.2.2.1 hF.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.1 hF.2.2.2.2.2.2.2.2.2.2 (hIsoBar pbar hpbar)⟩,
    ⟨hVt1O, fun q hq => (hVmodSubAll hq).1.1, hVs1O, hSubVs1, hrZt1, hrTht1, hrZs1, hrThs1,
    hΦStdAn.mono (Set.prod_mono hLocRaw Subset.rfl), hΦStdInvAn.mono (Set.prod_mono hLocRaw Subset.rfl),
    hχAn.mono (Set.prod_mono hLocRaw Subset.rfl), hχInvAn.mono (Set.prod_mono hLocRaw Subset.rfl), hJAn.mono (Set.prod_mono hLocRaw Subset.rfl),
    ⟨fun p hp => hA1Fam.1 p (hLocRaw hp), fun r => (hA1Fam.2.1 r).mono (Set.prod_mono hLocRaw Subset.rfl),
     fun K_p K_q hKp hKs hKq hKqs => hA1Fam.2.2 K_p K_q hKp (hKs.trans hLocRaw) hKq hKqs⟩,
    fun p hp => ⟨hMapMid2 p (hLocM hp),
      s33b2b1a_chi_maps hrZmid hrThmid (fun q hq => (hVmodSubAll (Metric.ball_subset_ball hrmid_lt.le hq)).1.1)
        (hMapMid1 p (hLocM hp)) (fun q hq => ((hRaw1Fib p (hLocRaw hp)).1 q hq).2.2.2.2.2 1 one_ne_zero),
      hMapMid1 p (hLocM hp),
      s33b2b1a_chi_maps hrZsq hrThsq (fun q hq => (hVmodSubAll (Metric.ball_subset_ball (hrsqAng_lt.le.trans hrmid_lt.le) hq)).1.1)
        (hMapSq1 p (hLocS hp)) (fun q hq => ((hRaw1Fib p (hLocRaw hp)).1 q hq).2.2.2.2.2 1 one_ne_zero),
      hMapSq1 p (hLocS hp), hRaw1Fib p (hLocRaw hp)⟩,
    fun Ω'' V1 V2 m P h1 h2 => hPsi1An Ω'' V1 V2 m P h1 (h2.trans hLocRaw)⟩,
    ⟨hVs2O, fun q hq => (hVmodBSubAll hq).1.1, hVt2O, hSubVt2, hrZs2, hrThs2, hrZt2, hrTht2,
    hΦStdBarAn.mono (Set.prod_mono hLocBarRaw Subset.rfl), hΦStdInvBarAn.mono (Set.prod_mono hLocBarRaw Subset.rfl),
    hχBarAn.mono (Set.prod_mono hLocBarRaw Subset.rfl), hχInvBarAn.mono (Set.prod_mono hLocBarRaw Subset.rfl), hJBarAn.mono (Set.prod_mono hLocBarRaw Subset.rfl),
    ⟨fun pbar hpbar => hA2Fam.1 pbar (hLocBarRaw hpbar), fun r => (hA2Fam.2.1 r).mono (Set.prod_mono hLocBarRaw Subset.rfl),
     fun K_p K_q hKp hKs hKq hKqs => hA2Fam.2.2 K_p K_q hKp (hKs.trans hLocBarRaw) hKq hKqs⟩,
    fun pbar hpbar => ⟨hMapMid2B pbar (hLocBarM hpbar),
      s33b2b1a_chi_maps hrZmidB hrThmidB (fun q hq => (hVmodBSubAll (Metric.ball_subset_ball hrmidB_lt.le hq)).1.1)
        (hMapMid1B pbar (hLocBarM hpbar)) (fun q hq => ((hRaw2Fib pbar (hLocBarRaw hpbar)).1 q hq).2.2.2.2.2 1 one_ne_zero),
      hMapMid1B pbar (hLocBarM hpbar),
      s33b2b1a_chi_maps hrZsqB hrThsqB (fun q hq => (hVmodBSubAll (Metric.ball_subset_ball (hrsqAngB_lt.le.trans hrmidB_lt.le) hq)).1.1)
        (hMapSq1B pbar (hLocBarS hpbar)) (fun q hq => ((hRaw2Fib pbar (hLocBarRaw hpbar)).1 q hq).2.2.2.2.2 1 one_ne_zero),
      hMapSq1B pbar (hLocBarS hpbar), hRaw2Fib pbar (hLocBarRaw hpbar)⟩,
    fun Ω'' V1 V2 m P h1 h2 => hPsi2An Ω'' V1 V2 m P h1 (h2.trans hLocBarRaw)⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
