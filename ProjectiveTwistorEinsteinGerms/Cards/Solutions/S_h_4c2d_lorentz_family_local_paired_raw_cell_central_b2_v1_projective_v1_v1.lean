module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_paired_raw_cell_central_b2_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_ball_and_symplect_central_b2_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_one_dir_raw_and_iso_central_b2_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_local_paired_darboux_quant_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_straight_geom_v1_projective_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_subchart_quant_v1
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Proof of S3 Helper S3.3b2b1a2 (`S_h_4c2d_lorentz_family_local_paired_raw_cell_central_b2_v1_projective_v1_v1`)
First half of `s3-3b2b1a`: builds the 5-level contact ladder, local paired Darboux quantizations,
jointly holomorphic straightenings, and dual-direction raw standard intertwiners on `Ω_raw`. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix Classical

private lemma s33b2b1a2_conjVec_invol {m : ℕ} (v : Fin m → ℂ) : conjVec (conjVec v) = v :=
  funext fun l => star_star (v l)

private lemma s33b2b1a2_conjVec_cont {m : ℕ} : Continuous (conjVec (N := m)) :=
  continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l)

private lemma s33b2b1a2_conjParam_invol {k : ℕ} (p : H1PassiveParameterV1 k) :
    h4ConjParamV1 (h4ConjParamV1 p) = p :=
  Prod.ext (s33b2b1a2_conjVec_invol p.1) (star_star p.2)

private lemma s33b2b1a2_conjParam_cont {k : ℕ} : Continuous (h4ConjParamV1 (k := k)) :=
  (s33b2b1a2_conjVec_cont.comp continuous_fst).prodMk (Complex.continuous_conj.comp continuous_snd)

private lemma s33b2b1a2_p9ToH2_dist (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  have h1 : ∀ v : P9Pt, ‖p9ToH2Pt v‖ = ‖v‖ := fun v => by
    rw [show ‖p9ToH2Pt v‖ = max ‖v 0‖ (max (max ‖v 1‖ ‖v 4‖) (max ‖v 2‖ ‖v 3‖)) by
          simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ],
        show ‖v‖ = max ‖v 0‖ (max ‖v 1‖ (max ‖v 2‖ (max ‖v 3‖ ‖v 4‖))) by
          simp [Pi.norm_def, Fin.univ_succ]]
    simp only [max_assoc]; congr 1; ac_rfl
  rw [dist_eq_norm, ← h1 (x - y),
    show p9ToH2Pt (x - y) = p9ToH2Pt x - p9ToH2Pt y from
      Prod.ext rfl (Prod.ext (funext fun l => by fin_cases l <;> rfl) (funext fun l => by fin_cases l <;> rfl))]

private lemma s33b2b1a2_h2ConicTube_mem_iff (y₀ : P9Pt) (r : ℝ) (q : F1PhasePt) :
    q ∈ h2ConicTube (p9ToH2Pt y₀) r ↔ q.2 0 ≠ 0 ∧ f1PhaseToContact q ∈ Metric.ball y₀ r := by
  simp only [h2ConicTube, Metric.mem_ball, s33b2b1a2_p9ToH2_dist]; rfl

private lemma s33b2b1a2_h2ConicTube_open (y₀ : P9Pt) (r : ℝ) : IsOpen (h2ConicTube (p9ToH2Pt y₀) r) := by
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
  have hO0 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hEq : h2ConicTube (p9ToH2Pt y₀) r = {q : F1PhasePt | q.2 0 ≠ 0} ∩ f1PhaseToContact ⁻¹' Metric.ball y₀ r := by
    ext q; exact s33b2b1a2_h2ConicTube_mem_iff y₀ r q
  rw [hEq]; exact hC.isOpen_inter_preimage hO0 Metric.isOpen_ball

private lemma s33b2b1a2_h2ConicTube_conic (y₀ : P9Pt) (r : ℝ) : f1IsConic (h2ConicTube (p9ToH2Pt y₀) r) := by
  intro q hq c hc; rw [s33b2b1a2_h2ConicTube_mem_iff] at hq ⊢; refine ⟨mul_ne_zero hc hq.1, ?_⟩
  have hEq : f1PhaseToContact (q.1, c • q.2) = f1PhaseToContact q := by
    ext l; fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ hc]
  rw [hEq]; exact hq.2

private lemma s33b2b1a2_h2ConicTube_mono {y₀ : P9Pt} {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) :
    h2ConicTube (p9ToH2Pt y₀) r₁ ⊆ h2ConicTube (p9ToH2Pt y₀) r₂ := fun _ ⟨h0, hr⟩ => ⟨h0, hr.trans_le h⟩

private lemma s33b2b1a2_h3Tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) : IsOpen (h3Tube V rZ rTh) := by
  have hO0 : IsOpen {q : F1PhasePt | q.2 0 ≠ 0} := isOpen_ne.preimage ((continuous_apply 0).comp continuous_snd)
  have hOB : IsOpen {q : F1PhasePt | h3BaseQ q ∈ V} := hVo.preimage (continuous_pi fun l => by
    fin_cases l
    · exact (continuous_apply 1).comp continuous_fst
    · exact (continuous_apply 2).comp continuous_fst)
  have hOZ : IsOpen {q : F1PhasePt | ‖q.1 0‖ < rZ} := isOpen_lt ((continuous_apply 0).comp continuous_fst).norm continuous_const
  have hO1 : IsOpen ({q : F1PhasePt | q.2 0 ≠ 0} ∩ {q : F1PhasePt | ‖q.2 1 / q.2 0‖ < rTh}) :=
    ((((continuous_apply 1).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage hO0 (isOpen_Iio)
  have hO2 : IsOpen ({q : F1PhasePt | q.2 0 ≠ 0} ∩ {q : F1PhasePt | ‖q.2 2 / q.2 0‖ < rTh}) :=
    ((((continuous_apply 2).comp continuous_snd).continuousOn.div
      ((continuous_apply 0).comp continuous_snd).continuousOn fun _ h => h).norm).isOpen_inter_preimage hO0 (isOpen_Iio)
  have hEq : h3Tube V rZ rTh = ({q : F1PhasePt | q.2 0 ≠ 0} ∩ {q : F1PhasePt | ‖q.2 1 / q.2 0‖ < rTh}) ∩
      ({q : F1PhasePt | q.2 0 ≠ 0} ∩ {q : F1PhasePt | ‖q.2 2 / q.2 0‖ < rTh}) ∩
      ({q : F1PhasePt | h3BaseQ q ∈ V} ∩ {q : F1PhasePt | ‖q.1 0‖ < rZ}) := by
    ext q; simp only [h3Tube, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  rw [hEq]; exact (hO1.inter hO2).inter (hOB.inter hOZ)

private lemma s33b2b1a2_h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) : f1IsConic (h3Tube V rZ rTh) := by
  intro q hq c hc
  refine ⟨mul_ne_zero hc hq.1, hq.2.1, hq.2.2.1, ?_, ?_⟩
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.1
  · simpa [Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc] using hq.2.2.2.2

private lemma s33b2b1a2_sheaf_restrict {U1 U2 V1 V2 : Set F1PhasePt} {op : F1ZSym → F1ZSym}
    {φ : F1PhasePt → F1PhasePt} (h : f1IsSheafLocalOpMap U1 U2 op φ)
    (h1 : V1 ⊆ U1) (h2 : V2 ⊆ U2) : f1IsSheafLocalOpMap V1 V2 op φ :=
  fun W1 W2 hW1o hW1c hW1s hW2o hW2c hW2s hM =>
    h W1 W2 hW1o hW1c (hW1s.trans h1) hW2o hW2c (hW2s.trans h2) hM

private lemma s33b2b1a2_f4Family_restrict {k : ℕ} {m : ℤ} {Ω₁ Ω₂ : Set (H1PassiveParameterV1 k)}
    {V₁ V₂ : Set F1PhasePt} {P : H1PassiveParameterV1 k → F1ZSym}
    (hP : f4FamilyIsAnalytic m Ω₁ V₁ P) (hΩ2o : IsOpen Ω₂) (hΩ : Ω₂ ⊆ Ω₁)
    (hV2o : IsOpen V₂) (hV2c : f1IsConic V₂) (hV : V₂ ⊆ V₁) : f4FamilyIsAnalytic m Ω₂ V₂ P :=
  ⟨⟨hΩ2o, hV2o, hV2c,
    fun μ hμ r hr q hq => hP.1.2.2.2.1 μ (hΩ hμ) r hr q (hV hq),
    fun r => ⟨(hP.1.2.2.2.2 r).1.mono (Set.prod_mono hΩ hV),
      fun μ hμ q hq c hc => (hP.1.2.2.2.2 r).2 μ (hΩ hμ) q (hV hq) c hc⟩⟩,
   fun S K hSc hSs hKc hKs => hP.2 S K hSc (hSs.trans hΩ) hKc (hKs.trans hV)⟩

private lemma s33b2b1a2_p2c_c2p (y : P9Pt) (t : ℂ) (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext l; fin_cases l <;> simp [f1PhaseToContact, f1ContactToPhase, mul_div_cancel_left₀ _ ht]

private lemma s33b2b1a2_ball_shrink {k : ℕ} {Ω_in : Set (H1PassiveParameterV1 k)} {p₀ : H1PassiveParameterV1 k}
    {x₀ y₀ : P9Pt} {r_in r_out : ℝ} {f : H1PassiveParameterV1 k → P9Pt → P9Pt}
    (hΩo : IsOpen Ω_in) (hp₀ : p₀ ∈ Ω_in) (hr_in : 0 < r_in) (hr_out : 0 < r_out)
    (hf : ContinuousAt (fun q : H1PassiveParameterV1 k × P9Pt => f q.1 q.2) (p₀, x₀))
    (hf0 : f p₀ x₀ = y₀) :
    ∃ (Ω' : Set (H1PassiveParameterV1 k)) (r' : ℝ),
      IsOpen Ω' ∧ p₀ ∈ Ω' ∧ Ω' ⊆ Ω_in ∧ 0 < r' ∧ r' < r_in ∧
      ∀ p ∈ Ω', ∀ x ∈ Metric.closedBall x₀ r', f p x ∈ Metric.ball y₀ r_out := by
  have hEv : ∀ᶠ q : H1PassiveParameterV1 k × P9Pt in 𝓝 p₀ ×ˢ 𝓝 x₀, f q.1 q.2 ∈ Metric.ball y₀ r_out := by
    rw [← nhds_prod_eq]; exact hf.eventually (Metric.isOpen_ball.mem_nhds (by dsimp only; rw [hf0]; exact Metric.mem_ball_self hr_out))
  obtain ⟨U_p, hUp, V_x, hVx, hUV⟩ := Filter.eventually_prod_iff.mp hEv
  obtain ⟨W_p, hWpSub, hWpO, hp0W⟩ := _root_.mem_nhds_iff.mp hUp
  obtain ⟨ε, hε, hBε⟩ := Metric.mem_nhds_iff.mp hVx
  let r' : ℝ := min (r_in / 2) (ε / 2)
  refine ⟨Ω_in ∩ W_p, r', hΩo.inter hWpO, ⟨hp₀, hp0W⟩, Set.inter_subset_left,
    lt_min (half_pos hr_in) (half_pos hε), lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_in),
    fun p hp x hx => hUV (hWpSub hp.2) (hBε (Metric.closedBall_subset_ball
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε)) hx))⟩

set_option maxHeartbeats 400000 in
/-- Proof theorem for S3 Helper S3.3b2b1a2. -/
theorem S_h_4c2d_lorentz_family_local_paired_raw_cell_central_b2_v1_projective_v1_v1
    (hB1a0 : T_h_4c2d_lorentz_family_sky_ball_and_symplect_central_b2_v1_projective_v1)
    (hB1a1 : T_h_4c2d_lorentz_family_one_dir_raw_and_iso_central_b2_v1_projective_v1)
    (h2b1 : T_h_4c2d_lorentz_family_local_paired_darboux_quant_v1_projective_v1)
    (hStG : T_h_4c2d_lorentz_family_sky_straight_geom_v1_projective_v1)
    (hSubQ : T_h_4c2d_lorentz_family_subchart_quant_v1) :
    T_h_4c2d_lorentz_family_local_paired_raw_cell_central_b2_v1_projective_v1 := by
  intro k ι V E U C α β _ _ _ _ _ _ _ a Tin Rrad D L O sites F Ω_m ρ_base
    J_aff_orig J_aff_orig_bar p₀ c_t c_s q_t q_s_raw r_cap r_cap_bar
    Ωbar_m p₀bar i j σ_t σ_s y_s u_s Cf CfBar
    hΩmF hΩbarF hp₀Ω hp₀Core hp₀barCore hJComp hJCompBar hHaus hctCore hcsCore
    hrcap hrcapBar hMap0 hMap0Bar
  have hctAct := F.base.rootCore_actual c_t hctCore
  have hcsAct := F.base.rootCore_actual c_s hcsCore
  have hInT0 : AtlasInChart (O p₀.1 p₀.2).OY ((O p₀.1 p₀.2).Q 0 σ_t.1 σ_t.2 (q_t 0, q_t 1)) i := by
    obtain ⟨_, _, _, _, _, _, hSt⟩ := F.base.atlas_standard c_t (p₀, (0 : MPt)) hctAct.2.1
    exact ((F.base.locally_standard (p₀, (0 : MPt)) (F.base.rootParent_inside c_t hctAct.2.1)).2.1
      i (q_t 0, q_t 1) 1).mp (hSt.2.2.2.2.2.1 q_t hctAct.2.2 1 one_ne_zero) |>.2
  have hInS0 : AtlasInChart (O p₀bar.1 p₀bar.2).OY ((O p₀bar.1 p₀bar.2).Q 0 σ_s.1 σ_s.2 (q_s_raw 0, q_s_raw 1)) j := by
    obtain ⟨_, _, _, _, _, _, hSt⟩ := F.base.atlas_standard c_s (p₀bar, (0 : MPt)) hcsAct.2.1
    exact ((F.base.locally_standard (p₀bar, (0 : MPt)) (F.base.rootParent_inside c_s hcsAct.2.1)).2.1
      j (q_s_raw 0, q_s_raw 1) 1).mp (hSt.2.2.2.2.2.1 q_s_raw hcsAct.2.2 1 one_ne_zero) |>.2
  -- Step 1: Local paired Darboux coordinates & 4-tube contact quantization (`s3-2b1`)
  obtain ⟨Ω_q, r_big, r_big_bar, Φ, Φ_bar, c, c_bar,
      U_src_q, U_tgt_q, U_rev_q, U_inv_q, U_src_q_bar, U_tgt_q_bar, U_rev_q_bar, U_inv_q_bar,
      kQ, kInv, kQ_bar, kInv_bar,
      hΩqO, hp0q, hΩqSub, _, _, hrBig, hrBigBar, hΦAn, hΦBarAn, hcAn, hcBarAn, hΦ0, hΦBar0,
      hQFib, hQBarFib,
      hUsrcO, hUsrcC, hUsrcS, hUtgtO, hUtgtC, hUtgtS, hUrevO, hUrevC, hUrevS, hUinvO, hUinvC, hUinvS,
      hTubeInv, hTubeRev,
      hUsrcBO, hUsrcBC, hUsrcBS, hUtgtBO, hUtgtBC, hUtgtBS, hUrevBO, hUrevBC, hUrevBS, hUinvBO, hUinvBC, hUinvBS,
      hTubeInvB, hTubeRevB, hkQFib, hkQAn, hkInvAn, hkQBarFib, hkQBarAn, hkInvBarAn⟩ :=
    h2b1 F Ω_m ρ_base J_aff_orig J_aff_orig_bar p₀ σ_t.1 σ_t.2 (q_t 0, q_t 1)
      σ_s.1 σ_s.2 (q_s_raw 0, q_s_raw 1) i j hΩmF hΩbarF hp₀Ω hp₀Core hp₀barCore
      hJComp hJCompBar hInT0 hInS0 hMap0 hMap0Bar
  -- Step 2: 5-level contact radius ladder
  let r_0 : ℝ := min r_big r_cap
  let r_0_bar : ℝ := min r_big_bar r_cap_bar
  have hr0 : 0 < r_0 := lt_min hrBig hrcap
  have hr0Bar : 0 < r_0_bar := lt_min hrBigBar hrcapBar
  have hr0Le : r_0 ≤ r_big := min_le_left _ _
  have hr0BarLe : r_0_bar ≤ r_big_bar := min_le_left _ _
  have hp0barQ : p₀bar ∈ h4ConjParamV1 ⁻¹' Ω_q := by simpa [p₀bar, s33b2b1a2_conjParam_invol] using hp0q
  have hΦCont0 : ContinuousAt (fun x : H1PassiveParameterV1 k × P9Pt => conjVec (Φ x.1 x.2)) (p₀, y_s) :=
    s33b2b1a2_conjVec_cont.continuousAt.comp (hΦAn (p₀, y_s) ⟨hp0q, Metric.mem_ball_self hrBig⟩).continuousAt
  have hΦBarCont0 : ContinuousAt (fun x : H1PassiveParameterV1 k × P9Pt => conjVec (Φ_bar x.1 x.2)) (p₀bar, u_s) :=
    s33b2b1a2_conjVec_cont.continuousAt.comp (hΦBarAn (p₀bar, u_s) ⟨hp0barQ, Metric.mem_ball_self hrBigBar⟩).continuousAt
  obtain ⟨Ω_1, r_tgt, hΩ1O, hp01, hΩ1s, hrtgt, hrtgt_lt, hMapTgt⟩ :=
    s33b2b1a2_ball_shrink (f := fun p y => conjVec (Φ p y)) (x₀ := y_s) (y₀ := u_s) hΩqO hp0q hr0 hr0Bar hΦCont0
      (by rw [hΦ0, s33b2b1a2_conjVec_invol])
  obtain ⟨Ω_1b, r_tgt_bar, hΩ1bO, hp01b, hΩ1bs, hrtgtB, hrtgtB_lt, hMapTgtB⟩ :=
    s33b2b1a2_ball_shrink (f := fun p y => conjVec (Φ_bar p y)) (x₀ := u_s) (y₀ := y_s)
      (hΩqO.preimage s33b2b1a2_conjParam_cont) hp0barQ hr0Bar hr0 hΦBarCont0
      (by rw [hΦBar0, s33b2b1a2_conjVec_invol])
  obtain ⟨Ω_2, r_ov, hΩ2O, hp02, hΩ2s, hrov, hrov_lt, hMapOv⟩ :=
    s33b2b1a2_ball_shrink (f := fun p y => conjVec (Φ p y)) (x₀ := y_s) (y₀ := u_s) hΩ1O hp01 hrtgt hrtgtB hΦCont0
      (by rw [hΦ0, s33b2b1a2_conjVec_invol])
  obtain ⟨Ω_2b, r_ov_bar, hΩ2bO, hp02b, hΩ2bs, hrovB, hrovB_lt, hMapOvB⟩ :=
    s33b2b1a2_ball_shrink (f := fun p y => conjVec (Φ_bar p y)) (x₀ := u_s) (y₀ := y_s) hΩ1bO hp01b hrtgtB hrtgt hΦBarCont0
      (by rw [hΦBar0, s33b2b1a2_conjVec_invol])
  let r_sq : ℝ := r_ov / 2 / 2
  let r_sq_bar : ℝ := r_ov_bar / 2 / 2
  have hrsq : 0 < r_sq := by positivity
  have hrsqB : 0 < r_sq_bar := by positivity
  obtain ⟨Ω_3, r_pre_sq, hΩ3O, hp03, hΩ3s, hrpreSq, hrpreSq_lt, hMapPreSq⟩ :=
    s33b2b1a2_ball_shrink (f := fun p y => conjVec (Φ p y)) (x₀ := y_s) (y₀ := u_s) hΩ2O hp02 hrsq hrsqB hΦCont0
      (by rw [hΦ0, s33b2b1a2_conjVec_invol])
  obtain ⟨Ω_3b, r_pre_sq_bar, hΩ3bO, hp03b, hΩ3bs, hrpreSqB, hrpreSqB_lt, hMapPreSqB⟩ :=
    s33b2b1a2_ball_shrink (f := fun p y => conjVec (Φ_bar p y)) (x₀ := u_s) (y₀ := y_s) hΩ2bO hp02b hrsqB hrsq hΦBarCont0
      (by rw [hΦBar0, s33b2b1a2_conjVec_invol])
  let Ω_lad : Set (H1PassiveParameterV1 k) := Ω_3 ∩ h4ConjParamV1 ⁻¹' Ω_3b
  have hΩladO : IsOpen Ω_lad := hΩ3O.inter (hΩ3bO.preimage s33b2b1a2_conjParam_cont)
  have hp0lad : p₀ ∈ Ω_lad := ⟨hp03, hp03b⟩
  have hΩladQ : Ω_lad ⊆ Ω_q := fun _ hp => hΩ1s (hΩ2s (hΩ3s hp.1))
  -- Step 3: Jointly holomorphic straightenings landing inside `h2ConicTube y_s r_tgt` & `h2ConicTube u_s r_tgt_bar`
  have hInTubeT0 : f1ContactToPhase y_s 1 ∈ h2ConicTube (p9ToH2Pt y_s) r_tgt := by
    rw [s33b2b1a2_h2ConicTube_mem_iff, s33b2b1a2_p2c_c2p y_s 1 one_ne_zero]
    exact ⟨one_ne_zero, Metric.mem_ball_self hrtgt⟩
  have hInTubeS0 : f1ContactToPhase u_s 1 ∈ h2ConicTube (p9ToH2Pt u_s) r_tgt_bar := by
    rw [s33b2b1a2_h2ConicTube_mem_iff, s33b2b1a2_p2c_c2p u_s 1 one_ne_zero]
    exact ⟨one_ne_zero, Metric.mem_ball_self hrtgtB⟩
  obtain ⟨Ω_st, rV_st, rZ_st, rTh_st, U_src_st, U_st_rev, phi_st, phiInv_st, straight, straightInv,
      hΩstO, hp0st, hΩstSub, hXst, hrVst, hVstSub, hrZst, hrThst,
      _, _, hUsrcStSub, hUrevStO, hUrevStC, hUrevStSub, hPhiStAn, hPhiInvStAn, hPhiStFib, hStAn, _⟩ :=
    hStG F c_t p₀ q_t Ω_lad (h2ConicTube (p9ToH2Pt y_s) r_tgt) hctAct.2.1 hctAct.2.2 hΩladO hp0lad
      (hΩladQ.trans (hΩqSub.trans hΩmF)) (s33b2b1a2_h2ConicTube_open y_s r_tgt) (s33b2b1a2_h2ConicTube_conic y_s r_tgt)
      (fun p hp => (s33b2b1a2_h2ConicTube_mono (hrtgt_lt.le.trans hr0Le)).trans (hQFib p (hΩladQ hp)).2.1)
      hInTubeT0
  obtain ⟨Ω_st_bar, rV_st_bar, rZ_st_bar, rTh_st_bar, U_src_st_bar, U_st_rev_bar,
      phi_st_bar, phiInv_st_bar, straight_bar, straightInv_bar,
      hΩstBO, hp0stB, hΩstBSub, hXstB, hrVstB, hVstBSub, hrZstB, hrThstB,
      _, _, hUsrcStBSub, hUrevStBO, hUrevStBC, hUrevStBSub, hPhiStBAn, hPhiInvStBAn, hPhiStBFib, hStBAn, _⟩ :=
    hStG F c_s p₀bar q_s_raw (h4ConjParamV1 ⁻¹' Ω_st) (h2ConicTube (p9ToH2Pt u_s) r_tgt_bar)
      hcsAct.2.1 hcsAct.2.2 (hΩstO.preimage s33b2b1a2_conjParam_cont)
      (by simpa [p₀bar, s33b2b1a2_conjParam_invol] using hp0st)
      (fun pbar hpbar => hΩbarF (hΩqSub (hΩladQ (hΩstSub hpbar))))
      (s33b2b1a2_h2ConicTube_open u_s r_tgt_bar) (s33b2b1a2_h2ConicTube_conic u_s r_tgt_bar)
      (fun pbar hpbar => (s33b2b1a2_h2ConicTube_mono (hrtgtB_lt.le.trans hr0BarLe)).trans
        (hQBarFib pbar (hΩladQ (hΩstSub hpbar))).2.1)
      hInTubeS0
  obtain ⟨Ω_mp, hΩmpSub, hΩmpO, hp0mp⟩ := _root_.mem_nhds_iff.mp
    ((continuousAt_id.prodMk continuousAt_const).eventually (F.modPatch_locally_constant c_t (p₀, (0 : MPt)) hctAct.2.1))
  obtain ⟨Ω_mpB, hΩmpBSub, hΩmpBO, hp0mpB⟩ := _root_.mem_nhds_iff.mp
    ((continuousAt_id.prodMk continuousAt_const).eventually (F.modPatch_locally_constant c_s (p₀bar, (0 : MPt)) hcsAct.2.1))
  let Ω_st2 : Set (H1PassiveParameterV1 k) := Ω_st ∩ h4ConjParamV1 ⁻¹' Ω_st_bar ∩ Ω_mp ∩ h4ConjParamV1 ⁻¹' Ω_mpB
  have hΩst2O : IsOpen Ω_st2 :=
    ((hΩstO.inter (hΩstBO.preimage s33b2b1a2_conjParam_cont)).inter hΩmpO).inter
      (hΩmpBO.preimage s33b2b1a2_conjParam_cont)
  have hp0st2 : p₀ ∈ Ω_st2 := ⟨⟨⟨hp0st, hp0stB⟩, hp0mp⟩, hp0mpB⟩
  have hΩst2St : Ω_st2 ⊆ Ω_st := fun _ hp => hp.1.1.1
  have hΩst2Lad : Ω_st2 ⊆ Ω_lad := hΩst2St.trans hΩstSub
  have hΩst2Q : Ω_st2 ⊆ Ω_q := hΩst2Lad.trans hΩladQ
  have hΩst2BarSt : h4ConjParamV1 ⁻¹' Ω_st2 ⊆ Ω_st_bar := fun pbar hpbar => by
    have h1 := hpbar.1.1.2; rwa [Set.mem_preimage, s33b2b1a2_conjParam_invol] at h1
  have hStCoord : ∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω_st (h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st)
      (fun p => straight p (f1ZCoordY l)) := fun l =>
    hStAn U_st_rev (h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st) 0 (fun _ => f1ZCoordY l)
      hUrevStO hUrevStC (fun p hp => ((hUrevStSub.trans hUsrcStSub).trans
        (s33b2b1a2_h2ConicTube_mono (hrtgt_lt.le.trans hr0Le))).trans (hQFib p (hΩladQ (hΩstSub hp))).2.1)
      (s33b2b1a2_h3Tube_open Metric.isOpen_ball rZ_st rTh_st) (s33b2b1a2_h3Tube_conic _ _ _) Subset.rfl
      (fun p hp => (hPhiStFib p hp).1) (hB1a0.2.2.1 Ω_st U_st_rev hΩstO hUrevStO hUrevStC l)
  have hStBCoord : ∀ l : Fin 3, f4FamilyIsAnalytic 0 Ω_st_bar (h3Tube (Metric.ball q_s_raw rV_st_bar) rZ_st_bar rTh_st_bar)
      (fun pbar => straight_bar pbar (f1ZCoordY l)) := fun l =>
    hStBAn U_st_rev_bar (h3Tube (Metric.ball q_s_raw rV_st_bar) rZ_st_bar rTh_st_bar) 0 (fun _ => f1ZCoordY l)
      hUrevStBO hUrevStBC (fun pbar hpbar => ((hUrevStBSub.trans hUsrcStBSub).trans
        (s33b2b1a2_h2ConicTube_mono (hrtgtB_lt.le.trans hr0BarLe))).trans
        (hQBarFib pbar (hΩladQ (hΩstSub (hΩstBSub hpbar)))).2.1)
      (s33b2b1a2_h3Tube_open Metric.isOpen_ball rZ_st_bar rTh_st_bar) (s33b2b1a2_h3Tube_conic _ _ _) Subset.rfl
      (fun pbar hpbar => (hPhiStBFib pbar hpbar).1) (hB1a0.2.2.1 Ω_st_bar U_st_rev_bar hΩstBO hUrevStBO hUrevStBC l)
  have hSubSt := (hSubQ Ω_st U_st_rev (h3Tube (Metric.ball q_t rV_st) rZ_st rTh_st) phi_st phiInv_st straight straightInv
    hΩstO hUrevStO hUrevStC (fun _ h => ((hUrevStSub.trans hUsrcStSub) h).1)
    (s33b2b1a2_h3Tube_open Metric.isOpen_ball rZ_st rTh_st) (s33b2b1a2_h3Tube_conic _ _ _) (fun _ h => h.1)
    hPhiStAn hPhiInvStAn
    (fun p hp => by
      have hF := hPhiStFib p hp
      exact ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1,
        s33b2b1a2_sheaf_restrict hF.2.2.2.2.2.2.2.1
          (((hUrevStSub.trans hUsrcStSub).trans (s33b2b1a2_h2ConicTube_mono (hrtgt_lt.le.trans hr0Le))).trans
            (hQFib p (hΩladQ (hΩstSub hp))).2.1) Subset.rfl,
        hF.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2⟩)
    hStCoord).1
  have hSubStB := (hSubQ Ω_st_bar U_st_rev_bar (h3Tube (Metric.ball q_s_raw rV_st_bar) rZ_st_bar rTh_st_bar)
    phi_st_bar phiInv_st_bar straight_bar straightInv_bar
    hΩstBO hUrevStBO hUrevStBC (fun _ h => ((hUrevStBSub.trans hUsrcStBSub) h).1)
    (s33b2b1a2_h3Tube_open Metric.isOpen_ball rZ_st_bar rTh_st_bar) (s33b2b1a2_h3Tube_conic _ _ _) (fun _ h => h.1)
    hPhiStBAn hPhiInvStBAn
    (fun pbar hpbar => by
      have hF := hPhiStBFib pbar hpbar
      exact ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1,
        s33b2b1a2_sheaf_restrict hF.2.2.2.2.2.2.2.1
          (((hUrevStBSub.trans hUsrcStBSub).trans (s33b2b1a2_h2ConicTube_mono (hrtgtB_lt.le.trans hr0BarLe))).trans
            (hQBarFib pbar (hΩladQ (hΩstSub (hΩstBSub hpbar)))).2.1) Subset.rfl,
        hF.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2⟩)
    hStBCoord).1
  -- Step 4: Dual-direction raw standard intertwiners via `hB1a1.2`
  have hΩallO : IsOpen (Ω_m ∪ Ωbar_m) := hJComp.1.union (hJComp.1.preimage s33b2b1a2_conjParam_cont)
  have hΩallF : Ω_m ∪ Ωbar_m ⊆ F.param := Set.union_subset hΩmF hΩbarF
  obtain ⟨Ω_raw1, V_t1, V_s1, rZ_t1, rTh_t1, rZ_s1, rTh_s1, χ, χInv, lam, J, A, AInv,
      hR1_o, hR1_p0, hR1_sub, hR1_VtO, _, hR1_qt, _, hR1_VsO, _, hR1_qs, _,
      hR1_rZt, hR1_rZtLe, hR1_rTht, hR1_rThtLe, hR1_rZs, hR1_rZsLe, hR1_rThs, hR1_rThsLe,
      hR1_ΦAn, hR1_ΦIAn, hR1_χAn, hR1_χIAn, _, hR1_JAn, hR1_ptQ, hR1_ptΦ, hR1_ψAn, hR1_ptA, hR1_AGen⟩ :=
    hB1a1.2 F Ω_m (Ω_m ∪ Ωbar_m) Ω_st2 ρ_base J_aff_orig J_aff_orig_bar p₀ c_t c_s q_t q_s_raw
      r_0 r_ov r_0_bar r_tgt_bar Φ Φ_bar c U_src_q U_tgt_q U_rev_q U_inv_q kQ kInv
      rV_st rZ_st rTh_st rV_st_bar rZ_st_bar rTh_st_bar U_st_rev U_st_rev_bar
      phi_st phiInv_st phi_st_bar phiInv_st_bar straight straightInv straight_bar straightInv_bar
      hΩst2O hp0st2 (hΩst2Q.trans hΩqSub) Set.subset_union_left Set.subset_union_right hΩallO hΩallF
      hp₀barCore hJComp (hHaus p₀bar (Or.inr rfl))
      (fun p hp => ⟨hXst p (hΩst2St hp), hΩmpSub hp.1.2⟩)
      (fun pbar hpbar => ⟨hXstB pbar (hΩst2BarSt hpbar), hΩmpBSub (by simpa [s33b2b1a2_conjParam_invol] using hpbar.2)⟩)
      hrov (hrov_lt.le.trans hrtgt_lt.le) hrtgtB hrtgtB_lt.le hrVst hVstSub hrZst hrThst
      hrVstB hVstBSub hrZstB hrThstB hUrevStO hUrevStC (fun _ h => ((hUrevStSub.trans hUsrcStSub) h).1)
      hUrevStBO hUrevStBC (fun _ h => ((hUrevStBSub.trans hUsrcStBSub) h).1)
      (hΦAn.mono (Set.prod_mono hΩst2Q (Metric.ball_subset_ball hr0Le)))
      (hΦBarAn.mono (Set.prod_mono (fun _ hp => hΩst2Q hp) (Metric.ball_subset_ball hr0BarLe)))
      (hcAn.mono (Set.prod_mono hΩst2Q (Metric.ball_subset_ball hr0Le))) hΦ0
      (fun p hp =>
        ⟨fun y hy => hMapOv p (hΩ3s (hΩst2Lad hp).1) y (Metric.ball_subset_closedBall hy),
         fun u hu => hMapTgtB (h4ConjParamV1 p) (hΩ2bs (hΩ3bs (hΩst2Lad hp).2)) u (Metric.ball_subset_closedBall hu),
         fun y hy =>
           let hQ := (hQFib p (hΩst2Q hp)).2.2 y (Metric.ball_subset_ball hr0Le hy)
           ⟨hQ.1, hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2.1⟩,
         fun u hu => by simpa [s33b2b1a2_conjParam_invol] using ((hQBarFib (h4ConjParamV1 p) (by simpa [Set.mem_preimage, s33b2b1a2_conjParam_invol] using hΩst2Q hp)).2.2 u (Metric.ball_subset_ball hr0BarLe hu)).2.2.2.2.1⟩)
      ⟨(s33b2b1a2_h2ConicTube_mono hr0Le).trans hTubeInv, hUinvS,
       (s33b2b1a2_h2ConicTube_mono hr0BarLe).trans hTubeRev, hUrevS⟩
      (fun p hp =>
        let hK := hkQFib p (hΩst2Q hp)
        ⟨hK.2.2.2.2.2.1, hK.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2⟩)
      (fun Ω'' V_src V_tgt m P h1 h2 => hkQAn Ω'' V_src V_tgt m P h1 (h2.trans hΩst2Q))
      (hPhiStAn.mono (Set.prod_mono hΩst2St Subset.rfl)) (hPhiInvStAn.mono (Set.prod_mono hΩst2St Subset.rfl))
      (fun p hp =>
        let hF := hPhiStFib p (hΩst2St hp)
        ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1,
         s33b2b1a2_sheaf_restrict hF.2.2.2.2.2.2.2.1
           (((hUrevStSub.trans hUsrcStSub).trans (s33b2b1a2_h2ConicTube_mono (hrtgt_lt.le.trans hr0Le))).trans
             (hQFib p (hΩst2Q hp)).2.1) Subset.rfl,
         hF.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2⟩)
      (fun l => s33b2b1a2_f4Family_restrict (hStCoord l) hΩst2O hΩst2St
        (s33b2b1a2_h3Tube_open Metric.isOpen_ball rZ_st rTh_st) (s33b2b1a2_h3Tube_conic _ _ _) Subset.rfl)
      (hPhiStBAn.mono (Set.prod_mono hΩst2BarSt Subset.rfl)) (hPhiInvStBAn.mono (Set.prod_mono hΩst2BarSt Subset.rfl))
      (fun pbar hpbar =>
        let hF := hPhiStBFib pbar (hΩst2BarSt hpbar)
        ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1,
         s33b2b1a2_sheaf_restrict hF.2.2.2.2.2.2.2.1
           (((hUrevStBSub.trans hUsrcStBSub).trans (s33b2b1a2_h2ConicTube_mono (hrtgtB_lt.le.trans hr0BarLe))).trans
             (hQBarFib pbar (hΩst2Q hpbar)).2.1) Subset.rfl,
         hF.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2⟩)
      (fun l => s33b2b1a2_f4Family_restrict (hStBCoord l) (hΩst2O.preimage s33b2b1a2_conjParam_cont) hΩst2BarSt
        (s33b2b1a2_h3Tube_open Metric.isOpen_ball rZ_st_bar rTh_st_bar) (s33b2b1a2_h3Tube_conic _ _ _) Subset.rfl)
  have hΩbarPre : h4ConjParamV1 ⁻¹' Ωbar_m = Ω_m := by
    ext p; simp [Ωbar_m, Set.mem_preimage, s33b2b1a2_conjParam_invol]
  have hp0barRaw1 : p₀bar ∈ h4ConjParamV1 ⁻¹' Ω_raw1 := by simpa [p₀bar, s33b2b1a2_conjParam_invol] using hR1_p0
  have hRaw1BarSt2 : h4ConjParamV1 ⁻¹' Ω_raw1 ⊆ h4ConjParamV1 ⁻¹' Ω_st2 := fun _ hp => hR1_sub hp
  obtain ⟨Ω_raw2_bar, V_s2, V_t2, rZ_s2, rTh_s2, rZ_t2, rTh_t2, χ_bar, χInv_bar, lam_bar, J_bar, A_bar, AInv_bar,
      hR2_o, hR2_p0, hR2_sub, hR2_VsO, _, hR2_qs, _, hR2_VtO, _, hR2_qt, _,
      hR2_rZs, hR2_rZsLe, hR2_rThs, hR2_rThsLe, hR2_rZt, hR2_rZtLe, hR2_rTht, hR2_rThtLe,
      hR2_ΦAn, hR2_ΦIAn, hR2_χAn, hR2_χIAn, _, hR2_JAn, hR2_ptQ, hR2_ptΦ, hR2_ψAn, hR2_ptA, hR2_AGen⟩ :=
    hB1a1.2 F Ωbar_m (Ω_m ∪ Ωbar_m) (h4ConjParamV1 ⁻¹' Ω_raw1) ρ_base J_aff_orig_bar J_aff_orig p₀bar c_s c_t
      q_s_raw q_t r_0_bar r_ov_bar r_0 r_tgt Φ_bar Φ c_bar U_src_q_bar U_tgt_q_bar U_rev_q_bar U_inv_q_bar
      kQ_bar kInv_bar rV_st_bar rZ_st_bar rTh_st_bar rV_st rZ_st rTh_st U_st_rev_bar U_st_rev
      phi_st_bar phiInv_st_bar phi_st phiInv_st straight_bar straightInv_bar straight straightInv
      (hR1_o.preimage s33b2b1a2_conjParam_cont) hp0barRaw1 (fun pbar hpbar => hΩqSub (hΩst2Q (hR1_sub hpbar)))
      Set.subset_union_right (hΩbarPre.symm ▸ Set.subset_union_left) hΩallO hΩallF
      (by simpa [p₀bar, s33b2b1a2_conjParam_invol] using hp₀Core) hJCompBar
      (by simpa only [p₀bar, s33b2b1a2_conjParam_invol] using (hHaus p₀ (Or.inl rfl)))
      (fun pbar hpbar => ⟨hXstB pbar (hΩst2BarSt (hRaw1BarSt2 hpbar)),
        hΩmpBSub (by simpa [s33b2b1a2_conjParam_invol] using (hR1_sub hpbar).2)⟩)
      (fun p hp => by
        have hp' : p ∈ Ω_st2 := hR1_sub (by simpa [Set.mem_preimage, s33b2b1a2_conjParam_invol] using hp)
        exact ⟨hXst p (hΩst2St hp'), by simpa [p₀bar, s33b2b1a2_conjParam_invol] using hΩmpSub hp'.1.2⟩)
      hrovB (hrovB_lt.le.trans hrtgtB_lt.le) hrtgt hrtgt_lt.le hrVstB hVstBSub hrZstB hrThstB
      hrVst hVstSub hrZst hrThst hUrevStBO hUrevStBC (fun _ h => ((hUrevStBSub.trans hUsrcStBSub) h).1)
      hUrevStO hUrevStC (fun _ h => ((hUrevStSub.trans hUsrcStSub) h).1)
      (hΦBarAn.mono (Set.prod_mono (fun _ hp => hΩst2Q (hR1_sub hp)) (Metric.ball_subset_ball hr0BarLe)))
      (by
        have hSub : h4ConjParamV1 ⁻¹' (h4ConjParamV1 ⁻¹' Ω_raw1) ⊆ Ω_q := fun p hp =>
          hΩst2Q (hR1_sub (by simpa [Set.mem_preimage, s33b2b1a2_conjParam_invol] using hp))
        simpa [p₀bar, s33b2b1a2_conjParam_invol] using hΦAn.mono (Set.prod_mono hSub (Metric.ball_subset_ball hr0Le)))
      (hcBarAn.mono (Set.prod_mono (fun _ hp => hΩst2Q (hR1_sub hp)) (Metric.ball_subset_ball hr0BarLe)))
      (by simpa [p₀bar, s33b2b1a2_conjParam_invol] using hΦBar0)
      (fun pbar hpbar => by
        have hp' : h4ConjParamV1 pbar ∈ Ω_st2 := hR1_sub hpbar
        simpa [p₀bar, s33b2b1a2_conjParam_invol] using
          ⟨fun u hu => hMapOvB pbar (hΩ3bs (by simpa [s33b2b1a2_conjParam_invol] using (hΩst2Lad hp').2)) u
              (Metric.ball_subset_closedBall hu),
           fun y hy => hMapTgt (h4ConjParamV1 pbar) (hΩ2s (hΩ3s (hΩst2Lad hp').1)) y (Metric.ball_subset_closedBall hy),
           fun u hu =>
             let hQ := (hQBarFib pbar (hΩst2Q hp')).2.2 u (Metric.ball_subset_ball hr0BarLe hu)
             ⟨hQ.1, hQ.2.2.1, hQ.2.2.2.1, hQ.2.2.2.2.1⟩,
           fun y hy => by simpa [s33b2b1a2_conjParam_invol] using ((hQFib (h4ConjParamV1 pbar) (hΩst2Q hp')).2.2 y (Metric.ball_subset_ball hr0Le hy)).2.2.2.2.1⟩)
      (by simpa [p₀bar, s33b2b1a2_conjParam_invol] using
        ⟨(s33b2b1a2_h2ConicTube_mono hr0BarLe).trans hTubeInvB, hUinvBS,
         (s33b2b1a2_h2ConicTube_mono hr0Le).trans hTubeRevB, hUrevBS⟩)
      (fun pbar hpbar =>
        let hK := hkQBarFib pbar (hΩst2Q (hR1_sub hpbar))
        ⟨hK.2.2.2.2.2.1, hK.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2⟩)
      (fun Ω'' V_src V_tgt m P h1 h2 => hkQBarAn Ω'' V_src V_tgt m P h1 (fun _ hp => hΩst2Q (hR1_sub (h2 hp))))
      (hPhiStBAn.mono (Set.prod_mono (hRaw1BarSt2.trans hΩst2BarSt) Subset.rfl))
      (hPhiInvStBAn.mono (Set.prod_mono (hRaw1BarSt2.trans hΩst2BarSt) Subset.rfl))
      (fun pbar hpbar =>
        let hF := hPhiStBFib pbar (hΩst2BarSt (hRaw1BarSt2 hpbar))
        ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1,
         s33b2b1a2_sheaf_restrict hF.2.2.2.2.2.2.2.1
           (((hUrevStBSub.trans hUsrcStBSub).trans (s33b2b1a2_h2ConicTube_mono (hrtgtB_lt.le.trans hr0BarLe))).trans
             (hQBarFib pbar (hΩst2Q (hR1_sub hpbar))).2.1) Subset.rfl,
         hF.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2⟩)
      (fun l => s33b2b1a2_f4Family_restrict (hStBCoord l) (hR1_o.preimage s33b2b1a2_conjParam_cont)
        (hRaw1BarSt2.trans hΩst2BarSt)
        (s33b2b1a2_h3Tube_open Metric.isOpen_ball rZ_st_bar rTh_st_bar) (s33b2b1a2_h3Tube_conic _ _ _) Subset.rfl)
      (hPhiStAn.mono (Set.prod_mono (fun p hp => hΩst2St (hR1_sub (by simpa [Set.mem_preimage, s33b2b1a2_conjParam_invol] using hp))) Subset.rfl))
      (hPhiInvStAn.mono (Set.prod_mono (fun p hp => hΩst2St (hR1_sub (by simpa [Set.mem_preimage, s33b2b1a2_conjParam_invol] using hp))) Subset.rfl))
      (fun p hp => by
        have hp' : p ∈ Ω_st2 := hR1_sub (by simpa [Set.mem_preimage, s33b2b1a2_conjParam_invol] using hp)
        have hF := hPhiStFib p (hΩst2St hp')
        exact ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, hF.2.2.2.2.1, hF.2.2.2.2.2.1, hF.2.2.2.2.2.2.1,
         s33b2b1a2_sheaf_restrict hF.2.2.2.2.2.2.2.1
           (((hUrevStSub.trans hUsrcStSub).trans (s33b2b1a2_h2ConicTube_mono (hrtgt_lt.le.trans hr0Le))).trans
             (hQFib p (hΩst2Q hp')).2.1) Subset.rfl,
         hF.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.1, hF.2.2.2.2.2.2.2.2.2.2⟩)
      (fun l => s33b2b1a2_f4Family_restrict (hStCoord l) ((hR1_o.preimage s33b2b1a2_conjParam_cont).preimage s33b2b1a2_conjParam_cont)
        (fun p hp => hΩst2St (hR1_sub (by simpa [Set.mem_preimage, s33b2b1a2_conjParam_invol] using hp)))
        (s33b2b1a2_h3Tube_open Metric.isOpen_ball rZ_st rTh_st) (s33b2b1a2_h3Tube_conic _ _ _) Subset.rfl)
  -- Package on `Ω_raw = Ω_raw1 ∩ h4ConjParamV1 ⁻¹' Ω_raw2_bar`
  let Ω_raw : Set (H1PassiveParameterV1 k) := Ω_raw1 ∩ h4ConjParamV1 ⁻¹' Ω_raw2_bar
  have hΩrawO : IsOpen Ω_raw := hR1_o.inter (hR2_o.preimage s33b2b1a2_conjParam_cont)
  have hp0raw : p₀ ∈ Ω_raw := ⟨hR1_p0, hR2_p0⟩
  have hRawR1 : Ω_raw ⊆ Ω_raw1 := Set.inter_subset_left
  have hRawSt2 : Ω_raw ⊆ Ω_st2 := hRawR1.trans hR1_sub
  have hRawSt : Ω_raw ⊆ Ω_st := hRawSt2.trans hΩst2St
  have hRawLad : Ω_raw ⊆ Ω_lad := hRawSt2.trans hΩst2Lad
  have hRawQ : Ω_raw ⊆ Ω_q := hRawSt2.trans hΩst2Q
  have hRawBarR2 : h4ConjParamV1 ⁻¹' Ω_raw ⊆ Ω_raw2_bar := fun pbar hpbar => by
    have h1 := hpbar.2; rwa [Set.mem_preimage, s33b2b1a2_conjParam_invol] at h1
  have hRawBarSt : h4ConjParamV1 ⁻¹' Ω_raw ⊆ Ω_st_bar := fun pbar hpbar => hΩst2BarSt (hRawSt2 hpbar)
  exact ⟨Ω_raw, r_0, r_tgt, r_ov, r_pre_sq, r_0_bar, r_tgt_bar, r_ov_bar, r_pre_sq_bar,
    Φ, Φ_bar, c, c_bar,
    U_src_q, U_tgt_q, U_rev_q, U_inv_q, U_src_q_bar, U_tgt_q_bar, U_rev_q_bar, U_inv_q_bar,
    kQ, kInv, kQ_bar, kInv_bar,
    rV_st, rZ_st, rTh_st, rV_st_bar, rZ_st_bar, rTh_st_bar,
    U_st_rev, U_st_rev_bar, phi_st, phiInv_st, phi_st_bar, phiInv_st_bar,
    straight, straightInv, straight_bar, straightInv_bar,
    V_t1, V_s1, V_s2, V_t2, rZ_t1, rTh_t1, rZ_s1, rTh_s1, rZ_s2, rTh_s2, rZ_t2, rTh_t2,
    χ, χInv, χ_bar, χInv_bar, lam, J, lam_bar, J_bar, A, AInv, A_bar, AInv_bar,
    ⟨hΩrawO, hp0raw, hRawQ.trans hΩqSub,
      fun p hp => ⟨hXst p (hRawSt hp), hΩmpSub (hRawSt2 hp).1.2⟩,
      fun pbar hpbar => ⟨hXstB pbar (hRawBarSt hpbar), hΩmpBSub (by simpa [s33b2b1a2_conjParam_invol] using (hRawSt2 hpbar).2)⟩,
      ⟨hrpreSq, hrpreSq_lt, hrov, hrov_lt, hrtgt_lt, min_le_right _ _⟩,
      ⟨hrpreSqB, hrpreSqB_lt, hrovB, hrovB_lt, hrtgtB_lt, min_le_right _ _⟩,
      hΦ0, hΦBar0,
      hcAn.mono (Set.prod_mono hRawQ (Metric.ball_subset_ball hr0Le)),
      hcBarAn.mono (Set.prod_mono (fun _ hp => hRawQ hp) (Metric.ball_subset_ball hr0BarLe)),
      fun p hp => hMapPreSq p (hRawLad hp).1,
      fun pbar hpbar => hMapPreSqB pbar (by simpa [s33b2b1a2_conjParam_invol] using (hRawLad hpbar).2),
      ⟨hrVst, hVstSub, hrZst, hrThst⟩, ⟨hrVstB, hVstBSub, hrZstB, hrThstB⟩⟩,
    ⟨hΦAn.mono (Set.prod_mono hRawQ (Metric.ball_subset_ball hr0Le)),
      fun p hp =>
        ⟨(Metric.ball_subset_ball hr0Le).trans (hQFib p (hRawQ hp)).1,
         (s33b2b1a2_h2ConicTube_mono hr0Le).trans (hQFib p (hRawQ hp)).2.1,
         hMapTgt p (hΩ2s (hΩ3s (hRawLad hp).1)), hMapOv p (hΩ3s (hRawLad hp).1),
         fun y hy => (hQFib p (hRawQ hp)).2.2 y (Metric.ball_subset_ball hr0Le hy)⟩,
      hUsrcO, hUsrcC, hUsrcS, hUtgtO, hUtgtC, hUtgtS, hUrevO, hUrevC, hUrevS, hUinvO, hUinvC, hUinvS,
      (s33b2b1a2_h2ConicTube_mono hr0Le).trans hTubeInv,
      (s33b2b1a2_h2ConicTube_mono hr0BarLe).trans hTubeRev,
      fun p hp => hkQFib p (hRawQ hp),
      fun Ω'' V_src V_tgt m P h1 h2 => hkQAn Ω'' V_src V_tgt m P h1 (h2.trans hRawQ),
      fun Ω'' V_tgt V_rev m P h1 h2 => hkInvAn Ω'' V_tgt V_rev m P h1 (h2.trans hRawQ)⟩,
    ⟨hΦBarAn.mono (Set.prod_mono (fun _ hp => hRawQ hp) (Metric.ball_subset_ball hr0BarLe)),
      fun pbar hpbar =>
        ⟨(Metric.ball_subset_ball hr0BarLe).trans (hQBarFib pbar (hRawQ hpbar)).1,
         (s33b2b1a2_h2ConicTube_mono hr0BarLe).trans (hQBarFib pbar (hRawQ hpbar)).2.1,
         hMapTgtB pbar (hΩ2bs (hΩ3bs (by simpa [s33b2b1a2_conjParam_invol] using (hRawLad hpbar).2))),
         hMapOvB pbar (hΩ3bs (by simpa [s33b2b1a2_conjParam_invol] using (hRawLad hpbar).2)),
         fun u hu => (hQBarFib pbar (hRawQ hpbar)).2.2 u (Metric.ball_subset_ball hr0BarLe hu)⟩,
      hUsrcBO, hUsrcBC, hUsrcBS, hUtgtBO, hUtgtBC, hUtgtBS, hUrevBO, hUrevBC, hUrevBS, hUinvBO, hUinvBC, hUinvBS,
      (s33b2b1a2_h2ConicTube_mono hr0BarLe).trans hTubeInvB,
      (s33b2b1a2_h2ConicTube_mono hr0Le).trans hTubeRevB,
      fun pbar hpbar => hkQBarFib pbar (hRawQ hpbar),
      fun Ω'' V_src V_tgt m P h1 h2 => hkQBarAn Ω'' V_src V_tgt m P h1 (fun _ hp => hRawQ (h2 hp)),
      fun Ω'' V_tgt V_rev m P h1 h2 => hkInvBarAn Ω'' V_tgt V_rev m P h1 (fun _ hp => hRawQ (h2 hp))⟩,
    ⟨hUrevStO, hUrevStC, hUrevStSub.trans hUsrcStSub,
      hPhiStAn.mono (Set.prod_mono hRawSt Subset.rfl), hPhiInvStAn.mono (Set.prod_mono hRawSt Subset.rfl),
      fun Ω'' V_src V_tgt m P h1 h2 => hSubSt Ω'' V_src V_tgt m P h1 (h2.trans hRawSt),
      fun p hp => hPhiStFib p (hRawSt hp),
      hUrevStBO, hUrevStBC, hUrevStBSub.trans hUsrcStBSub,
      hPhiStBAn.mono (Set.prod_mono hRawBarSt Subset.rfl), hPhiInvStBAn.mono (Set.prod_mono hRawBarSt Subset.rfl),
      fun Ω'' V_src V_tgt m P h1 h2 => hSubStB Ω'' V_src V_tgt m P h1 (h2.trans hRawBarSt),
      fun pbar hpbar => hPhiStBFib pbar (hRawBarSt hpbar)⟩,
    ⟨hR1_VtO, hR1_qt, hR1_VsO, hR1_qs, hR1_rZt, hR1_rZtLe, hR1_rTht, hR1_rThtLe, hR1_rZs, hR1_rZsLe, hR1_rThs, hR1_rThsLe,
      hR1_ΦAn.mono (Set.prod_mono hRawR1 Subset.rfl), hR1_ΦIAn.mono (Set.prod_mono hRawR1 Subset.rfl),
      hR1_χAn.mono (Set.prod_mono hRawR1 Subset.rfl), hR1_χIAn.mono (Set.prod_mono hRawR1 Subset.rfl),
      hR1_JAn.mono (Set.prod_mono hRawR1 Subset.rfl),
      ⟨fun p hp => hR1_AGen.1 p (hRawR1 hp), fun r => (hR1_AGen.2.1 r).mono (Set.prod_mono hRawR1 Subset.rfl),
       fun Kp Kq h1 h2 h3 h4 => hR1_AGen.2.2 Kp Kq h1 (h2.trans hRawR1) h3 h4⟩,
      fun p hp =>
        let hF := hR1_ptΦ p (hRawR1 hp); let hA := hR1_ptA p (hRawR1 hp)
        ⟨hR1_ptQ p (hRawR1 hp), hF.1, hF.2.1, hF.2.2.1, hF.2.2.2, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2⟩,
      fun Ω'' V1 V2 m P h1 h2 => hR1_ψAn Ω'' V1 V2 m P h1 (h2.trans hRawR1)⟩,
    ⟨hR2_VsO, hR2_qs, hR2_VtO, hR2_qt, hR2_rZs, hR2_rZsLe, hR2_rThs, hR2_rThsLe, hR2_rZt, hR2_rZtLe, hR2_rTht, hR2_rThtLe,
      hR2_ΦAn.mono (Set.prod_mono hRawBarR2 Subset.rfl), hR2_ΦIAn.mono (Set.prod_mono hRawBarR2 Subset.rfl),
      hR2_χAn.mono (Set.prod_mono hRawBarR2 Subset.rfl), hR2_χIAn.mono (Set.prod_mono hRawBarR2 Subset.rfl),
      hR2_JAn.mono (Set.prod_mono hRawBarR2 Subset.rfl),
      ⟨fun pb hpb => hR2_AGen.1 pb (hRawBarR2 hpb), fun r => (hR2_AGen.2.1 r).mono (Set.prod_mono hRawBarR2 Subset.rfl),
       fun Kp Kq h1 h2 h3 h4 => hR2_AGen.2.2 Kp Kq h1 (h2.trans hRawBarR2) h3 h4⟩,
      fun pb hpb =>
        let hF := hR2_ptΦ pb (hRawBarR2 hpb); let hA := hR2_ptA pb (hRawBarR2 hpb)
        ⟨hR2_ptQ pb (hRawBarR2 hpb), hF.1, hF.2.1, hF.2.2.1, hF.2.2.2, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2⟩,
      fun Ω'' V1 V2 m P h1 h2 => hR2_ψAn Ω'' V1 V2 m P h1 (h2.trans hRawBarR2)⟩⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
