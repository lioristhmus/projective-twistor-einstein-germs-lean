module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_ball_and_symplect_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_sky_straight_geom_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Proof of S3 Helper S3.3b2b1a0 (`S_h_4c2d_lorentz_family_sky_ball_and_symplect_v1_v1`)
Proves `T_h_4c2d_lorentz_family_sky_ball_and_symplect_v1` from closed
`T_h_4c2d_lorentz_family_sky_straight_geom_v1` and `T_h_4c2a_local_quant_and_unitary_v1`. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Metric Filter Set
open scoped Topology BigOperators Matrix

/-! ### Section 1: Conjugation, Tubes, Schwarz Analyticity, and Contact Symplectizations -/

private lemma s33b2b1a0_conjVec_invol {m : ℕ} (v : Fin m → ℂ) : conjVec (conjVec v) = v :=
  funext fun l => star_star (v l)

private lemma s33b2b1a0_conjVec_cont {m : ℕ} : Continuous (conjVec (N := m)) :=
  continuous_pi fun l => Complex.continuous_conj.comp (continuous_apply l)

private lemma s33b2b1a0_conjParam_cont {k : ℕ} : Continuous (h4ConjParamV1 (k := k)) :=
  (s33b2b1a0_conjVec_cont.comp continuous_fst).prodMk (Complex.continuous_conj.comp continuous_snd)

private lemma s33b2b1a0_conjVec_dist {m : ℕ} (x y : Fin m → ℂ) : dist (conjVec x) (conjVec y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, Pi.norm_def, Pi.norm_def]
  congr 1
  refine Finset.sup_congr rfl fun l _ => ?_
  change ‖star (x l) - star (y l)‖₊ = ‖x l - y l‖₊
  rw [← star_sub, nnnorm_star]

private lemma s33b2b1a0_p2c_c2p (y : P9Pt) (t : ℂ) (ht : t ≠ 0) :
    f1PhaseToContact (f1ContactToPhase y t) = y := by
  ext l; fin_cases l
  · rfl
  · rfl
  · change (t * y 2) / t = y 2; exact mul_div_cancel_left₀ (y 2) ht
  · change (t * y 3) / t = y 3; exact mul_div_cancel_left₀ (y 3) ht
  · rfl

private lemma s33b2b1a0_p9ToH2_dist (x y : P9Pt) : dist x y = ‖p9ToH2Pt x - p9ToH2Pt y‖ := by
  have h1 : ∀ v : P9Pt, ‖p9ToH2Pt v‖ = ‖v‖ := fun v => by
    rw [show ‖p9ToH2Pt v‖ = max ‖v 0‖ (max (max ‖v 1‖ ‖v 4‖) (max ‖v 2‖ ‖v 3‖)) by
          simp [p9ToH2Pt, Prod.norm_def, Pi.norm_def, Fin.univ_succ],
        show ‖v‖ = max ‖v 0‖ (max ‖v 1‖ (max ‖v 2‖ (max ‖v 3‖ ‖v 4‖))) by
          simp [Pi.norm_def, Fin.univ_succ]]
    simp only [max_assoc]; congr 1; ac_rfl
  rw [dist_eq_norm, ← h1 (x - y),
    show p9ToH2Pt (x - y) = p9ToH2Pt x - p9ToH2Pt y from
      Prod.ext rfl (Prod.ext (funext fun l => by fin_cases l <;> rfl) (funext fun l => by fin_cases l <;> rfl))]

private lemma s33b2b1a0_h2ConicTube_mem_iff (y₀ : P9Pt) (r : ℝ) (q : F1PhasePt) :
    q ∈ h2ConicTube (p9ToH2Pt y₀) r ↔ q.2 0 ≠ 0 ∧ f1PhaseToContact q ∈ Metric.ball y₀ r := by
  simp only [h2ConicTube, Metric.mem_ball, s33b2b1a0_p9ToH2_dist]; rfl

private lemma s33b2b1a0_h3Tube_mono {V₁ V₂ : Set H3ModQ} {rZ₁ rZ₂ rTh₁ rTh₂ : ℝ}
    (hV : V₁ ⊆ V₂) (hZ : rZ₁ ≤ rZ₂) (hTh : rTh₁ ≤ rTh₂) :
    h3Tube V₁ rZ₁ rTh₁ ⊆ h3Tube V₂ rZ₂ rTh₂ :=
  fun _ ⟨h0, hv, hz, h1, h2⟩ => ⟨h0, hV hv, hz.trans_le hZ, h1.trans_le hTh, h2.trans_le hTh⟩

private lemma s33b2b1a0_h3Tube_open {V : Set H3ModQ} (hVo : IsOpen V) (rZ rTh : ℝ) :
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

private lemma s33b2b1a0_h3Tube_conic (V : Set H3ModQ) (rZ rTh : ℝ) : f1IsConic (h3Tube V rZ rTh) := by
  intro q ⟨h0, hv, hz, h1, h2⟩ c hc
  refine ⟨mul_ne_zero hc h0, hv, hz, ?_, ?_⟩
  · simpa [mul_div_mul_left _ _ hc] using h1
  · simpa [mul_div_mul_left _ _ hc] using h2

private lemma s33b2b1a0_h3Tube_lam0_mem {V : Set H3ModQ} {q : H3ModQ} {rZ rTh : ℝ} {t : ℂ}
    (hq : q ∈ V) (hrZ : 0 < rZ) (hrTh : 0 < rTh) (ht : t ≠ 0) :
    ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) ∈ h3Tube V rZ rTh := by
  refine ⟨ht, ?_, by simpa using hrZ, by simpa using hrTh, by simpa using hrTh⟩
  have hEq : h3BaseQ ((![0, q 0, q 1], ![t, 0, 0]) : F1PhasePt) = q := by ext l; fin_cases l <;> rfl
  rwa [hEq]

private lemma s33b2b1a0_h3Tube_shrink {k : ℕ}
    {Ω_in : Set (H1PassiveParameterV1 k)} {p₀ : H1PassiveParameterV1 k}
    {V_in : Set H3ModQ} {q₀ : H3ModQ} {rZ_in rTh_in : ℝ}
    {f : H1PassiveParameterV1 k → F1PhasePt → F1PhasePt} {W : Set F1PhasePt}
    (hΩo : IsOpen Ω_in) (hp₀ : p₀ ∈ Ω_in)
    (hVo : IsOpen V_in) (hq₀ : q₀ ∈ V_in) (hrZ : 0 < rZ_in) (hrTh : 0 < rTh_in)
    (hWo : IsOpen W) (hWc : f1IsConic W)
    (hCont : ContinuousAt (fun x : H1PassiveParameterV1 k × F1PhasePt => f x.1 x.2)
      (p₀, (![0, q₀ 0, q₀ 1], ![1, 0, 0])))
    (hHom : ∀ p ∈ Ω_in, ∀ pt ∈ h3Tube V_in rZ_in rTh_in, ∀ c : ℂ, c ≠ 0 →
      f p (pt.1, c • pt.2) = ((f p pt).1, c • (f p pt).2))
    (hAt : f p₀ (![0, q₀ 0, q₀ 1], ![1, 0, 0]) ∈ W) :
    ∃ (Ω_s : Set (H1PassiveParameterV1 k)) (r_q r_z r_th : ℝ),
      IsOpen Ω_s ∧ p₀ ∈ Ω_s ∧ Ω_s ⊆ Ω_in ∧
      0 < r_q ∧ Metric.ball q₀ r_q ⊆ V_in ∧ 0 < r_z ∧ r_z ≤ rZ_in ∧ 0 < r_th ∧ r_th ≤ rTh_in ∧
      ∀ p ∈ Ω_s, Set.MapsTo (f p) (h3Tube (Metric.ball q₀ r_q) r_z r_th) W := by
  let pt0 : F1PhasePt := (![0, q₀ 0, q₀ 1], ![1, 0, 0])
  obtain ⟨r1, hr1, hB1⟩ := Metric.isOpen_iff.mp hVo q₀ hq₀
  obtain ⟨S1, hS1n, S2, hS2n, hProd⟩ :=
    _root_.mem_nhds_prod_iff.mp (hCont.preimage_mem_nhds (hWo.mem_nhds hAt))
  obtain ⟨U1, hU1sub, hU1o, hp0U1⟩ := _root_.mem_nhds_iff.mp hS1n
  obtain ⟨U2, hU2sub, hU2o, hpt0U2⟩ := _root_.mem_nhds_iff.mp hS2n
  obtain ⟨r2, hr2, hB2⟩ := Metric.isOpen_iff.mp hU2o pt0 hpt0U2
  let r_q : ℝ := min (r1 / 2) (r2 / 2)
  let r_z : ℝ := min rZ_in (r2 / 2)
  let r_th : ℝ := min rTh_in (r2 / 2)
  have hrq : 0 < r_q := lt_min (half_pos hr1) (half_pos hr2)
  have hrz : 0 < r_z := lt_min hrZ (half_pos hr2)
  have hrth : 0 < r_th := lt_min hrTh (half_pos hr2)
  refine ⟨Ω_in ∩ U1, r_q, r_z, r_th, hΩo.inter hU1o, ⟨hp₀, hp0U1⟩, Set.inter_subset_left,
    hrq, fun q hq => hB1 (lt_of_lt_of_le (Metric.mem_ball.mp hq) (le_trans (min_le_left _ _) (by linarith))),
    hrz, min_le_left _ _, hrth, min_le_left _ _, fun p hp pt hpt => ?_⟩
  let c : ℂ := pt.2 0
  have hc : c ≠ 0 := hpt.1
  let pt1 : F1PhasePt := (pt.1, c⁻¹ • pt.2)
  have hpt1_tube : pt1 ∈ h3Tube V_in rZ_in rTh_in :=
    s33b2b1a0_h3Tube_mono (fun q hq => hB1 (lt_of_lt_of_le (Metric.mem_ball.mp hq)
      (le_trans (min_le_left _ _) (by linarith)))) (min_le_left _ _) (min_le_left _ _)
      (s33b2b1a0_h3Tube_conic _ _ _ pt hpt c⁻¹ (inv_ne_zero hc))
  have hDist1 : dist pt1.1 pt0.1 < r2 := by
    rw [dist_eq_norm, pi_norm_lt_iff hr2]
    intro l; fin_cases l
    · simpa [pt1, pt0] using lt_of_lt_of_le hpt.2.2.1 (le_trans (min_le_right _ _) (by linarith))
    · have hq := Metric.mem_ball.mp hpt.2.1
      rw [dist_eq_norm, pi_norm_lt_iff hrq] at hq
      simpa [pt1, pt0, h3BaseQ] using lt_of_lt_of_le (hq 0) (le_trans (min_le_right _ _) (by linarith))
    · have hq := Metric.mem_ball.mp hpt.2.1
      rw [dist_eq_norm, pi_norm_lt_iff hrq] at hq
      simpa [pt1, pt0, h3BaseQ] using lt_of_lt_of_le (hq 1) (le_trans (min_le_right _ _) (by linarith))
  have hDist2 : dist pt1.2 pt0.2 < r2 := by
    rw [dist_eq_norm, pi_norm_lt_iff hr2]
    intro l; fin_cases l
    · simp [pt1, pt0, c, inv_mul_cancel₀ hc, hr2]
    · have h1 := lt_of_lt_of_le hpt.2.2.2.1 (le_trans (min_le_right _ _) (half_lt_self hr2).le)
      simpa [pt1, pt0, c, div_eq_inv_mul] using h1
    · have h2 := lt_of_lt_of_le hpt.2.2.2.2 (le_trans (min_le_right _ _) (half_lt_self hr2).le)
      simpa [pt1, pt0, c, div_eq_inv_mul] using h2
  have hpt1_U2 : pt1 ∈ U2 := hB2 (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt hDist1 hDist2)
  have hf1 : f p pt1 ∈ W := hProd (Set.mk_mem_prod (hU1sub hp.2) (hU2sub hpt1_U2))
  have hEqPt : (pt1.1, c • pt1.2) = pt := Prod.ext rfl (by simp [pt1, smul_smul, mul_inv_cancel₀ hc])
  have hf := hHom p hp.1 pt1 hpt1_tube c hc
  rw [hEqPt] at hf
  rw [hf]; exact hWc (f p pt1) hf1 c hc

private lemma s33b2b1a0_schwarz_hasFDerivAt
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (σ : E →L[ℝ] F) (hσ : ∀ (c : ℂ) (v : E), σ (c • v) = star c • σ v)
    {g : F → ℂ} {x : E} (hg : DifferentiableAt ℂ g (σ x)) :
    DifferentiableAt ℂ (fun y : E => star (g (σ y))) x := by
  let L : E →L[ℂ] ℂ :=
    { toFun := fun v => star (fderiv ℂ g (σ x) (σ v))
      map_add' := fun u v => by simp [map_add]
      map_smul' := fun c v => by
        simp only [RingHom.id_apply, smul_eq_mul, hσ, map_smul, star_mul', star_star]
      cont := Complex.continuous_conj.comp ((fderiv ℂ g (σ x)).continuous.comp σ.continuous) }
  have hR : HasFDerivAt (fun y : E => star (g (σ y))) (L.restrictScalars ℝ) x := by
    have h1 := ((Complex.conjCLE.hasFDerivAt (x := g (σ x))).comp (σ x)
      (hg.hasFDerivAt.restrictScalars ℝ)).comp x σ.hasFDerivAt
    have hEq : (Complex.conjCLE.toContinuousLinearMap.comp ((fderiv ℂ g (σ x)).restrictScalars ℝ)).comp σ =
        L.restrictScalars ℝ := by
      ext v; rfl
    rwa [hEq] at h1
  have hO := hasFDerivAt_iff_isLittleO.mp hR
  have hC : HasFDerivAt (fun y : E => star (g (σ y))) L x := hasFDerivAt_iff_isLittleO.mpr hO
  exact hC.differentiableAt

private lemma s33b2b1a0_schwarz_analyticAt (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (σ : E →L[ℝ] F) (hσ : ∀ (c : ℂ) (v : E), σ (c • v) = star c • σ v)
    {g : F → ℂ} {x : E} (hg : AnalyticAt ℂ g (σ x)) :
    AnalyticAt ℂ (fun y : E => star (g (σ y))) x := by
  obtain ⟨U, hUsub, hUo, hσxU⟩ := _root_.mem_nhds_iff.mp hg.eventually_analyticAt
  exact hC2a.1.1 E (σ ⁻¹' U) (fun y : E => star (g (σ y))) (hUo.preimage σ.continuous)
    (fun y hy => (s33b2b1a0_schwarz_hasFDerivAt σ hσ (hUsub hy).differentiableAt).differentiableWithinAt) x hσxU

private def s33b2b1a0_conjParamP9CLM (k : ℕ) :
    (H1PassiveParameterV1 k × P9Pt) →L[ℝ] (H1PassiveParameterV1 k × P9Pt) :=
  { toFun := fun x => (h4ConjParamV1 x.1, conjVec x.2)
    map_add' := fun x y => Prod.ext
      (Prod.ext (funext fun l => star_add (x.1.1 l) (y.1.1 l)) (star_add x.1.2 y.1.2))
      (funext fun l => star_add (x.2 l) (y.2 l))
    map_smul' := fun r x => Prod.ext
      (Prod.ext (funext fun l => by
          change star ((r : ℂ) * x.1.1 l) = (r : ℂ) * star (x.1.1 l)
          rw [star_mul', Complex.star_def, Complex.conj_ofReal])
        (by
          change star ((r : ℂ) * x.1.2) = (r : ℂ) * star x.1.2
          rw [star_mul', Complex.star_def, Complex.conj_ofReal]))
      (funext fun l => by
        change star ((r : ℂ) * x.2 l) = (r : ℂ) * star (x.2 l)
        rw [star_mul', Complex.star_def, Complex.conj_ofReal])
    cont := (s33b2b1a0_conjParam_cont.comp continuous_fst).prodMk (s33b2b1a0_conjVec_cont.comp continuous_snd) }

private lemma s33b2b1a0_conjParamP9CLM_anti (k : ℕ) (c : ℂ) (x : H1PassiveParameterV1 k × P9Pt) :
    s33b2b1a0_conjParamP9CLM k (c • x) = star c • s33b2b1a0_conjParamP9CLM k x :=
  Prod.ext
    (Prod.ext (funext fun l => by
        change star (c * x.1.1 l) = star c * star (x.1.1 l); exact star_mul' c (x.1.1 l))
      (by change star (c * x.1.2) = star c * star x.1.2; exact star_mul' c x.1.2))
    (funext fun l => by
      change star (c * x.2 l) = star c * star (x.2 l); exact star_mul' c (x.2 l))

private lemma s33b2b1a0_schwarz_p9 (hC2a : T_h_4c2a_local_quant_and_unitary_v1)
    {k : ℕ} {Ω : Set (H1PassiveParameterV1 k)} {u₀ : P9Pt} {r : ℝ}
    {Φ_bar : H1PassiveParameterV1 k → P9Pt → P9Pt}
    (hΦ : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => Φ_bar x.1 x.2)
      ((h4ConjParamV1 ⁻¹' Ω) ×ˢ Metric.ball u₀ r)) :
    AnalyticOnNhd ℂ
      (fun x : H1PassiveParameterV1 k × P9Pt => conjVec (Φ_bar (h4ConjParamV1 x.1) (conjVec x.2)))
      (Ω ×ˢ Metric.ball (conjVec u₀) r) := by
  intro x hx
  have hσx : s33b2b1a0_conjParamP9CLM k x ∈ (h4ConjParamV1 ⁻¹' Ω) ×ˢ Metric.ball u₀ r := by
    refine ⟨by simpa [s33b2b1a0_conjParamP9CLM, Set.mem_preimage, h4ConjParamV1, s33b2b1a0_conjVec_invol] using hx.1, ?_⟩
    have hB := Metric.mem_ball.mp hx.2
    dsimp only [s33b2b1a0_conjParamP9CLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
    rw [Metric.mem_ball, ← s33b2b1a0_conjVec_dist (conjVec x.2) u₀, s33b2b1a0_conjVec_invol]
    exact hB
  refine AnalyticAt.pi fun l => ?_
  have hg : AnalyticAt ℂ (fun y : H1PassiveParameterV1 k × P9Pt => Φ_bar y.1 y.2 l) (s33b2b1a0_conjParamP9CLM k x) :=
    AnalyticAt.comp (g := fun v : P9Pt => v l) (f := fun y : H1PassiveParameterV1 k × P9Pt => Φ_bar y.1 y.2)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) l).analyticAt _) (hΦ _ hσx)
  exact s33b2b1a0_schwarz_analyticAt hC2a (s33b2b1a0_conjParamP9CLM k) (s33b2b1a0_conjParamP9CLM_anti k) hg

private lemma s33b2b1a0_symplect_analyticOnNhd {k : ℕ}
    {Ω : Set (H1PassiveParameterV1 k)} {y₀ : P9Pt} {r : ℝ}
    {Φ : H1PassiveParameterV1 k → P9Pt → P9Pt} {c : H1PassiveParameterV1 k → P9Pt → ℂ}
    (hΦ : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => Φ x.1 x.2) (Ω ×ˢ Metric.ball y₀ r))
    (hc : AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × P9Pt => c x.1 x.2) (Ω ×ˢ Metric.ball y₀ r))
    (hcNe : ∀ p ∈ Ω, ∀ y ∈ Metric.ball y₀ r, c p y ≠ 0) :
    AnalyticOnNhd ℂ (fun x : H1PassiveParameterV1 k × F1PhasePt => f1ContactSymplect (Φ x.1) (c x.1) x.2)
      (Ω ×ˢ h2ConicTube (p9ToH2Pt y₀) r) := by
  intro x hx
  have hq0 : x.2.2 0 ≠ 0 := hx.2.1
  have hy : f1PhaseToContact x.2 ∈ Metric.ball y₀ r := (s33b2b1a0_h2ConicTube_mem_iff y₀ r x.2).mp hx.2 |>.2
  let projQ : Fin 3 → (H1PassiveParameterV1 k × F1PhasePt) →L[ℂ] ℂ := fun l =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) l).comp
      (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).comp
      (ContinuousLinearMap.snd ℂ (H1PassiveParameterV1 k) F1PhasePt)
  let projP : Fin 3 → (H1PassiveParameterV1 k × F1PhasePt) →L[ℂ] ℂ := fun l =>
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) l).comp
      (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).comp
      (ContinuousLinearMap.snd ℂ (H1PassiveParameterV1 k) F1PhasePt)
  have hP2C : AnalyticAt ℂ (fun u : H1PassiveParameterV1 k × F1PhasePt => f1PhaseToContact u.2) x := by
    have hEq : (fun u : H1PassiveParameterV1 k × F1PhasePt => f1PhaseToContact u.2) =
        fun u l => match l with
          | 0 => projQ 0 u | 1 => projQ 1 u
          | 2 => projP 1 u / projP 0 u | 3 => projP 2 u / projP 0 u | 4 => projQ 2 u := by
      ext u l; fin_cases l <;> rfl
    rw [hEq]; refine AnalyticAt.pi fun l => ?_
    fin_cases l
    · exact (projQ 0).analyticAt x
    · exact (projQ 1).analyticAt x
    · exact ((projP 1).analyticAt x).div ((projP 0).analyticAt x) hq0
    · exact ((projP 2).analyticAt x).div ((projP 0).analyticAt x) hq0
    · exact (projQ 2).analyticAt x
  have hPair : AnalyticAt ℂ (fun u : H1PassiveParameterV1 k × F1PhasePt => (u.1, f1PhaseToContact u.2)) x :=
    (ContinuousLinearMap.fst ℂ (H1PassiveParameterV1 k) F1PhasePt |>.analyticAt x).prod hP2C
  have hΦx : AnalyticAt ℂ (fun u : H1PassiveParameterV1 k × F1PhasePt => Φ u.1 (f1PhaseToContact u.2)) x :=
    AnalyticAt.comp (g := fun u : H1PassiveParameterV1 k × P9Pt => Φ u.1 u.2)
      (f := fun u : H1PassiveParameterV1 k × F1PhasePt => (u.1, f1PhaseToContact u.2))
      (hΦ (x.1, f1PhaseToContact x.2) ⟨hx.1, hy⟩) hPair
  have hcx : AnalyticAt ℂ (fun u : H1PassiveParameterV1 k × F1PhasePt => c u.1 (f1PhaseToContact u.2)) x :=
    AnalyticAt.comp (g := fun u : H1PassiveParameterV1 k × P9Pt => c u.1 u.2)
      (f := fun u : H1PassiveParameterV1 k × F1PhasePt => (u.1, f1PhaseToContact u.2))
      (hc (x.1, f1PhaseToContact x.2) ⟨hx.1, hy⟩) hPair
  have ht' : AnalyticAt ℂ (fun u : H1PassiveParameterV1 k × F1PhasePt => (c u.1 (f1PhaseToContact u.2))⁻¹ * u.2.2 0) x :=
    (hcx.inv (hcNe x.1 hx.1 _ hy)).mul ((projP 0).analyticAt x)
  have hEqOut : (fun u : H1PassiveParameterV1 k × F1PhasePt => f1ContactSymplect (Φ u.1) (c u.1) u.2) =
      fun u =>
        (fun l : Fin 3 => match l with
          | 0 => Φ u.1 (f1PhaseToContact u.2) 0
          | 1 => Φ u.1 (f1PhaseToContact u.2) 1
          | 2 => Φ u.1 (f1PhaseToContact u.2) 4,
         fun l : Fin 3 => match l with
          | 0 => (c u.1 (f1PhaseToContact u.2))⁻¹ * u.2.2 0
          | 1 => ((c u.1 (f1PhaseToContact u.2))⁻¹ * u.2.2 0) * Φ u.1 (f1PhaseToContact u.2) 2
          | 2 => ((c u.1 (f1PhaseToContact u.2))⁻¹ * u.2.2 0) * Φ u.1 (f1PhaseToContact u.2) 3) := by
    ext u l <;> (fin_cases l <;> rfl)
  rw [hEqOut]
  refine AnalyticAt.prod (AnalyticAt.pi fun l => ?_) (AnalyticAt.pi fun l => ?_)
  · fin_cases l
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).analyticAt _).comp hΦx
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1).analyticAt _).comp hΦx
    · exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4).analyticAt _).comp hΦx
  · fin_cases l
    · exact ht'
    · exact ht'.mul (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).analyticAt _).comp hΦx)
    · exact ht'.mul (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 3).analyticAt _).comp hΦx)

private lemma s33b2b1a0_symplect_hom {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ} (q : F1PhasePt)
    (t : ℂ) (ht : t ≠ 0) :
    f1ContactSymplect Φ c (q.1, t • q.2) = ((f1ContactSymplect Φ c q).1, t • (f1ContactSymplect Φ c q).2) := by
  have hEq : f1PhaseToContact (q.1, t • q.2) = f1PhaseToContact q := by
    ext l; fin_cases l <;> simp [f1PhaseToContact, mul_div_mul_left _ _ ht]
  refine Prod.ext (by simp [f1ContactSymplect, f1ContactToPhase, hEq]) (funext fun l => ?_)
  fin_cases l <;> simp [f1ContactSymplect, f1ContactToPhase, hEq, mul_left_comm, mul_comm]

private lemma s33b2b1a0_symplect_oneForm {Φ : P9Pt → P9Pt} {c : P9Pt → ℂ} {y₀ : P9Pt} {r : ℝ}
    (hΦd : DifferentiableOn ℂ Φ (Metric.ball y₀ r))
    (hcd : DifferentiableOn ℂ c (Metric.ball y₀ r))
    (hcNe : ∀ y ∈ Metric.ball y₀ r, c y ≠ 0)
    (hC1 : ∀ y ∈ Metric.ball y₀ r, ∀ v : P9Pt, p81ContactForm (Φ y) (fderiv ℂ Φ y v) = c y * p81ContactForm y v)
    (q : F1PhasePt) (hq : q ∈ h2ConicTube (p9ToH2Pt y₀) r) (v : F1PhasePt) :
    ∑ a : Fin 3, (f1ContactSymplect Φ c q).2 a * (fderiv ℂ (f1ContactSymplect Φ c) q v).1 a =
      ∑ a : Fin 3, q.2 a * v.1 a := by
  have hq0 : q.2 0 ≠ 0 := hq.1
  have hy : f1PhaseToContact q ∈ Metric.ball y₀ r := (s33b2b1a0_h2ConicTube_mem_iff y₀ r q).mp hq |>.2
  let projQ : Fin 3 → F1PhasePt →L[ℂ] ℂ := fun l =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) l).comp
      (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))
  let projP : Fin 3 → F1PhasePt →L[ℂ] ℂ := fun l =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) l).comp
      (ContinuousLinearMap.snd ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))
  have hP2Cd : DifferentiableAt ℂ f1PhaseToContact q := by
    have hEq : f1PhaseToContact = fun u l => match l with
      | 0 => projQ 0 u | 1 => projQ 1 u
      | 2 => projP 1 u / projP 0 u | 3 => projP 2 u / projP 0 u | 4 => projQ 2 u := by
      ext u l; fin_cases l <;> rfl
    rw [hEq]; refine differentiableAt_pi.mpr fun l => ?_
    have hD0 : DifferentiableAt ℂ (fun u => projP 0 u) q := (projP 0).differentiableAt
    have hD1 : DifferentiableAt ℂ (fun u => projP 1 u) q := (projP 1).differentiableAt
    have hD2 : DifferentiableAt ℂ (fun u => projP 2 u) q := (projP 2).differentiableAt
    fin_cases l
    · exact (projQ 0).differentiableAt (x := q)
    · exact (projQ 1).differentiableAt (x := q)
    · convert hD1.mul (hD0.inv (show projP 0 q ≠ 0 from hq0)) using 1; ext u; exact div_eq_mul_inv _ _
    · convert hD2.mul (hD0.inv (show projP 0 q ≠ 0 from hq0)) using 1; ext u; exact div_eq_mul_inv _ _
    · exact (projQ 2).differentiableAt (x := q)
  have hΦat : DifferentiableAt ℂ Φ (f1PhaseToContact q) := hΦd.differentiableAt (Metric.isOpen_ball.mem_nhds hy)
  have hcat : DifferentiableAt ℂ c (f1PhaseToContact q) := hcd.differentiableAt (Metric.isOpen_ball.mem_nhds hy)
  have hΦc : DifferentiableAt ℂ (fun z => Φ (f1PhaseToContact z)) q := hΦat.comp q hP2Cd
  have ht' : DifferentiableAt ℂ (fun z => (c (f1PhaseToContact z))⁻¹ * z.2 0) q :=
    ((hcat.comp q hP2Cd).inv (hcNe _ hy)).mul ((projP 0).differentiableAt (x := q))
  have hSymD : DifferentiableAt ℂ (f1ContactSymplect Φ c) q := by
    refine DifferentiableAt.prodMk ?_ ?_
    · refine differentiableAt_pi.mpr fun l => ?_
      fin_cases l <;>
        [exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).differentiableAt.comp q hΦc;
         exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1).differentiableAt.comp q hΦc;
         exact (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4).differentiableAt.comp q hΦc]
    · refine differentiableAt_pi.mpr fun l => ?_
      fin_cases l <;>
        [exact ht';
         exact ht'.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 2).differentiableAt.comp q hΦc);
         exact ht'.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 3).differentiableAt.comp q hΦc)]
  have hProj1 : ∀ a : Fin 3, (fderiv ℂ (f1ContactSymplect Φ c) q v).1 a =
      fderiv ℂ (fun z => (f1ContactSymplect Φ c z).1 a) q v := fun a => by
    have hL : HasFDerivAt (fun z => (f1ContactSymplect Φ c z).1 a)
        ((projQ a).comp (fderiv ℂ (f1ContactSymplect Φ c) q)) q :=
      (projQ a).hasFDerivAt.comp q hSymD.hasFDerivAt
    rw [hL.fderiv]; rfl
  have hComp : ∀ idx : Fin 5, fderiv ℂ (fun z => Φ (f1PhaseToContact z) idx) q v =
      fderiv ℂ Φ (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v) idx := fun idx => by
    have hL : HasFDerivAt (fun z => Φ (f1PhaseToContact z) idx)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) idx).comp
          ((fderiv ℂ Φ (f1PhaseToContact q)).comp (fderiv ℂ f1PhaseToContact q))) q :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) idx).hasFDerivAt.comp q
        (hΦat.hasFDerivAt.comp q hP2Cd.hasFDerivAt)
    rw [hL.fderiv]; rfl
  have hP2C0 : (fderiv ℂ f1PhaseToContact q v) 0 = v.1 0 := by
    have hL2 : HasFDerivAt (fun z : F1PhasePt => f1PhaseToContact z 0)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).comp (fderiv ℂ f1PhaseToContact q)) q :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 0).hasFDerivAt.comp q hP2Cd.hasFDerivAt
    exact congrArg (fun L => L v) (hL2.unique (projQ 0).hasFDerivAt)
  have hP2C1 : (fderiv ℂ f1PhaseToContact q v) 1 = v.1 1 := by
    have hL2 : HasFDerivAt (fun z : F1PhasePt => f1PhaseToContact z 1)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1).comp (fderiv ℂ f1PhaseToContact q)) q :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 1).hasFDerivAt.comp q hP2Cd.hasFDerivAt
    exact congrArg (fun L => L v) (hL2.unique (projQ 1).hasFDerivAt)
  have hP2C4 : (fderiv ℂ f1PhaseToContact q v) 4 = v.1 2 := by
    have hL2 : HasFDerivAt (fun z : F1PhasePt => f1PhaseToContact z 4)
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4).comp (fderiv ℂ f1PhaseToContact q)) q :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 5 => ℂ) 4).hasFDerivAt.comp q hP2Cd.hasFDerivAt
    exact congrArg (fun L => L v) (hL2.unique (projQ 2).hasFDerivAt)
  have hForm := hC1 (f1PhaseToContact q) hy (fderiv ℂ f1PhaseToContact q v)
  simp only [Fin.sum_univ_three, hProj1]
  change (f1ContactSymplect Φ c q).2 0 * fderiv ℂ (fun z => Φ (f1PhaseToContact z) 0) q v +
      (f1ContactSymplect Φ c q).2 1 * fderiv ℂ (fun z => Φ (f1PhaseToContact z) 1) q v +
      (f1ContactSymplect Φ c q).2 2 * fderiv ℂ (fun z => Φ (f1PhaseToContact z) 4) q v = _
  rw [hComp 0, hComp 1, hComp 4]
  change (c (f1PhaseToContact q))⁻¹ * q.2 0 *
        (fderiv ℂ Φ (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v) 0) +
      (c (f1PhaseToContact q))⁻¹ * q.2 0 * Φ (f1PhaseToContact q) 2 *
        (fderiv ℂ Φ (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v) 1) +
      (c (f1PhaseToContact q))⁻¹ * q.2 0 * Φ (f1PhaseToContact q) 3 *
        (fderiv ℂ Φ (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v) 4) = _
  have hLHS : (c (f1PhaseToContact q))⁻¹ * q.2 0 *
        (fderiv ℂ Φ (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v) 0) +
      (c (f1PhaseToContact q))⁻¹ * q.2 0 * Φ (f1PhaseToContact q) 2 *
        (fderiv ℂ Φ (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v) 1) +
      (c (f1PhaseToContact q))⁻¹ * q.2 0 * Φ (f1PhaseToContact q) 3 *
        (fderiv ℂ Φ (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v) 4) =
      ((c (f1PhaseToContact q))⁻¹ * q.2 0) *
        p81ContactForm (Φ (f1PhaseToContact q)) (fderiv ℂ Φ (f1PhaseToContact q) (fderiv ℂ f1PhaseToContact q v)) := by
    simp only [p81ContactForm]; ring
  rw [hLHS, hForm]
  have hCy : c (f1PhaseToContact q) ≠ 0 := hcNe _ hy
  have hPC2 : f1PhaseToContact q 2 = q.2 1 / q.2 0 := rfl
  have hPC3 : f1PhaseToContact q 3 = q.2 2 / q.2 0 := rfl
  simp only [p81ContactForm, hP2C0, hP2C1, hP2C4, hPC2, hPC3]
  field_simp [hCy, hq0]

private lemma s33b2b1a0_f4Family_coordY {k : ℕ} (Ω : Set (H1PassiveParameterV1 k)) (U : Set F1PhasePt)
    (hΩo : IsOpen Ω) (hUo : IsOpen U) (hUc : f1IsConic U) (l : Fin 3) :
    f4FamilyIsAnalytic 0 Ω U (fun _ : H1PassiveParameterV1 k => f1ZCoordY l) := by
  let projQ : (H1PassiveParameterV1 k × F1PhasePt) →L[ℂ] ℂ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) l).comp
      (ContinuousLinearMap.fst ℂ (Fin 3 → ℂ) (Fin 3 → ℂ))).comp
      (ContinuousLinearMap.snd ℂ (H1PassiveParameterV1 k) F1PhasePt)
  refine ⟨⟨hΩo, hUo, hUc, fun _ _ m hm _ _ => by simp [f1ZCoordY, f1OfDrop, show ¬(m ≤ 0) by omega], fun r => ⟨?_, ?_⟩⟩,
    fun S K _ _ hKq _ => ?_⟩
  · by_cases hr : r = 0
    · subst hr; intro x _
      convert projQ.analyticAt x using 1
      ext u; simp [projQ, f1ZCoordY, f1OfDrop, f1DropQ0]
    · intro x _; convert analyticAt_const (v := (0 : ℂ)) using 1
      ext u; simp [f1ZCoordY, f1OfDrop, f1DropQ0, hr]
  · intro _ _ q _ c _
    by_cases hr : r = 0
    · subst hr; simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0]
    · simp [f1ZPiece, f1ZCoordY, f1OfDrop, f1DropQ0, hr]
  · obtain ⟨M, hM⟩ := (hKq.image (continuous_norm.comp ((continuous_apply l).comp continuous_fst))).bddAbove
    refine ⟨max M 1, 1, by positivity, one_pos, fun _ _ => ⟨by positivity, one_pos, fun r q hq => ?_⟩⟩
    by_cases hr : r = 0
    · subst hr
      have hle : ‖q.1 l‖ ≤ M := hM ⟨q, hq, rfl⟩
      simpa [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0] using le_trans hle (le_max_left M 1)
    · simp [f1ToDrop, f1ZCoordY, f1OfDrop, f1DropQ0, hr]

private lemma s33b2b1a0_sheaf_restrict {U1 U2 V1 V2 : Set F1PhasePt} {op : F1ZSym → F1ZSym}
    {φ : F1PhasePt → F1PhasePt} (hS : f1IsSheafLocalOpMap U1 U2 op φ)
    (hV1sub : V1 ⊆ U1) (hV2sub : V2 ⊆ U2) :
    f1IsSheafLocalOpMap V1 V2 op φ :=
  fun W1 W2 hW1o hW1c hW1s hW2o hW2c hW2s hWM =>
    hS W1 W2 hW1o hW1c (hW1s.trans hV1sub) hW2o hW2c (hW2s.trans hV2sub) hWM

private lemma s33b2b1a0_h1ChosenStraightening_shrink {ι : Type} {O : IndependentOperatorTuple ι}
    {i : ι} {q0 : ℂ × ℂ} {V0 V : Set H3ModQ} {rZ0 rTh0 rZ rTh : ℝ}
    {phi_st : F1PhasePt → F1PhasePt} {straight : F1ZSym → F1ZSym} {iso isoInv : OpModSec → OpModSec}
    (hSt : H1ChosenStraighteningV1 O 0 i q0 V0 rZ0 rTh0 phi_st straight iso isoInv)
    (hVo : IsOpen V) (hVpc : IsPreconnected V) (hq0 : (![q0.1, q0.2] : H3ModQ) ∈ V)
    (hVsub : V ⊆ V0) (hrZ : 0 < rZ) (hrZle : rZ ≤ rZ0) (hrTh : 0 < rTh) (hrThle : rTh ≤ rTh0) :
    H1ChosenStraighteningV1 O 0 i q0 V rZ rTh phi_st straight iso isoInv := by
  have hTsub := s33b2b1a0_h3Tube_mono hVsub hrZle hrThle
  refine ⟨hVo, hVpc, hq0, hrZ, hrTh,
    fun q hq t ht => hSt.2.2.2.2.2.1 q (hVsub hq) t ht,
    hSt.2.2.2.2.2.2.1.mono hTsub,
    fun pt hpt => hSt.2.2.2.2.2.2.2.1 (hTsub hpt),
    fun pt hpt c hc => hSt.2.2.2.2.2.2.2.2.1 pt (hTsub hpt) c hc,
    fun pt hpt v => hSt.2.2.2.2.2.2.2.2.2.1 pt (hTsub hpt) v,
    fun pt ⟨hpt, hlam⟩ => hSt.2.2.2.2.2.2.2.2.2.2.1 pt ⟨hTsub hpt, hlam⟩,
    s33b2b1a0_sheaf_restrict hSt.2.2.2.2.2.2.2.2.2.2.2.1 Subset.rfl hTsub,
    fun V' hV'o hV's => ?_⟩
  have hLoc := hSt.2.2.2.2.2.2.2.2.2.2.2.2 V' hV'o (hV's.trans hVsub)
  exact ⟨hLoc.1, hLoc.2.1, hLoc.2.2.1, hLoc.2.2.2.1, hLoc.2.2.2.2.1,
    fun U' rZ' rTh' hrZ' hrZ'le hrTh' hrTh'le =>
      hLoc.2.2.2.2.2 U' rZ' rTh' hrZ' (hrZ'le.trans hrZle) hrTh' (hrTh'le.trans hrThle)⟩

/-! ### Section 2: Compact Sky-Ball Neighborhood Lemma via `s3-3b1a` & Relative Hausdorffness -/

private lemma s33b2b1a0_atlasSame_symm {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q : ι × P9Pt} (h : AtlasSame O φ p q) :
    AtlasSame O φ q p :=
  ⟨h.2 ▸ hA.2.2.2.2.1 p.1 q.1 h.1, h.2 ▸ hA.2.2.2.2.2.1 p.1 q.1 p.2 h.1⟩

private lemma s33b2b1a0_atlasSame_trans {ι : Type} {U : ι → Set P9Pt} {O : ι → ι → Set P9Pt}
    {φ : ι → ι → P9Pt → P9Pt} (hA : IsHoloAtlas 5 U O φ) {p q r : ι × P9Pt}
    (h1 : AtlasSame O φ p q) (h2 : AtlasSame O φ q r) : AtlasSame O φ p r := by
  have h := hA.2.2.2.2.2.2.1 p.1 q.1 r.1 p.2 h1.1 (h1.2.symm ▸ h2.1)
  exact ⟨h.1, h.2.symm.trans (h1.2.symm ▸ h2.2)⟩

private lemma s33b2b1a0_p1p1Same_symm {a1 b1 a2 b2 : Bool} {z1 z2 : ℂ × ℂ}
    (h : P1P1Same a1 b1 z1 a2 b2 z2) : P1P1Same a2 b2 z2 a1 b1 z1 := by
  have hS : ∀ {x y : Bool} {u v : ℂ}, P1Same x u y v → P1Same y v x u := fun h1 => by
    rcases h1 with ⟨rfl, rfl⟩ | ⟨hxy, hu0, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hxy.symm, inv_ne_zero hu0, (inv_inv _).symm⟩
  exact ⟨hS h.1, hS h.2⟩

private lemma s33b2b1a0_p1p1Same_trans {a1 b1 a2 b2 a3 b3 : Bool} {z1 z2 z3 : ℂ × ℂ}
    (h12 : P1P1Same a1 b1 z1 a2 b2 z2) (h23 : P1P1Same a2 b2 z2 a3 b3 z3) :
    P1P1Same a1 b1 z1 a3 b3 z3 := by
  have hT : ∀ {x y w : Bool} {u v t : ℂ}, P1Same x u y v → P1Same y v w t → P1Same x u w t :=
    fun {x y w u v t} h1 h2 => by
      rcases h1 with ⟨rfl, rfl⟩ | ⟨hxy, hu0, rfl⟩ <;> rcases h2 with ⟨rfl, rfl⟩ | ⟨hyw, hv0, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨hyw, hv0, rfl⟩
      · exact Or.inr ⟨hxy, hu0, rfl⟩
      · exact Or.inl ⟨by cases x <;> cases y <;> cases w <;> simp_all, (inv_inv u).symm⟩
  exact ⟨hT h12.1 h23.1, hT h12.2 h23.2⟩

private lemma s33b2b1a0_p1_unit_rep (a : Bool) (z : ℂ) :
    ∃ (a' : Bool) (w : ℂ), ‖w‖ ≤ 1 ∧ P1Same a z a' w := by
  by_cases hz : ‖z‖ ≤ 1
  · exact ⟨a, z, hz, Or.inl ⟨rfl, rfl⟩⟩
  · push Not at hz
    have hnz : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
    refine ⟨!a, z⁻¹, ?_, Or.inr ⟨by cases a <;> decide, hnz, rfl⟩⟩
    rw [norm_inv]; exact (inv_le_one₀ (by linarith)).mpr hz.le

private lemma s33b2b1a0_p1p1_open_nhds {a b : Bool} {wStar : ℂ × ℂ} {σ : Bool × Bool} {qStar : H3ModQ}
    {V : Set H3ModQ} (hVo : IsOpen V) (hqV : qStar ∈ V)
    (hSame : P1P1Same a b wStar σ.1 σ.2 (qStar 0, qStar 1)) :
    ∀ᶠ w : ℂ × ℂ in 𝓝 wStar, ∃ q ∈ V, P1P1Same a b w σ.1 σ.2 (q 0, q 1) := by
  have hF : ∀ {x y : Bool} {uStar vStar : ℂ}, P1Same x uStar y vStar →
      ContinuousAt (p1FactorCoord x y) uStar ∧ p1FactorCoord x y uStar = vStar ∧
      (∀ᶠ u in 𝓝 uStar, P1Same x u y (p1FactorCoord x y u)) := by
    intro x y uStar vStar h
    rcases h with ⟨rfl, rfl⟩ | ⟨hxy, hu0, rfl⟩
    · refine ⟨by
          have hEq : p1FactorCoord x x = id := funext fun u => by simp [p1FactorCoord]
          rw [hEq]; exact continuousAt_id,
        by simp [p1FactorCoord],
        Filter.Eventually.of_forall fun u => Or.inl ⟨rfl, by simp [p1FactorCoord]⟩⟩
    · refine ⟨?_, by simp [p1FactorCoord, hxy], ?_⟩
      · have hEq : p1FactorCoord x y = fun u => u⁻¹ := funext fun u => by simp [p1FactorCoord, hxy]
        rw [hEq]; exact continuousAt_inv₀ hu0
      · filter_upwards [isOpen_ne.mem_nhds hu0] with u hu
        exact Or.inr ⟨hxy, hu, by simp [p1FactorCoord, hxy]⟩
  obtain ⟨hC1, hE1, hEv1⟩ := hF hSame.1
  obtain ⟨hC2, hE2, hEv2⟩ := hF hSame.2
  let g : ℂ × ℂ → H3ModQ := fun w => ![p1FactorCoord a σ.1 w.1, p1FactorCoord b σ.2 w.2]
  have hCg : ContinuousAt g wStar :=
    continuousAt_pi.mpr fun l => by
      fin_cases l
      · exact hC1.comp continuousAt_fst
      · exact hC2.comp continuousAt_snd
  have hgAt : g wStar = qStar := by ext l; fin_cases l <;> simp [g, hE1, hE2]
  have hEvV : ∀ᶠ w in 𝓝 wStar, g w ∈ V := hCg.preimage_mem_nhds (hgAt.symm ▸ hVo.mem_nhds hqV)
  filter_upwards [hEvV, continuousAt_fst.eventually hEv1, continuousAt_snd.eventually hEv2] with w hw h1 h2
  exact ⟨g w, hw, ⟨h1, h2⟩⟩

private lemma s33b2b1a0_sky_ball_nhds (hStG : T_h_4c2d_lorentz_family_sky_straight_geom_v1)
    {k : ℕ} {ι V E U C α β : Type}
    [Fintype ι] [Fintype V] [Fintype E] [Fintype U] [Fintype C] [Fintype α] [Fintype β]
    {a : GenerationInput k} {Tin Rrad : ℝ} {D : ConditionedDiagramData k V E U C}
    {L : GenerationParam k → ℂ → ℂ} {O : GenerationParam k → ℂ → IndependentOperatorTuple ι}
    {sites : Set (H1PassivePointV1 k)}
    (F : H1BoundedIndependentFamilyRelativeV1 (α := α) (β := β) a Tin Rrad D L O sites)
    (Ω_all : Set (H1PassiveParameterV1 k)) (p_c : H1PassiveParameterV1 k) (i : ι) (q_c : H3ModQ)
    (V_open : Set H3ModQ)
    (hΩo : IsOpen Ω_all) (hΩsub : Ω_all ⊆ F.param) (hpcΩ : p_c ∈ Ω_all) (hpcCore : (p_c, (0 : MPt)) ∈ F.base.pointCore)
    (hHaus : ∀ (i₁ i₂ : ι) (p : H1PassiveParameterV1 k), p ∈ Ω_all →
      ∀ (y₁ : P9Pt), y₁ ∈ (O p.1 p.2).UY i₁ → ∀ (y₂ : P9Pt), y₂ ∈ (O p.1 p.2).UY i₂ →
      (∃ (ps : ℕ → H1PassiveParameterV1 k) (s : ℕ → P9Pt),
        (∀ m, ps m ∈ Ω_all ∧ s m ∈ (O (ps m).1 (ps m).2).OY i₁ i₂) ∧
        Filter.Tendsto ps Filter.atTop (nhds p) ∧
        Filter.Tendsto s Filter.atTop (nhds y₁) ∧
        Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY i₁ i₂ (s m)) Filter.atTop (nhds y₂)) →
      y₁ ∈ (O p.1 p.2).OY i₁ i₂ ∧ (O p.1 p.2).phiY i₁ i₂ y₁ = y₂)
    (hVo : IsOpen V_open) (hqcV : q_c ∈ V_open)
    (hInC : AtlasInChart (O p_c.1 p_c.2).OY
      ((O p_c.1 p_c.2).Q 0 ((O p_c.1 p_c.2).modPatch i).1 ((O p_c.1 p_c.2).modPatch i).2 (q_c 0, q_c 1)) i) :
    let σ := (O p_c.1 p_c.2).modPatch i
    let y_c := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 σ.1 σ.2 (q_c 0, q_c 1)) i
    ∃ (Ω_sky : Set (H1PassiveParameterV1 k)) (r_sky : ℝ),
      IsOpen Ω_sky ∧ p_c ∈ Ω_sky ∧ Ω_sky ⊆ Ω_all ∧ 0 < r_sky ∧
      ∀ p ∈ Ω_sky, ∀ (a' b' : Bool) (z' : ℂ × ℂ),
        AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 a' b' z') i →
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 a' b' z') i ∈ Metric.ball y_c r_sky →
        ∃ q' ∈ V_open, P1P1Same a' b' z' σ.1 σ.2 (q' 0, q' 1) := by
  dsimp only
  set σ := (O p_c.1 p_c.2).modPatch i
  set y_c := atlasCoord (O p_c.1 p_c.2).phiY ((O p_c.1 p_c.2).Q 0 σ.1 σ.2 (q_c 0, q_c 1)) i
  have hOp : IsIndependentOperatorObjectV2 (L p_c.1 p_c.2) (O p_c.1 p_c.2) :=
    F.base.fibre p_c (F.param_subset (hΩsub hpcΩ))
  have hAt : IsHoloAtlas 5 (O p_c.1 p_c.2).UY (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY :=
    hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
  have hSkyAt := (hOp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2).self_of_nhds
  dsimp only [opToCalibratedAffine] at hSkyAt
  have hycUY : y_c ∈ (O p_c.1 p_c.2).UY i := (hAt.2.1 i _).2 (hAt.2.2.2.2.1 _ i hInC)
  by_contra hNo
  push Not at hNo
  obtain ⟨rΩ, hrΩ, hBΩ⟩ := Metric.isOpen_iff.mp hΩo p_c hpcΩ
  have hSeq : ∀ n : ℕ, ∃ (p : H1PassiveParameterV1 k) (a' b' : Bool) (w' : ℂ × ℂ),
      p ∈ Metric.ball p_c (min rΩ ((1 : ℝ) / ((n : ℝ) + 1))) ∧
      ‖w'.1‖ ≤ 1 ∧ ‖w'.2‖ ≤ 1 ∧
      AtlasInChart (O p.1 p.2).OY ((O p.1 p.2).Q 0 a' b' w') i ∧
      atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 a' b' w') i ∈ Metric.ball y_c ((1 : ℝ) / ((n : ℝ) + 1)) ∧
      (∀ q' ∈ V_open, ¬ P1P1Same a' b' w' σ.1 σ.2 (q' 0, q' 1)) := fun n => by
    let rn : ℝ := min rΩ ((1 : ℝ) / ((n : ℝ) + 1))
    have hrn : 0 < rn := lt_min hrΩ (by positivity)
    obtain ⟨p, hpB, a0, b0, z0, hIn0, hDist0, hNot0⟩ := hNo (Metric.ball p_c rn) ((1 : ℝ) / ((n : ℝ) + 1))
      Metric.isOpen_ball (Metric.mem_ball_self hrn)
      (fun x hx => hBΩ (lt_of_lt_of_le (Metric.mem_ball.mp hx) (min_le_left _ _))) (by positivity)
    obtain ⟨a', w1, hw1, hS1⟩ := s33b2b1a0_p1_unit_rep a0 z0.1
    obtain ⟨b', w2, hw2, hS2⟩ := s33b2b1a0_p1_unit_rep b0 z0.2
    have hOpp := F.base.fibre p (F.param_subset (hΩsub (hBΩ (lt_of_lt_of_le (Metric.mem_ball.mp hpB) (min_le_left _ _)))))
    have hAtp : IsHoloAtlas 5 (O p.1 p.2).UY (O p.1 p.2).OY (O p.1 p.2).phiY :=
      hOpp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hSkyp := (hOpp.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2).self_of_nhds
    dsimp only [opToCalibratedAffine] at hSkyp
    have hSameIn : AtlasSame (O p.1 p.2).OY (O p.1 p.2).phiY ((O p.1 p.2).Q 0 a0 b0 z0)
        (i, atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 a0 b0 z0) i) := ⟨hIn0, rfl⟩
    have hTr := s33b2b1a0_atlasSame_trans hAtp
      (hSkyp.1 _ _ _ _ _ _ (s33b2b1a0_p1p1Same_symm (z1 := z0) (z2 := (w1, w2)) ⟨hS1, hS2⟩)) hSameIn
    have hTrEq : atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 a' b' (w1, w2)) i =
        atlasCoord (O p.1 p.2).phiY ((O p.1 p.2).Q 0 a0 b0 z0) i := hTr.2
    refine ⟨p, a', b', (w1, w2), hpB, hw1, hw2, hTr.1, by rw [hTrEq]; exact hDist0, fun q' hq' hP =>
      hNot0 q' hq' (s33b2b1a0_p1p1Same_trans ⟨hS1, hS2⟩ hP)⟩
  choose pSeq aSeq bSeq wSeq hpSeq hw1Seq hw2Seq hInSeq hYSeq hNotSeq using hSeq
  have hInf : ∃ ab : Bool × Bool, {n : ℕ | (aSeq n, bSeq n) = ab}.Infinite := by
    have hU : (Set.univ : Set ℕ) ⊆ ⋃ ab : Bool × Bool, {n : ℕ | (aSeq n, bSeq n) = ab} :=
      fun n _ => Set.mem_iUnion.mpr ⟨(aSeq n, bSeq n), rfl⟩
    by_contra hAll
    push Not at hAll
    exact Set.infinite_univ ((Set.finite_iUnion hAll).subset hU)
  obtain ⟨⟨aStar, bStar⟩, hInfAB⟩ := hInf
  let φ1 : ℕ → ℕ := Nat.rec (Classical.choose hInfAB.nonempty)
    (fun _ prev => Classical.choose (hInfAB.exists_gt prev))
  have hφ1_step : ∀ n, φ1 n < φ1 (n + 1) := fun n => (Classical.choose_spec (hInfAB.exists_gt (φ1 n))).2
  have hφ1_mono : StrictMono φ1 := strictMono_nat_of_lt_succ hφ1_step
  have hφ1_ab : ∀ n, aSeq (φ1 n) = aStar ∧ bSeq (φ1 n) = bStar := fun n => by
    cases n with
    | zero => exact Prod.ext_iff.mp (Classical.choose_spec hInfAB.nonempty)
    | succ m => exact Prod.ext_iff.mp (Classical.choose_spec (hInfAB.exists_gt (φ1 m))).1
  have hCompB : IsCompact ((Metric.closedBall (0 : ℂ) 1) ×ˢ (Metric.closedBall (0 : ℂ) 1)) :=
    (isCompact_closedBall (0 : ℂ) 1).prod (isCompact_closedBall (0 : ℂ) 1)
  obtain ⟨wStar, _, φ2, hφ2_mono, hWTend⟩ := hCompB.tendsto_subseq (x := fun n => wSeq (φ1 n))
    (fun n => ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hw1Seq (φ1 n),
               by rw [Metric.mem_closedBall, dist_zero_right]; exact hw2Seq (φ1 n)⟩)
  let φ : ℕ → ℕ := φ1 ∘ φ2
  have hφ_mono : StrictMono φ := hφ1_mono.comp hφ2_mono
  have hφ_ab : ∀ n, aSeq (φ n) = aStar ∧ bSeq (φ n) = bStar := fun n => hφ1_ab (φ2 n)
  have hPTend : Filter.Tendsto (fun n => pSeq (φ n)) Filter.atTop (nhds p_c) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => lt_of_lt_of_le (Metric.mem_ball.mp (hpSeq (φ n))) (le_trans (min_le_right _ _) ?_)⟩
    have hle : (N : ℝ) + 1 ≤ (φ n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (hn.trans (hφ_mono.id_le n))
    exact ((one_div_le_one_div (by positivity) (by positivity)).mpr hle).trans hN.le
  have hYTend : Filter.Tendsto (fun n => atlasCoord (O (pSeq (φ n)).1 (pSeq (φ n)).2).phiY
      ((O (pSeq (φ n)).1 (pSeq (φ n)).2).Q 0 aStar bStar (wSeq (φ n))) i) Filter.atTop (nhds y_c) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 := Metric.mem_ball.mp (hYSeq (φ n))
    rw [(hφ_ab n).1, (hφ_ab n).2] at h1
    have hle : (N : ℝ) + 1 ≤ (φ n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ (hn.trans (hφ_mono.id_le n))
    exact lt_of_lt_of_le h1 (((one_div_le_one_div (by positivity) (by positivity)).mpr hle).trans hN.le)
  obtain ⟨iStar, vStar, hP1Star, hLabStar⟩ := F.base.whole_sky (p_c, (0 : MPt)) hpcCore aStar bStar wStar
  obtain ⟨cStar, hcStarIdx, hcStarCore⟩ := F.base.rootCore_covers iStar ((p_c, (0 : MPt)), vStar) hLabStar
  have hcStarAct := F.base.rootCore_actual cStar hcStarCore
  have hSelfP : p1p1Coord ((O p_c.1 p_c.2).modPatch iStar) ((O p_c.1 p_c.2).modPatch iStar) (vStar 0, vStar 1) =
      (vStar 0, vStar 1) := by
    simp [p1p1Coord, p1FactorCoord]
  obtain ⟨bOp, hbOpI, hbOpJ, hpc_bOp, hLiftCore, _⟩ := F.base.overlap_cover iStar iStar (p_c, (0 : MPt)) vStar hLabStar
    (by rwa [hSelfP, show (![vStar 0, vStar 1] : H3ModQ) = vStar from funext fun l => by fin_cases l <;> rfl])
  obtain ⟨rBuf, hrBuf, hBufSub, _⟩ := (F.base.opParent bOp).buffers
  have hLiftIn : f1ContactToPhase (atlasCoord (O p_c.1 p_c.2).phiY
      ((O p_c.1 p_c.2).Q 0 ((O p_c.1 p_c.2).modPatch iStar).1 ((O p_c.1 p_c.2).modPatch iStar).2
        (vStar 0, vStar 1)) iStar) 1 ∈ (F.base.opParent bOp).U_i :=
    hBufSub _ hLiftCore (Metric.mem_ball_self hrBuf)
  obtain ⟨ΩStar, rVStar, rZStar, rThStar, _, _, phi_stStar, _, _, _, hΩStarO, hpcΩStar, hΩStarSub, hXStarMem,
      hrVStar, hVStarSub, hrZStar, hrThStar, _, _, _, _, _, _, hPhiStarAn, _, hPhiStarFib, _, _⟩ :=
    hStG F cStar p_c vStar (Ω_all ∩ (F.base.opParent bOp).param) (F.base.opParent bOp).U_i
      hcStarAct.2.1 hcStarAct.2.2 (hΩo.inter (F.base.opParent bOp).param_open) ⟨hpcΩ, hpc_bOp⟩
      (Set.inter_subset_left.trans hΩsub) (F.base.opParent bOp).U_i_open (F.base.opParent bOp).U_i_conic
      (fun p hp => by
        have hA := ((F.base.opParent bOp).actual p hp.2).1
        have hSub : (O p.1 p.2).OOp (F.base.rootAtlas.index cStar) (F.base.rootAtlas.index cStar) ⊆
            (O p.1 p.2).UOp (F.base.rootAtlas.index cStar) :=
          ((F.base.fibre p (F.param_subset (hΩsub hp.1))).1.2.1 _ _).2.2
        rw [hbOpI, hbOpJ] at hA; rw [hcStarIdx] at hSub ⊢; exact hA.trans hSub)
      (by simpa [hcStarIdx] using hLiftIn)
  have hMPStarEv := (continuousAt_id.prodMk continuousAt_const).eventually
    (F.modPatch_locally_constant cStar (p_c, (0 : MPt)) hcStarAct.2.1)
  have hEvVStar := s33b2b1a0_p1p1_open_nhds Metric.isOpen_ball (Metric.mem_ball_self hrVStar) hP1Star
  have hEvN : ∀ᶠ n in Filter.atTop,
      pSeq (φ n) ∈ ΩStar ∧ (O (pSeq (φ n)).1 (pSeq (φ n)).2).modPatch iStar = (O p_c.1 p_c.2).modPatch iStar ∧
      (∃ v ∈ Metric.ball vStar rVStar, P1P1Same aStar bStar (wSeq (φ n))
        ((O p_c.1 p_c.2).modPatch iStar).1 ((O p_c.1 p_c.2).modPatch iStar).2 (v 0, v 1)) := by
    have h1 := hPTend.eventually (hΩStarO.mem_nhds hpcΩStar)
    have h2 := hPTend.eventually hMPStarEv
    have h3 := hWTend.eventually hEvVStar
    filter_upwards [h1, h2, h3] with n hn1 hn2 hn3
    exact ⟨hn1, by rwa [← hcStarIdx], hn3⟩
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp hEvN
  let vSeq : ℕ → H3ModQ := fun n =>
    ![p1FactorCoord aStar ((O p_c.1 p_c.2).modPatch iStar).1 (wSeq (φ (n + N0))).1,
      p1FactorCoord bStar ((O p_c.1 p_c.2).modPatch iStar).2 (wSeq (φ (n + N0))).2]
  have hVTend : Filter.Tendsto vSeq Filter.atTop (nhds vStar) := by
    have hF : ∀ {x y : Bool} {uStar sStar : ℂ}, P1Same x uStar y sStar →
        ContinuousAt (p1FactorCoord x y) uStar ∧ p1FactorCoord x y uStar = sStar := by
      intro x y uStar sStar h
      rcases h with ⟨rfl, rfl⟩ | ⟨hxy, hu0, rfl⟩
      · exact ⟨by
            have hEq : p1FactorCoord x x = id := funext fun u => by simp [p1FactorCoord]
            rw [hEq]; exact continuousAt_id,
          by simp [p1FactorCoord]⟩
      · exact ⟨by
          have hEq : p1FactorCoord x y = fun u => u⁻¹ := funext fun u => by simp [p1FactorCoord, hxy]
          rw [hEq]; exact continuousAt_inv₀ hu0, by simp [p1FactorCoord, hxy]⟩
    have hWShift : Filter.Tendsto (fun n => wSeq (φ (n + N0))) Filter.atTop (nhds wStar) :=
      hWTend.comp (Filter.tendsto_add_atTop_nat N0)
    rw [tendsto_pi_nhds]; intro l; fin_cases l
    · change Filter.Tendsto (fun n => p1FactorCoord aStar ((O p_c.1 p_c.2).modPatch iStar).1
        (wSeq (φ (n + N0))).1) Filter.atTop (nhds (vStar 0))
      have hEq0 : p1FactorCoord aStar ((O p_c.1 p_c.2).modPatch iStar).1 wStar.1 = vStar 0 := (hF hP1Star.1).2
      rw [← hEq0]
      exact (hF hP1Star.1).1.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hWShift)
    · change Filter.Tendsto (fun n => p1FactorCoord bStar ((O p_c.1 p_c.2).modPatch iStar).2
        (wSeq (φ (n + N0))).2) Filter.atTop (nhds (vStar 1))
      have hEq1 : p1FactorCoord bStar ((O p_c.1 p_c.2).modPatch iStar).2 wStar.2 = vStar 1 := (hF hP1Star.2).2
      rw [← hEq1]
      exact (hF hP1Star.2).1.tendsto.comp (continuous_snd.continuousAt.tendsto.comp hWShift)
  have hPShift : Filter.Tendsto (fun n => pSeq (φ (n + N0))) Filter.atTop (nhds p_c) :=
    hPTend.comp (Filter.tendsto_add_atTop_nat N0)
  have hYShift : Filter.Tendsto (fun n => atlasCoord (O (pSeq (φ (n + N0))).1 (pSeq (φ (n + N0))).2).phiY
      ((O (pSeq (φ (n + N0))).1 (pSeq (φ (n + N0))).2).Q 0 aStar bStar (wSeq (φ (n + N0)))) i) Filter.atTop (nhds y_c) :=
    hYTend.comp (Filter.tendsto_add_atTop_nat N0)
  have hEvVBall : ∀ᶠ n in Filter.atTop, vSeq n ∈ Metric.ball vStar rVStar :=
    hVTend.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrVStar))
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hEvVBall
  let ps : ℕ → H1PassiveParameterV1 k := fun m => pSeq (φ (m + N1 + N0))
  let vs : ℕ → H3ModQ := fun m => vSeq (m + N1)
  have hVsMem : ∀ m, vs m ∈ Metric.ball vStar rVStar := fun m => hN1 (m + N1) (Nat.le_add_left N1 m)
  have hPsMem : ∀ m, ps m ∈ ΩStar := fun m => (hN0 (m + N1 + N0) (Nat.le_add_left N0 (m + N1))).1
  have hMPs : ∀ m, (O (ps m).1 (ps m).2).modPatch iStar = (O p_c.1 p_c.2).modPatch iStar :=
    fun m => (hN0 (m + N1 + N0) (Nat.le_add_left N0 (m + N1))).2.1
  have hSameM : ∀ m, P1P1Same aStar bStar (wSeq (φ (m + N1 + N0)))
      ((O p_c.1 p_c.2).modPatch iStar).1 ((O p_c.1 p_c.2).modPatch iStar).2 (vs m 0, vs m 1) := fun m => by
    obtain ⟨v0, _, hv0⟩ := (hN0 (m + N1 + N0) (Nat.le_add_left N0 (m + N1))).2.2
    have hF : ∀ {x y : Bool} {u s : ℂ}, P1Same x u y s → p1FactorCoord x y u = s := fun h => by
      rcases h with ⟨rfl, rfl⟩ | ⟨hxy, _, rfl⟩ <;> simp [p1FactorCoord, *]
    have hEqV : (vs m 0, vs m 1) = (v0 0, v0 1) := Prod.ext (hF hv0.1) (hF hv0.2)
    rwa [hEqV]
  have hPhiCont : ContinuousAt (fun x : H1PassiveParameterV1 k × H3ModQ =>
      f1PhaseToContact (phi_stStar x.1 (![0, x.2 0, x.2 1], ![1, 0, 0]))) (p_c, vStar) := by
    have hInT : (![0, vStar 0, vStar 1], ![1, 0, 0]) ∈ h3Tube (Metric.ball vStar rVStar) rZStar rThStar :=
      s33b2b1a0_h3Tube_lam0_mem (Metric.mem_ball_self hrVStar) hrZStar hrThStar one_ne_zero
    have hPhiAt := (hPhiStarAn (p_c, (![0, vStar 0, vStar 1], ![1, 0, 0])) ⟨hpcΩStar, hInT⟩).continuousAt
    have hNz0 : (phi_stStar p_c (![0, vStar 0, vStar 1], ![1, 0, 0])).2 0 ≠ 0 := by
      obtain ⟨t', ht', hEq⟩ := (hPhiStarFib p_c hpcΩStar).2.2.2.2.2.2.1 _ ⟨hInT, rfl, rfl, rfl, one_ne_zero⟩
      rw [hEq]; exact ht'
    have hP2C : ContinuousAt f1PhaseToContact (phi_stStar p_c (![0, vStar 0, vStar 1], ![1, 0, 0])) := by
      refine continuousAt_pi.mpr fun l => ?_
      fin_cases l
      · change ContinuousAt (fun q : F1PhasePt => q.1 0) _
        exact ((continuous_apply 0).comp continuous_fst).continuousAt
      · change ContinuousAt (fun q : F1PhasePt => q.1 1) _
        exact ((continuous_apply 1).comp continuous_fst).continuousAt
      · change ContinuousAt (fun q : F1PhasePt => q.2 1 / q.2 0) _
        exact ((continuous_apply 1).comp continuous_snd).continuousAt.div
          ((continuous_apply 0).comp continuous_snd).continuousAt hNz0
      · change ContinuousAt (fun q : F1PhasePt => q.2 2 / q.2 0) _
        exact ((continuous_apply 2).comp continuous_snd).continuousAt.div
          ((continuous_apply 0).comp continuous_snd).continuousAt hNz0
      · change ContinuousAt (fun q : F1PhasePt => q.1 2) _
        exact ((continuous_apply 2).comp continuous_fst).continuousAt
    have hMapC : Continuous (fun x : H1PassiveParameterV1 k × H3ModQ => (x.1, ((![0, x.2 0, x.2 1], ![1, 0, 0]) : F1PhasePt))) :=
      continuous_fst.prodMk ((continuous_pi fun l => by
        fin_cases l
        · exact continuous_const
        · exact (continuous_apply 0).comp continuous_snd
        · exact (continuous_apply 1).comp continuous_snd).prodMk continuous_const)
    have hPhiComp : ContinuousAt (fun x : H1PassiveParameterV1 k × H3ModQ =>
        phi_stStar x.1 (![0, x.2 0, x.2 1], ![1, 0, 0])) (p_c, vStar) :=
      ContinuousAt.comp (g := fun u : H1PassiveParameterV1 k × F1PhasePt => phi_stStar u.1 u.2)
        (f := fun x : H1PassiveParameterV1 k × H3ModQ => (x.1, ((![0, x.2 0, x.2 1], ![1, 0, 0]) : F1PhasePt)))
        hPhiAt (hMapC.continuousAt (x := (p_c, vStar)))
    exact ContinuousAt.comp (g := f1PhaseToContact) hP2C hPhiComp
  let xSeq : ℕ → P9Pt := fun m => f1PhaseToContact (phi_stStar (ps m) (![0, vs m 0, vs m 1], ![1, 0, 0]))
  have hPairM : ∀ m, xSeq m ∈ (O (ps m).1 (ps m).2).OY iStar i ∧
      (O (ps m).1 (ps m).2).phiY iStar i (xSeq m) =
        atlasCoord (O (ps m).1 (ps m).2).phiY ((O (ps m).1 (ps m).2).Q 0 aStar bStar (wSeq (φ (m + N1 + N0)))) i := fun m => by
    have hInT := s33b2b1a0_h3Tube_lam0_mem (hVsMem m) hrZStar hrThStar one_ne_zero
    obtain ⟨t', ht', hEq⟩ := (hPhiStarFib (ps m) (hPsMem m)).2.2.2.2.2.2.1 _ ⟨hInT, rfl, rfl, rfl, one_ne_zero⟩
    have hPC : xSeq m = atlasCoord (O (ps m).1 (ps m).2).phiY
        ((O (ps m).1 (ps m).2).Q 0 ((O (ps m).1 (ps m).2).modPatch iStar).1 ((O (ps m).1 (ps m).2).modPatch iStar).2
          (vs m 0, vs m 1)) iStar := by
      dsimp only [xSeq]; rw [hEq, hcStarIdx]
      exact s33b2b1a0_p2c_c2p _ t' ht'
    have hModM : ((vs m 0, vs m 1), (1 : ℂ)) ∈ (O (ps m).1 (ps m).2).modDom 0 iStar := by
      obtain ⟨_, _, _, _, _, _, hSt⟩ := F.base.atlas_standard cStar (ps m, (0 : MPt)) (hXStarMem (ps m) (hPsMem m))
      rw [← hcStarIdx]; exact hSt.2.2.2.2.2.1 (vs m) (hVStarSub (hVsMem m)) 1 one_ne_zero
    have hInM : AtlasInChart (O (ps m).1 (ps m).2).OY
        ((O (ps m).1 (ps m).2).Q 0 ((O (ps m).1 (ps m).2).modPatch iStar).1 ((O (ps m).1 (ps m).2).modPatch iStar).2
          (vs m 0, vs m 1)) iStar :=
      ((F.base.locally_standard (ps m, (0 : MPt)) (F.base.rootParent_inside cStar (hXStarMem (ps m) (hPsMem m)))).2.1
        iStar (vs m 0, vs m 1) 1).mp hModM |>.2
    have hOpm := F.base.fibre (ps m) (F.param_subset (hΩsub (hΩStarSub (hPsMem m)).1))
    have hAtpm : IsHoloAtlas 5 (O (ps m).1 (ps m).2).UY (O (ps m).1 (ps m).2).OY (O (ps m).1 (ps m).2).phiY :=
      hOpm.2.2.2.2.2.2.2.2.2.2.2.2.1.1.1
    have hSkypm := (hOpm.2.2.2.2.2.2.2.2.2.2.2.2.1.1.2.2.2).self_of_nhds
    dsimp only [opToCalibratedAffine] at hSkypm
    have hP1m : P1P1Same aStar bStar (wSeq (φ (m + N1 + N0)))
        ((O (ps m).1 (ps m).2).modPatch iStar).1 ((O (ps m).1 (ps m).2).modPatch iStar).2 (vs m 0, vs m 1) := by
      rw [hMPs m]; exact hSameM m
    have hSameAt := hSkypm.1 _ _ _ _ _ _ hP1m
    have hInMSame : AtlasSame (O (ps m).1 (ps m).2).OY (O (ps m).1 (ps m).2).phiY
        ((O (ps m).1 (ps m).2).Q 0 ((O (ps m).1 (ps m).2).modPatch iStar).1
          ((O (ps m).1 (ps m).2).modPatch iStar).2 (vs m 0, vs m 1))
        (iStar, atlasCoord (O (ps m).1 (ps m).2).phiY
          ((O (ps m).1 (ps m).2).Q 0 ((O (ps m).1 (ps m).2).modPatch iStar).1
            ((O (ps m).1 (ps m).2).modPatch iStar).2 (vs m 0, vs m 1)) iStar) := ⟨hInM, rfl⟩
    have hTr := s33b2b1a0_atlasSame_trans hAtpm hSameAt hInMSame
    have hInI : AtlasInChart (O (ps m).1 (ps m).2).OY
        ((O (ps m).1 (ps m).2).Q 0 aStar bStar (wSeq (φ (m + N1 + N0)))) i := by
      have h1 := hInSeq (φ (m + N1 + N0))
      rwa [(hφ_ab (m + N1 + N0)).1, (hφ_ab (m + N1 + N0)).2] at h1
    have hTr' : AtlasSame (O (ps m).1 (ps m).2).OY (O (ps m).1 (ps m).2).phiY
        ((O (ps m).1 (ps m).2).Q 0 aStar bStar (wSeq (φ (m + N1 + N0)))) (iStar, xSeq m) := by
      rw [hPC]; exact hTr
    have hToI : AtlasSame (O (ps m).1 (ps m).2).OY (O (ps m).1 (ps m).2).phiY
        ((O (ps m).1 (ps m).2).Q 0 aStar bStar (wSeq (φ (m + N1 + N0))))
        (i, atlasCoord (O (ps m).1 (ps m).2).phiY ((O (ps m).1 (ps m).2).Q 0 aStar bStar (wSeq (φ (m + N1 + N0)))) i) :=
      ⟨hInI, rfl⟩
    exact s33b2b1a0_atlasSame_trans hAtpm (s33b2b1a0_atlasSame_symm hAtpm hTr') hToI
  let x_lim : P9Pt := f1PhaseToContact (phi_stStar p_c (![0, vStar 0, vStar 1], ![1, 0, 0]))
  have hXLimEq : x_lim = atlasCoord (O p_c.1 p_c.2).phiY
      ((O p_c.1 p_c.2).Q 0 ((O p_c.1 p_c.2).modPatch iStar).1 ((O p_c.1 p_c.2).modPatch iStar).2 (vStar 0, vStar 1)) iStar := by
    have hInT := s33b2b1a0_h3Tube_lam0_mem (V := Metric.ball vStar rVStar) (q := vStar)
      (Metric.mem_ball_self hrVStar) hrZStar hrThStar one_ne_zero
    obtain ⟨t', ht', hEq⟩ := (hPhiStarFib p_c hpcΩStar).2.2.2.2.2.2.1 _ ⟨hInT, rfl, rfl, rfl, one_ne_zero⟩
    dsimp only [x_lim]; rw [hEq, hcStarIdx]
    exact s33b2b1a0_p2c_c2p _ t' ht'
  have hInLimV : AtlasInChart (O p_c.1 p_c.2).OY
      ((O p_c.1 p_c.2).Q 0 ((O p_c.1 p_c.2).modPatch iStar).1 ((O p_c.1 p_c.2).modPatch iStar).2 (vStar 0, vStar 1)) iStar := by
    have hModL : ((vStar 0, vStar 1), (1 : ℂ)) ∈ (O p_c.1 p_c.2).modDom 0 iStar := by
      obtain ⟨_, _, _, _, _, _, hSt⟩ := F.base.atlas_standard cStar (p_c, (0 : MPt)) hcStarAct.2.1
      rw [← hcStarIdx]; exact hSt.2.2.2.2.2.1 vStar hcStarAct.2.2 1 one_ne_zero
    exact ((F.base.locally_standard (p_c, (0 : MPt)) (F.base.rootParent_inside cStar hcStarAct.2.1)).2.1
      iStar (vStar 0, vStar 1) 1).mp hModL |>.2
  have hXLimUY : x_lim ∈ (O p_c.1 p_c.2).UY iStar := hXLimEq.symm ▸ (hAt.2.1 iStar _).2 (hAt.2.2.2.2.1 _ iStar hInLimV)
  have hPS : Filter.Tendsto ps Filter.atTop (nhds p_c) := hPShift.comp (Filter.tendsto_add_atTop_nat N1)
  have hVS : Filter.Tendsto vs Filter.atTop (nhds vStar) := hVTend.comp (Filter.tendsto_add_atTop_nat N1)
  have hXTend : Filter.Tendsto xSeq Filter.atTop (nhds x_lim) :=
    (hPhiCont.tendsto).comp (hPS.prodMk_nhds hVS)
  have hPhiYTend : Filter.Tendsto (fun m => (O (ps m).1 (ps m).2).phiY iStar i (xSeq m)) Filter.atTop (nhds y_c) := by
    have hEqF : (fun m => (O (ps m).1 (ps m).2).phiY iStar i (xSeq m)) =
        (fun m => atlasCoord (O (ps m).1 (ps m).2).phiY ((O (ps m).1 (ps m).2).Q 0 aStar bStar (wSeq (φ (m + N1 + N0)))) i) :=
      funext fun m => (hPairM m).2
    rw [hEqF]; exact hYShift.comp (Filter.tendsto_add_atTop_nat N1)
  obtain ⟨hxLimOY, hxLimPhi⟩ := hHaus iStar i p_c hpcΩ x_lim hXLimUY y_c hycUY
    ⟨ps, xSeq, fun m => ⟨(hΩStarSub (hPsMem m)).1, (hPairM m).1⟩, hPS, hXTend, hPhiYTend⟩
  have hSameLim : P1P1Same aStar bStar wStar σ.1 σ.2 (q_c 0, q_c 1) := by
    have hA1 := hSkyAt.1 _ _ _ _ _ _ hP1Star
    have hA2 : AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY
        ((O p_c.1 p_c.2).Q 0 ((O p_c.1 p_c.2).modPatch iStar).1 ((O p_c.1 p_c.2).modPatch iStar).2 (vStar 0, vStar 1))
        (iStar, x_lim) := ⟨hInLimV, hXLimEq.symm⟩
    have hA3 : AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY (iStar, x_lim) (i, y_c) := ⟨hxLimOY, hxLimPhi⟩
    have hA4 : AtlasSame (O p_c.1 p_c.2).OY (O p_c.1 p_c.2).phiY (i, y_c) ((O p_c.1 p_c.2).Q 0 σ.1 σ.2 (q_c 0, q_c 1)) :=
      s33b2b1a0_atlasSame_symm hAt ⟨hInC, rfl⟩
    exact hSkyAt.2.1.1 _ _ _ _ _ _
      (s33b2b1a0_atlasSame_trans hAt (s33b2b1a0_atlasSame_trans hAt (s33b2b1a0_atlasSame_trans hAt hA1 hA2) hA3) hA4)
  have hEvHit := hWTend.eventually (s33b2b1a0_p1p1_open_nhds hVo hqcV hSameLim)
  obtain ⟨n, q', hq'V, hP1Hit⟩ := hEvHit.exists
  have hNot := hNotSeq (φ n) q' hq'V
  rw [(hφ_ab n).1, (hφ_ab n).2] at hNot
  exact hNot hP1Hit

/-! ### Section 3: Main Theorem -/

/-- Proof theorem for S3 Helper S3.3b2b1a0. -/
theorem S_h_4c2d_lorentz_family_sky_ball_and_symplect_v1_v1
    (hStG : T_h_4c2d_lorentz_family_sky_straight_geom_v1)
    (hC2a : T_h_4c2a_local_quant_and_unitary_v1) :
    T_h_4c2d_lorentz_family_sky_ball_and_symplect_v1 :=
  ⟨fun hΩo hp₀ hVo hq₀ hrZ hrTh hWo hWc hCont hHom hAt =>
      s33b2b1a0_h3Tube_shrink hΩo hp₀ hVo hq₀ hrZ hrTh hWo hWc hCont hHom hAt,
   ⟨fun hΦ => s33b2b1a0_schwarz_p9 hC2a hΦ,
    fun hΦ hc hcNe => s33b2b1a0_symplect_analyticOnNhd hΦ hc hcNe,
    fun q t ht => s33b2b1a0_symplect_hom q t ht,
    fun hΦd hcd hcNe hC1 q hq v => s33b2b1a0_symplect_oneForm hΦd hcd hcNe hC1 q hq v⟩,
   fun Ω U hΩo hUo hUc l => s33b2b1a0_f4Family_coordY Ω U hΩo hUo hUc l,
   fun hSt hVo hVpc hq0 hVsub hrZ hrZle hrTh hrThle =>
      s33b2b1a0_h1ChosenStraightening_shrink hSt hVo hVpc hq0 hVsub hrZ hrZle hrTh hrThle,
   fun F Ω_all p_c i q_c V_open hΩo hΩsub hpcΩ hpcCore hHaus hVo hqcV hInC =>
      s33b2b1a0_sky_ball_nhds hStG F Ω_all p_c i q_c V_open hΩo hΩsub hpcΩ hpcCore hHaus hVo hqcV hInC⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
