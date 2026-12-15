module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2d_lorentz_family_central_b2_analytic_tools_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_h_4c2a_local_quant_and_unitary_v1
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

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

theorem S_h_4c2d_lorentz_family_central_b2_analytic_tools_v1_v1 (hC2a : T_h_4c2a_local_quant_and_unitary_v1) : T_h_4c2d_lorentz_family_central_b2_analytic_tools_v1 :=
  ⟨fun hΩo hp₀ hVo hq₀ hrZ hrTh hWo hWc hCont hHom hAt =>
      s33b2b1a0_h3Tube_shrink hΩo hp₀ hVo hq₀ hrZ hrTh hWo hWc hCont hHom hAt,
   ⟨fun hΦ => s33b2b1a0_schwarz_p9 hC2a hΦ,
    fun hΦ hc hcNe => s33b2b1a0_symplect_analyticOnNhd hΦ hc hcNe,
    fun q t ht => s33b2b1a0_symplect_hom q t ht,
    fun hΦd hcd hcNe hC1 q hq v => s33b2b1a0_symplect_oneForm hΦd hcd hcNe hC1 q hq v⟩,
   fun Ω U hΩo hUo hUc l => s33b2b1a0_f4Family_coordY Ω U hΩo hUo hUc l,
   fun hSt hVo hVpc hq0 hVsub hrZ hrZle hrTh hrThle =>
      s33b2b1a0_h1ChosenStraightening_shrink hSt hVo hVpc hq0 hVsub hrZ hrZle hrTh hrThle,
   s33b2b1a0_p2c_c2p,
   fun hq hrZ hrTh ht => s33b2b1a0_h3Tube_lam0_mem hq hrZ hrTh ht⟩

end ProjectiveTwistorEinsteinGerms.Cards

end
