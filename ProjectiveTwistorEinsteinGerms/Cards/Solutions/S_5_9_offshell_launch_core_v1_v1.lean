module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_launch_core_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_aux_density_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_5_9_offshell_charts_eval_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_estimates
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_branch
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_sky_glue
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_an19_conj_ray_object
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_moser_overlap_atlas_same
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Tactic.Linarith

/-!
# Solution card `S_5_9_offshell_launch_core_v1_v1`

Proves `T_5_9_offshell_launch_core_v1` (Block I-B Card B4b2): `W`-free off-shell launch core,
auxiliary density, quantitative nearness, conjugated holomorphic atlas, and all non-optical stage
clauses on `an11Domains`.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set Metric Filter
open scoped Topology BigOperators

/-! ### Domain, sky buffer, and Moser helpers -/

private theorem b4b2_launchTube_isOpen (δ R : ℝ) : IsOpen (k5Tube δ R) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))

private theorem b4b2_launchPhysicalTube_isOpen (δ R : ℝ) : IsOpen (launchPhysicalTube δ R) :=
  (isOpen_lt (continuous_apply (0 : Fin 5)).norm continuous_const).inter
    ((isOpen_lt (continuous_apply (1 : Fin 5)).norm continuous_const).inter
      ((isOpen_lt (continuous_apply (2 : Fin 5)).norm continuous_const).inter
        ((isOpen_lt (continuous_apply (3 : Fin 5)).norm continuous_const).inter
          (isOpen_lt (continuous_apply (4 : Fin 5)).norm continuous_const))))

private theorem b4b2_launchOverlapCore_isOpen (δ R η : ℝ) (i j : K5Chart) :
    IsOpen (launchOverlapCore δ R η i j) := by
  have h2 : IsOpen {x : P9Pt | i.2 ≠ j.2 → η < ‖x 2‖} := by
    by_cases h : i.2 = j.2
    · simp [h]
    · simpa [h] using isOpen_lt continuous_const (continuous_apply (2 : Fin 5)).norm
  have h4 : IsOpen {x : P9Pt | i.1 ≠ j.1 → η < ‖x 4‖} := by
    by_cases h : i.1 = j.1
    · simp [h]
    · simpa [h] using isOpen_lt continuous_const (continuous_apply (4 : Fin 5)).norm
  show IsOpen (k5Tube δ R ∩ ({x : P9Pt | i.2 ≠ j.2 → η < ‖x 2‖} ∩
    {x : P9Pt | i.1 ≠ j.1 → η < ‖x 4‖}))
  exact (b4b2_launchTube_isOpen δ R).inter (h2.inter h4)

private theorem b4b2_compactModelSky_mem_tube {δ R : ℝ} (hδ : 0 < δ) (hR : 1 < R)
    {z : P9Pt} (hz : CompactModelSky z) : z ∈ k5Tube δ R := by
  obtain ⟨⟨h0, h1, h3⟩, h2, h4⟩ := hz
  refine ⟨?_, ?_, ?_, h2.trans_lt hR, h4.trans_lt hR⟩
  · rw [h0, norm_zero]; exact hδ
  · rw [h1, norm_zero]; exact hδ
  · rw [h3, norm_zero]; exact hδ

private theorem b4b2_transition_two {i j : K5Chart} (h : i.2 ≠ j.2) (z : P9Pt) :
    k5Transition i j z 2 = (z 2)⁻¹ := by
  by_cases h1 : i.1 = j.1 <;> simp [k5Transition, k5FlipKappa, k5FlipPi, h, h1]

private theorem b4b2_transition_four {i j : K5Chart} (h : i.1 ≠ j.1) (z : P9Pt) :
    k5Transition i j z 4 = (z 4)⁻¹ := by
  by_cases h2 : i.2 = j.2 <;> simp [k5Transition, k5FlipKappa, k5FlipPi, h, h2]

private theorem b4b2_oneLeNorm {w : ℂ} (hw : w ≠ 0) (h : ‖w⁻¹‖ ≤ 1) : 1 ≤ ‖w‖ := by
  rw [norm_inv] at h
  exact (inv_le_one₀ (norm_pos_iff.mpr hw)).mp h

private theorem b4b2_compactOverlap_mem {δ R η : ℝ} (hδ : 0 < δ) (hR : 1 < R) (hη : η < 1)
    {i j : K5Chart} {z : P9Pt} (hz : CompactModelSkyOverlap i j z) :
    z ∈ launchOverlapCore δ R η i j := by
  obtain ⟨hsky, ⟨o4, o2⟩, htr⟩ := hz
  refine ⟨b4b2_compactModelSky_mem_tube hδ hR hsky, fun h => ?_, fun h => ?_⟩
  · have hle : ‖(z 2)⁻¹‖ ≤ 1 := by rw [← b4b2_transition_two h z]; exact htr.2.1
    exact hη.trans_le (b4b2_oneLeNorm (o2 h) hle)
  · have hle : ‖(z 4)⁻¹‖ ≤ 1 := by rw [← b4b2_transition_four h z]; exact htr.2.2
    exact hη.trans_le (b4b2_oneLeNorm (o4 h) hle)

private theorem b4b2_an11DomainCore_isOpen (δ Rd r rg a δ₁ R₁ η : ℝ) (s : StoredRayComponent) :
    IsOpen (an11DomainCore δ Rd r rg a δ₁ R₁ η s) := by
  cases s with
  | moser i inv q =>
    cases inv
    · exact b4b2_launchTube_isOpen δ Rd
    · exact b4b2_launchPhysicalTube_isOpen δ₁ R₁
  | moserMultiplier i inv => exact b4b2_launchTube_isOpen δ Rd
  | contact i j q => exact b4b2_launchOverlapCore_isOpen δ Rd η i j
  | multiplier i j inv => exact b4b2_launchOverlapCore_isOpen δ Rd η i j
  | graph i => exact isOpen_ball.prod isOpen_ball
  | graphBeforeEvaluation i => exact isOpen_ball.prod isOpen_ball
  | graphDirectionInverse i q => exact isOpen_ball.prod isOpen_ball
  | evaluation inv q => exact isOpen_ball
  | density inv => exact isOpen_ball
  | cauchy i q => exact b4b2_launchTube_isOpen δ Rd
  | hit i j q => exact b4b2_launchOverlapCore_isOpen δ Rd η i j
  | hitTime i j => exact b4b2_launchOverlapCore_isOpen δ Rd η i j
  | optical i j inv b c => exact b4b2_launchOverlapCore_isOpen δ Rd η i j
  | affine i j q => exact (b4b2_launchOverlapCore_isOpen δ Rd η i j).prod isOpen_ball

private theorem b4b2_hasCommonSkyBuffer {δ Rd r rg a δ₁ R₁ η m : ℝ}
    (hδ : 0 < δ) (hRd : 1 < Rd) (hr : 0 < r) (hrg : r ≤ rg) (ha : 0 < a) (hm : 0 < m) :
    HasCommonSkyBuffer (an11Domains δ Rd r rg a δ₁ R₁ η m) := by
  refine ⟨hr, hRd, ha, fun _ => b4b2_launchTube_isOpen δ Rd, ⟨δ, hδ, fun _ _ h => h⟩,
    fun _ _ _ h => h, fun _ _ _ h => h, ?_, ⟨m, hm, fun s => ⟨isOpen_thickening,
      b4b2_an11DomainCore_isOpen δ Rd r rg a δ₁ R₁ η s, self_subset_thickening hm _,
      fun _ hx => ball_subset_thickening hx m⟩⟩⟩
  intro x hx
  refine ⟨fun _ _ => hx, fun _ => hx, fun _ q hq => ⟨⟨hx, mem_ball_zero_iff.mpr hq⟩,
    ⟨ball_subset_ball hrg hx, mem_ball_zero_iff.mpr hq⟩,
    fun _ => ⟨hx, mem_ball_zero_iff.mpr hq⟩⟩⟩

private theorem b4b2_storedSkyCore {δ Rd r rg a δ₁ R₁ η m : ℝ}
    (hδ : 0 < δ) (hRd : 1 < Rd) (hr : 0 < r) (hrg : r ≤ rg) (ha : 0 < a) (hδ₁ : 0 < δ₁)
    (hR₁ : 1 < R₁) (hη : η < 1) (s : StoredRayComponent) :
    StoredSkyCore s ⊆ (an11Domains δ Rd r rg a δ₁ R₁ η m).core s := by
  have center : (0 : MPt) ∈ ball (0 : MPt) r := mem_ball_self hr
  cases s with
  | moser i inv q =>
    cases inv
    · exact fun _ hz => b4b2_compactModelSky_mem_tube hδ hRd hz
    · rintro z ⟨h0, h1, h2, h3, h4⟩
      refine ⟨?_, ?_, ?_, h3.trans_lt hR₁, h4.trans_lt hR₁⟩
      · change ‖z 0‖ < δ₁; rw [h0, norm_zero]; exact hδ₁
      · change ‖z 1‖ < δ₁; rw [h1, norm_zero]; exact hδ₁
      · change ‖z 2‖ < δ₁; rw [h2, norm_zero]; exact hδ₁
  | moserMultiplier i inv => exact fun _ hz => b4b2_compactModelSky_mem_tube hδ hRd hz
  | contact i j q => exact fun _ hz => b4b2_compactOverlap_mem hδ hRd hη hz
  | multiplier i j inv => exact fun _ hz => b4b2_compactOverlap_mem hδ hRd hη hz
  | graph i =>
    rintro z ⟨h1, h2⟩
    exact ⟨mem_ball_zero_iff.mpr (by rw [h1, norm_zero]; exact hr),
      mem_ball_zero_iff.mpr (h2.trans_lt hRd)⟩
  | graphBeforeEvaluation i =>
    rintro z ⟨h1, h2⟩
    exact ⟨mem_ball_zero_iff.mpr (by rw [h1, norm_zero]; exact hr.trans_le hrg),
      mem_ball_zero_iff.mpr (h2.trans_lt hRd)⟩
  | graphDirectionInverse i q =>
    rintro z ⟨h1, h2⟩
    exact ⟨mem_ball_zero_iff.mpr (by rw [h1, norm_zero]; exact hr),
      mem_ball_zero_iff.mpr (h2.trans_lt hRd)⟩
  | evaluation inv q => intro z hz; change z = 0 at hz; subst hz; exact center
  | density inv => intro z hz; change z = 0 at hz; subst hz; exact center
  | cauchy i q => exact fun _ hz => b4b2_compactModelSky_mem_tube hδ hRd hz
  | hit i j q => exact fun _ hz => b4b2_compactOverlap_mem hδ hRd hη hz
  | hitTime i j => exact fun _ hz => b4b2_compactOverlap_mem hδ hRd hη hz
  | optical i j inv b c => exact fun _ hz => b4b2_compactOverlap_mem hδ hRd hη hz
  | affine i j q =>
    rintro z ⟨h1, h2⟩
    exact ⟨b4b2_compactOverlap_mem hδ hRd hη h1,
      mem_ball_zero_iff.mpr (by rw [h2, norm_zero]; exact ha)⟩

private theorem b4b2_modelSkyIn_chart {δ Rd r rg a δ₁ R₁ η m : ℝ} (hδ : 0 < δ)
    (i : K5Chart) (z : P9Pt) (hz : ModelSkyIn (an11Domains δ Rd r rg a δ₁ R₁ η m) z) :
    z ∈ (an11Domains δ Rd r rg a δ₁ R₁ η m).chart i := by
  obtain ⟨⟨z0, z1, z3⟩, h2, h4⟩ := hz
  change ‖z 0‖ < δ ∧ ‖z 1‖ < δ ∧ ‖z 3‖ < δ ∧ ‖z 2‖ < Rd ∧ ‖z 4‖ < Rd
  rw [z0, z1, z3, norm_zero]
  exact ⟨hδ, hδ, hδ, h2, h4⟩

private def b4b2_multTuple (Y : StoredRayTuple ℂ) (φ₀ : K5Chart → K5Chart → P9Pt → P9Pt)
    (c₀ : K5Chart → K5Chart → P9Pt → ℂ) : StoredRayTuple ℂ
  | .multiplier i j false => an49NormalizedMultiplier Y φ₀ c₀ i j
  | .multiplier i j true => fun z => (an49NormalizedMultiplier Y φ₀ c₀ i j z)⁻¹
  | s => Y s

private theorem b4b2_sign_ne (i : K5Chart) : generationHilbertFrameSign i ≠ 0 := by
  unfold generationHilbertFrameSign
  split_ifs <;> norm_num

private theorem b4b2_reassoc_analyticAt {k : ℕ} {X : Type} [NormedAddCommGroup X]
    [NormedSpace ℂ X] (v : GenerationParam k × ℂ × X) :
    AnalyticAt ℂ (fun v : GenerationParam k × ℂ × X => ((v.1, v.2.1), v.2.2)) v :=
  (analyticAt_fst.prod (analyticAt_fst.comp (f := Prod.snd) analyticAt_snd)).prod
    (analyticAt_snd.comp (f := Prod.snd) analyticAt_snd)

private theorem b4b2_thickBall {a m : ℝ} {x : MPt}
    (hx : x ∈ thickening m (ball (0 : MPt) a)) : ‖x‖ < a + m := by
  obtain ⟨y, hy, hxy⟩ := mem_thickening_iff.mp hx
  rw [mem_ball_zero_iff] at hy
  rw [dist_eq_norm] at hxy
  have h1 := norm_sub_norm_le x y
  linarith

private theorem b4b2_thickProd {a b m : ℝ} {z : MPt × K5Dir}
    (hz : z ∈ thickening m (ball (0 : MPt) a ×ˢ ball (0 : K5Dir) b)) :
    ‖z.1‖ < a + m ∧ ‖z.2‖ < b + m := by
  obtain ⟨y, ⟨hy1, hy2⟩, hzy⟩ := mem_thickening_iff.mp hz
  rw [mem_ball_zero_iff] at hy1 hy2
  rw [Prod.dist_eq] at hzy
  obtain ⟨d1, d2⟩ := max_lt_iff.mp hzy
  rw [dist_eq_norm] at d1 d2
  have h1 := norm_sub_norm_le z.1 y.1
  have h2 := norm_sub_norm_le z.2 y.2
  exact ⟨by linarith, by linarith⟩

/-! ### Quantitative nearness and quadratic bounds (W-free port of `an38s_auxNear`) -/

private abbrev b4b2_pullDet {Q : Type} (I : Q × MPt → MPt) (gf : Q → MetricField) (w : Q × MPt) : ℂ :=
  (ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (gf w.1) w.2).det

private abbrev b4b2_trace {Q : Type} (I : Q × MPt → MPt) (gf : Q → MetricField) (w : Q × MPt) : ℂ :=
  ∑ i : Index, ∑ j : Index, FixedTangent.metric i j *
    ((ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (gf w.1) w.2)⁻¹) i j

private def b4b2_partialDev {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] (F : Q × MPt → MPt)
    (w : Q × MPt) : MPt →L[ℂ] MPt :=
  (fderiv ℂ F w).comp (ContinuousLinearMap.inr ℂ Q MPt) - ContinuousLinearMap.id ℂ MPt

private def b4b2_good {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] (I E4 : Q × MPt → MPt)
    (gf : Q → MetricField) (A : Set Q) (c : ℝ) : Set (Q × MPt) :=
  {w | AnalyticAt ℂ (fun u => b4b2_pullDet I gf u) w ∧ AnalyticAt ℂ (fun u => b4b2_trace I gf u) w ∧
    AnalyticAt ℂ I w ∧ AnalyticAt ℂ E4 w ∧ w.1 ∈ A ∧ b4b2_pullDet I gf w ≠ 0 ∧
    ‖b4b2_trace I gf w - 4‖ < 2 ∧ ‖I w‖ < c ∧ ‖b4b2_partialDev E4 w‖ < 1}

private theorem b4b2_partialV {Q V : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (F : Q × MPt → V) (q : Q) (y : MPt) (h : DifferentiableAt ℂ F (q, y)) :
    HasFDerivAt (fun x => F (q, x))
      ((fderiv ℂ F (q, y)).comp (ContinuousLinearMap.inr ℂ Q MPt)) y :=
  HasFDerivAt.comp (f := fun x : MPt => ((q, x) : Q × MPt)) y
    h.hasFDerivAt (hasFDerivAt_prodMk_right q y)

private theorem b4b2_jac {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (F : Q × MPt → MPt) {w₀ : Q × MPt} (hF : AnalyticAt ℂ F w₀) (a b : Index) :
    AnalyticAt ℂ (fun w : Q × MPt =>
      ActualNonlinearMetricPullback.jacobian (fun x => F (w.1, x)) w.2 a b) w₀ := by
  have hL : AnalyticAt ℂ (fun w : Q × MPt =>
      fderiv ℂ F w (((0 : Q), (Pi.single b (1 : ℂ) : MPt)) : Q × MPt) a) w₀ :=
    (ContinuousLinearMap.analyticAt
      ((ContinuousLinearMap.proj a : MPt →L[ℂ] ℂ).comp
        (ContinuousLinearMap.apply ℂ MPt (((0 : Q), (Pi.single b (1 : ℂ) : MPt)) : Q × MPt)))
      (fderiv ℂ F w₀)).comp hF.fderiv
  refine hL.congr ?_
  filter_upwards [hF.eventually_analyticAt] with w hw
  obtain ⟨q, y⟩ := w
  show fderiv ℂ F (q, y) (((0 : Q), (Pi.single b (1 : ℂ) : MPt)) : Q × MPt) a =
    fderiv ℂ (fun x => F (q, x)) y (Pi.single b (1 : ℂ)) a
  rw [(b4b2_partialV F q y hw.differentiableAt).fderiv]; rfl

private theorem b4b2_mul_entries {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A B : E → Matrix Index Index ℂ} {x : E}
    (hA : ∀ i j, AnalyticAt ℂ (fun y => A y i j) x)
    (hB : ∀ i j, AnalyticAt ℂ (fun y => B y i j) x) (i j : Index) :
    AnalyticAt ℂ (fun y => (A y * B y) i j) x := by
  simp only [Matrix.mul_apply]
  exact Finset.analyticAt_fun_sum _ fun l _ => (hA i l).fun_mul (hB l j)

private theorem b4b2_pull_entries {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (I : Q × MPt → MPt) (gf : Q → MetricField) {w₀ : Q × MPt} (hI : AnalyticAt ℂ I w₀)
    (hg : ∀ i j, AnalyticAt ℂ (fun v : Q × MPt => gf v.1 v.2 i j) (w₀.1, I w₀)) (a b : Index) :
    AnalyticAt ℂ (fun w : Q × MPt =>
      ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (gf w.1) w.2 a b) w₀ := by
  have hJ := b4b2_jac I hI
  have hG : ∀ a b, AnalyticAt ℂ (fun w : Q × MPt => gf w.1 (I (w.1, w.2)) a b) w₀ := fun a b =>
    (hg a b).comp (f := fun w : Q × MPt => ((w.1, I w) : Q × MPt)) (x := w₀) (analyticAt_fst.prod hI)
  have h1 := b4b2_mul_entries
    (A := fun w : Q × MPt => (ActualNonlinearMetricPullback.jacobian (fun x => I (w.1, x)) w.2).transpose)
    (B := fun w : Q × MPt => gf w.1 (I (w.1, w.2))) (fun a b => hJ b a) hG
  exact b4b2_mul_entries
    (A := fun w : Q × MPt =>
      (ActualNonlinearMetricPullback.jacobian (fun x => I (w.1, x)) w.2).transpose * gf w.1 (I (w.1, w.2)))
    (B := fun w : Q × MPt => ActualNonlinearMetricPullback.jacobian (fun x => I (w.1, x)) w.2)
    h1 hJ a b

private theorem b4b2_pullback_mark (χ : MPt → MPt) (g : MetricField) (h0 : χ 0 = 0)
    (hdχ : HasFDerivAt χ (ContinuousLinearMap.id ℂ MPt) 0) (hg : g 0 = FixedTangent.metric) :
    ActualNonlinearMetricPullback.pullback χ g 0 = FixedTangent.metric := by
  have hJ : ActualNonlinearMetricPullback.jacobian χ 0 = 1 := by
    unfold ActualNonlinearMetricPullback.jacobian; rw [hdχ.fderiv]; exact LinearMap.toMatrix'_id
  show (ActualNonlinearMetricPullback.jacobian χ 0).transpose * g (χ 0) *
      ActualNonlinearMetricPullback.jacobian χ 0 = _
  rw [hJ, h0, hg, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

private theorem b4b2_metric_inv : (FixedTangent.metric)⁻¹ = FixedTangent.metric :=
  Matrix.inv_eq_left_inv FixedTangent.metric_mul_self

private theorem b4b2_metric_trace : (∑ i : Index, ∑ j : Index,
    FixedTangent.metric i j * FixedTangent.metric i j) = 4 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, FixedTangent.metric, FixedTangent.epsilonLower]
  norm_num

private theorem b4b2_metric_det : (FixedTangent.metric).det ≠ 0 := by
  intro h
  have h1 := congrArg Matrix.det FixedTangent.metric_mul_self
  rw [Matrix.det_mul, h, zero_mul, Matrix.det_one] at h1
  exact zero_ne_one h1

private theorem b4b2_good_isOpen {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (I E4 : Q × MPt → MPt) (gf : Q → MetricField) {A : Set Q} (hA : IsOpen A) (c : ℝ) :
    IsOpen (b4b2_good I E4 gf A c) := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hw
  have hP : ContinuousAt (b4b2_partialDev E4) w :=
    (h4.fderiv.continuousAt.clm_comp continuousAt_const).sub continuousAt_const
  filter_upwards [h1.eventually_analyticAt, h2.eventually_analyticAt, h3.eventually_analyticAt,
    h4.eventually_analyticAt, continuous_fst.continuousAt.preimage_mem_nhds (hA.mem_nhds h5),
    h1.continuousAt.eventually_ne h6,
    (h2.continuousAt.sub continuousAt_const).norm.eventually_lt continuousAt_const h7,
    h3.continuousAt.norm.eventually_lt continuousAt_const h8,
    hP.norm.eventually_lt continuousAt_const h9] with v a1 a2 a3 a4 a5 a6 a7 a8 a9
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩

private theorem b4b2_linBound {Q V : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] {K : Set Q} (hK : IsCompact K)
    (F : Q × MPt → V) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hF : ∀ q ∈ K, ∀ y ∈ closedBall (0 : MPt) ρ, AnalyticAt ℂ F (q, y))
    (h0 : ∀ q ∈ K, F (q, 0) = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ K, ∀ y : MPt, ‖y‖ ≤ ρ → ‖F (q, y)‖ ≤ B * ‖y‖ := by
  have hcont : ContinuousOn (fderiv ℂ F) (K ×ˢ closedBall (0 : MPt) ρ) := fun w hw =>
    (hF w.1 hw.1 w.2 hw.2).fderiv.continuousAt.continuousWithinAt
  obtain ⟨B₀, hB₀⟩ := (hK.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hcont
  refine ⟨max B₀ 0, le_max_right _ _, fun q hq y hy => ?_⟩
  have hbd : ∀ x ∈ closedBall (0 : MPt) ρ,
      ‖(fderiv ℂ F (q, x)).comp (ContinuousLinearMap.inr ℂ Q MPt)‖ ≤ max B₀ 0 := fun x hx =>
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <|
      (mul_le_mul ((hB₀ (q, x) ⟨hq, hx⟩).trans (le_max_left _ _))
        (ContinuousLinearMap.norm_inr_le_one ℂ Q MPt) (norm_nonneg _) (le_max_right _ _)).trans
        (by rw [mul_one])
  have hmv := (convex_closedBall (0 : MPt) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx => (b4b2_partialV F q x (hF q hq x hx).differentiableAt).hasFDerivWithinAt) hbd
    (mem_closedBall_self hρ) (mem_closedBall_zero_iff.mpr hy)
  rwa [h0 q hq, sub_zero, sub_zero] at hmv

private def b4b2_pre (Q : Type) [NormedAddCommGroup Q] [NormedSpace ℂ Q] :
    (Q × MPt →L[ℂ] MPt) →L[ℂ] (MPt →L[ℂ] MPt) :=
  (ContinuousLinearMap.compL ℂ MPt (Q × MPt) MPt).flip (ContinuousLinearMap.inr ℂ Q MPt)

private def b4b2_dev {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] (F : Q × MPt → MPt)
    (w : Q × MPt) : MPt →L[ℂ] MPt :=
  b4b2_pre Q (fderiv ℂ F w) - ContinuousLinearMap.id ℂ MPt

private theorem b4b2_meanQuad {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q]
    (F : Q × MPt → MPt) (q : Q) {ρ B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ y ∈ closedBall (0 : MPt) ρ, DifferentiableAt ℂ F (q, y)) (hF0 : F (q, 0) = 0)
    (hb : ∀ y : MPt, ‖y‖ ≤ ρ → ‖b4b2_dev F (q, y)‖ ≤ B * ‖y‖) (y : MPt) (hy : ‖y‖ ≤ ρ) :
    ‖F (q, y) - y‖ ≤ B * ‖y‖ ^ 2 := by
  have hs : closedBall (0 : MPt) ‖y‖ ⊆ closedBall (0 : MPt) ρ := closedBall_subset_closedBall hy
  have hmv := (convex_closedBall (0 : MPt) ‖y‖).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun x hx => (b4b2_partialV F q x (hF x (hs hx))).hasFDerivWithinAt)
    (fun x hx => (hb x ((mem_closedBall_zero_iff.mp hx).trans hy)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hB))
    (mem_closedBall_self (norm_nonneg y)) (mem_closedBall_zero_iff.mpr le_rfl)
  rw [hF0, sub_zero, sub_zero, ContinuousLinearMap.id_apply] at hmv
  exact hmv.trans (by ring_nf; exact le_rfl)

private theorem b4b2_auxNear {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℂ Q] [ProperSpace Q]
    {C A : Set Q} (hC : IsCompact C) (hA : IsOpen A) (hCA : C ⊆ A)
    (I E4 : Q × MPt → MPt) (gf : Q → MetricField) {c ρa : ℝ} (hc : 0 < c) (hρa : 0 < ρa)
    (hIb : ∀ q ∈ A, ∀ y ∈ ball (0 : MPt) ρa, AnalyticAt ℂ I (q, y))
    (hEb : ∀ q ∈ A, ∀ y ∈ ball (0 : MPt) ρa, AnalyticAt ℂ E4 (q, y))
    (hg : ∀ q ∈ A, ∀ i j, AnalyticAt ℂ (fun v : Q × MPt => gf v.1 v.2 i j) (q, 0))
    (hI0 : ∀ q ∈ A, I (q, 0) = 0) (hE0 : ∀ q ∈ A, E4 (q, 0) = 0)
    (hdI : ∀ q ∈ A, HasFDerivAt (fun x => I (q, x)) (ContinuousLinearMap.id ℂ MPt) 0)
    (hdE : ∀ q ∈ A, HasFDerivAt (fun x => E4 (q, x)) (ContinuousLinearMap.id ℂ MPt) 0)
    (hg0 : ∀ q ∈ A, gf q 0 = FixedTangent.metric) :
    ∃ (A₆ : Set Q) (S : Set (Q × MPt)) (r₆ : ℝ), IsOpen A₆ ∧ C ⊆ A₆ ∧ A₆ ⊆ A ∧ 0 < r₆ ∧
      IsOpen S ∧ A₆ ×ˢ ball (0 : MPt) r₆ ⊆ S ∧
      AnalyticOnNhd ℂ (fun w => b4b2_trace I gf w) S ∧
      (∀ w ∈ S, ‖b4b2_trace I gf w / 4 - 1‖ < 1 / 2) ∧
      (∀ w ∈ S, b4b2_pullDet I gf w ≠ 0) ∧
      (∀ w ∈ S, w.2 = 0 → b4b2_trace I gf w = 4) ∧
      (∀ q ∈ A₆, ∀ y ∈ ball (0 : MPt) r₆, ‖I (q, y)‖ < c ∧ ‖E4 (q, y)‖ ≤ 2 * ‖y‖) ∧
      ∀ q ∈ A₆, ∀ y : MPt, ‖y‖ < r₆ →
        ‖E4 (q, y) - y‖ ≤ ‖y‖ ^ 2 / r₆ ∧ ‖I (q, y) - y‖ ≤ ‖y‖ ^ 2 / r₆ ∧
        ‖b4b2_trace I gf (q, y) / 4 - 1‖ ≤ ‖y‖ / r₆ := by
  have hpm : ∀ q ∈ A, ActualNonlinearMetricPullback.pullback (fun x => I (q, x)) (gf q) 0 =
      FixedTangent.metric := fun q hq =>
    b4b2_pullback_mark (fun x => I (q, x)) (gf q) (hI0 q hq) (hdI q hq) (hg0 q hq)
  have hT4 : ∀ q ∈ A, b4b2_trace I gf (q, 0) = 4 := fun q hq => by
    dsimp only [b4b2_trace]; rw [hpm q hq, b4b2_metric_inv, b4b2_metric_trace]
  have hD0 : ∀ q ∈ A, b4b2_pullDet I gf (q, 0) ≠ 0 := fun q hq => by
    dsimp only [b4b2_pullDet]; rw [hpm q hq]; exact b4b2_metric_det
  have hgq : ∀ q ∈ A, ∀ i j, AnalyticAt ℂ (fun v : Q × MPt => gf v.1 v.2 i j)
      (((q, 0) : Q × MPt).1, I (q, 0)) := fun q hq i j => by rw [hI0 q hq]; exact hg q hq i j
  have hcen : ∀ q ∈ A, ((q, 0) : Q × MPt) ∈ b4b2_good I E4 gf A c := by
    intro q hq
    have hI0a := hIb q hq 0 (mem_ball_self hρa)
    have hE0a := hEb q hq 0 (mem_ball_self hρa)
    have hent := b4b2_pull_entries I gf hI0a (hgq q hq)
    have htr : AnalyticAt ℂ (fun w => b4b2_trace I gf w) (q, 0) :=
      Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
        analyticAt_const.fun_mul (AnalyticMatrixInverse.analyticAt_inverse_component
          (fun w : Q × MPt => ActualNonlinearMetricPullback.pullback (fun x => I (w.1, x)) (gf w.1) w.2)
          hent (hD0 q hq) i j)
    refine ⟨AnalyticMatrixInverse.analyticAt_det _ hent, htr, hI0a, hE0a, hq, hD0 q hq,
      by rw [hT4 q hq, sub_self, norm_zero]; norm_num, by rw [hI0 q hq, norm_zero]; exact hc, ?_⟩
    show ‖(fderiv ℂ E4 (q, 0)).comp (ContinuousLinearMap.inr ℂ Q MPt) - ContinuousLinearMap.id ℂ MPt‖ < 1
    rw [← (b4b2_partialV E4 q 0 hE0a.differentiableAt).fderiv, (hdE q hq).fderiv, sub_self, norm_zero]
    norm_num
  have hO := b4b2_good_isOpen I E4 gf hA c
  obtain ⟨u, v, hu, hv, hCu, h0v, huv⟩ := generalized_tube_lemma hC (isCompact_singleton (x := (0 : MPt))) hO
    (by rintro ⟨q, y⟩ ⟨hq, hy⟩; have : y = 0 := hy; subst this; exact hcen q (hCA hq))
  obtain ⟨r₆₀, hr₆₀, hball⟩ := Metric.isOpen_iff.mp hv 0 (h0v (mem_singleton 0))
  let A₆₀ := u ∩ A
  have hA₆₀ : IsOpen A₆₀ := hu.inter hA
  have hCA₆₀ : C ⊆ A₆₀ := fun q hq => ⟨hCu hq, hCA hq⟩
  obtain ⟨δa, hδa, hKc⟩ := hC.exists_isCompact_cthickening
  obtain ⟨δb, hδb, hKA⟩ := hC.exists_cthickening_subset_open hA₆₀ hCA₆₀
  have hδ : 0 < min δa δb := lt_min hδa hδb
  have hK : IsCompact (cthickening (min δa δb) C) :=
    hKc.of_isClosed_subset isClosed_cthickening (cthickening_mono (min_le_left _ _) C)
  have hKA' : cthickening (min δa δb) C ⊆ A₆₀ :=
    (cthickening_mono (min_le_right _ _) C).trans hKA
  have hρ2 : 0 < min ρa r₆₀ / 2 := half_pos (lt_min hρa hr₆₀)
  have hcl : ∀ y ∈ closedBall (0 : MPt) (min ρa r₆₀ / 2), y ∈ ball (0 : MPt) (min ρa r₆₀) :=
    fun y hy => mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy).trans_lt (half_lt_self (lt_min hρa hr₆₀)))
  have hdevA : ∀ (F : Q × MPt → MPt) {w : Q × MPt}, AnalyticAt ℂ F w → AnalyticAt ℂ (b4b2_dev F) w :=
    fun F {w} hF => (((b4b2_pre Q).analyticAt _).comp (f := fderiv ℂ F) hF.fderiv).fun_sub analyticAt_const
  obtain ⟨B₁, hB₁, hb₁⟩ := b4b2_linBound hK (b4b2_dev E4) hρ2.le
    (fun q hq y hy => hdevA E4 (hEb q (hKA' hq).2 y (ball_subset_ball (min_le_left _ _) (hcl y hy))))
    (fun q hq => by
      show (fderiv ℂ E4 (q, 0)).comp (ContinuousLinearMap.inr ℂ Q MPt) - ContinuousLinearMap.id ℂ MPt = 0
      rw [← (b4b2_partialV E4 q 0 (hEb q (hKA' hq).2 0 (mem_ball_self hρa)).differentiableAt).fderiv,
        (hdE q (hKA' hq).2).fderiv, sub_self])
  obtain ⟨B₂, hB₂, hb₂⟩ := b4b2_linBound hK (b4b2_dev I) hρ2.le
    (fun q hq y hy => hdevA I (hIb q (hKA' hq).2 y (ball_subset_ball (min_le_left _ _) (hcl y hy))))
    (fun q hq => by
      show (fderiv ℂ I (q, 0)).comp (ContinuousLinearMap.inr ℂ Q MPt) - ContinuousLinearMap.id ℂ MPt = 0
      rw [← (b4b2_partialV I q 0 (hIb q (hKA' hq).2 0 (mem_ball_self hρa)).differentiableAt).fderiv,
        (hdI q (hKA' hq).2).fderiv, sub_self])
  obtain ⟨B₃, hB₃, hb₃⟩ := b4b2_linBound hK (fun w => b4b2_trace I gf w - 4) hρ2.le
    (fun q hq y hy =>
      ((huv ⟨(hKA' hq).1, hball (ball_subset_ball (min_le_right _ _) (hcl y hy))⟩).2.1).fun_sub
        analyticAt_const)
    (fun q hq => by show b4b2_trace I gf (q, 0) - 4 = 0; rw [hT4 q (hKA' hq).2, sub_self])
  have hBs : 0 < B₁ + B₂ + B₃ + 1 := by linarith
  let r₆ := min r₆₀ (min (min ρa r₆₀ / 2) (1 / (B₁ + B₂ + B₃ + 1)))
  have hr₆ : 0 < r₆ := lt_min hr₆₀ (lt_min hρ2 (one_div_pos.mpr hBs))
  refine ⟨A₆₀ ∩ thickening (min δa δb) C, b4b2_good I E4 gf A c, r₆,
    hA₆₀.inter isOpen_thickening, fun q hq => ⟨hCA₆₀ hq, self_subset_thickening hδ C hq⟩,
    fun q hq => hq.1.2, hr₆, hO,
    fun w hw => huv ⟨hw.1.1.1, hball (ball_subset_ball (min_le_left _ _) hw.2)⟩,
    fun w hw => hw.2.1, ?_, fun w hw => hw.2.2.2.2.2.1, ?_, ?_, ?_⟩
  · intro w hw
    have e : b4b2_trace I gf w / 4 - 1 = (b4b2_trace I gf w - 4) / 4 := by ring
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [e, norm_div, h4]; linarith [hw.2.2.2.2.2.2.1]
  · rintro ⟨q, y⟩ hw hy; subst hy; exact hT4 q hw.2.2.2.2.1
  · intro q hq y hy
    have hmem : ∀ x ∈ ball (0 : MPt) r₆₀, (q, x) ∈ b4b2_good I E4 gf A c :=
      fun x hx => huv ⟨hq.1.1, hball hx⟩
    refine ⟨(hmem y (ball_subset_ball (min_le_left _ _) hy)).2.2.2.2.2.2.2.1, ?_⟩
    have hmv := (convex_ball (0 : MPt) r₆₀).norm_image_sub_le_of_norm_hasFDerivWithin_le'
      (fun x hx => (b4b2_partialV E4 q x (hmem x hx).2.2.2.1.differentiableAt).hasFDerivWithinAt)
      (fun x hx => le_of_lt (hmem x hx).2.2.2.2.2.2.2.2)
      (mem_ball_self hr₆₀) (ball_subset_ball (min_le_left _ _) hy)
    rw [hE0 q hq.1.2, sub_zero, sub_zero, ContinuousLinearMap.id_apply, one_mul] at hmv
    have htri := norm_sub_norm_le (E4 (q, y)) y
    linarith
  · intro q hq y hy
    have hqK : q ∈ cthickening (min δa δb) C := thickening_subset_cthickening _ C hq.2
    have hqA : q ∈ A := hq.1.2
    have hyρ : ‖y‖ ≤ min ρa r₆₀ / 2 := (hy.trans_le ((min_le_right _ _).trans (min_le_left _ _))).le
    have hr6le : r₆ ≤ 1 / (B₁ + B₂ + B₃ + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have hinv : B₁ + B₂ + B₃ + 1 ≤ 1 / r₆ := (le_one_div hBs hr₆).mpr hr6le
    have key : ∀ (B s : ℝ), 0 ≤ s → B ≤ B₁ + B₂ + B₃ + 1 → B * s ≤ s / r₆ := fun B s hs hB => by
      calc B * s ≤ (B₁ + B₂ + B₃ + 1) * s := mul_le_mul_of_nonneg_right hB hs
        _ ≤ (1 / r₆) * s := mul_le_mul_of_nonneg_right hinv hs
        _ = s / r₆ := by ring
    have hE := b4b2_meanQuad E4 q hB₁
      (fun x hx => (hEb q hqA x (ball_subset_ball (min_le_left _ _) (hcl x hx))).differentiableAt)
      (hE0 q hqA) (fun x hx => hb₁ q hqK x hx) y hyρ
    have hI := b4b2_meanQuad I q hB₂
      (fun x hx => (hIb q hqA x (ball_subset_ball (min_le_left _ _) (hcl x hx))).differentiableAt)
      (hI0 q hqA) (fun x hx => hb₂ q hqK x hx) y hyρ
    have ht := hb₃ q hqK y hyρ
    have hsq : 0 ≤ ‖y‖ ^ 2 := by positivity
    refine ⟨hE.trans (key B₁ _ hsq (by linarith)), hI.trans (key B₂ _ hsq (by linarith)), ?_⟩
    have e : b4b2_trace I gf (q, y) / 4 - 1 = (b4b2_trace I gf (q, y) - 4) / 4 := by ring
    have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
    rw [e, norm_div, h4]
    have h3 := key B₃ ‖y‖ (norm_nonneg y) (by linarith)
    linarith [norm_nonneg (b4b2_trace I gf (q, y) - 4)]

/-! ### Physical model overlap, central sky, and normalized-ray amplitude core -/

private def b4b2_rechartHitAngle (a b : Bool) (s : ℂ) : ℂ := if a = b then s else s⁻¹

private def b4b2_rechartHitDirection (c d : Bool × Bool) (w : P9Pt) : ℂ × ℂ :=
  (b4b2_rechartHitAngle c.1 d.1 (w 3), b4b2_rechartHitAngle c.2 d.2 (w 4))

private theorem b4b2_sameRechartedHitAngle (a b : Bool) (s : ℂ) (unit : a ≠ b → s ≠ 0) :
    P1Same a s b (b4b2_rechartHitAngle a b s) := by
  by_cases h : a = b
  · exact Or.inl ⟨h, by simp [b4b2_rechartHitAngle, h]⟩
  · exact Or.inr ⟨h, unit h, by simp [b4b2_rechartHitAngle, h]⟩

private theorem b4b2_compactPhysicalHitAngles (P : GenerationPresentation)
    (present : IsGenerationPresentation P) (i j : K5Chart) (z : P9Pt) :
    b4b2_rechartHitDirection (P.physicalChart i) (P.physicalChart j) (generationFlatToPhysical z) =
      (-(k5Transition i j z 2), -(k5Transition i j z 4)) := by
  rw [present.2.2.2.1 i, present.2.2.2.1 j]
  rcases i with ⟨a, b⟩; rcases j with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [b4b2_rechartHitDirection, b4b2_rechartHitAngle, generationFlatToPhysical,
      k5Transition, k5FlipPi, k5FlipKappa]

private theorem b4b2_launchModelOrigin (c : Bool × Bool) (z : P9Pt) (hz : z ∈ k5Sky) :
    hitBase c (generationFlatToPhysical z) = 0 := by
  funext t; obtain ⟨h₀, h₁, h₃⟩ := hz; simp [hitBase, generationFlatToPhysical, h₀, h₁, h₃]

private theorem b4b2_launchModelPhysicalTransition (branch : T_4_2_sky_branch)
    (glue : T_4_2_sky_glue)
    {g : MetricField} {F : Point → Matrix Index Index ℂ} {γ : Point → Point → ℂ → Point}
    {ρ R K T : ℝ} (P : GenerationPresentation) (present : IsGenerationPresentation P)
    (φ : K5Chart → K5Chart → P9Pt → P9Pt) (data : IsHitFlowData g F γ ρ R K T)
    (choice : IsHitTransition F γ T R P.physicalChart φ) (D : GenerationDomains)
    (hRd : D.directionRadius ≤ 5 / 4) (i j : K5Chart) (z : P9Pt)
    (hz : ModelSkyOverlap D i j z) :
    generationFlatToPhysical z ∈ hitOverlap F γ T R (P.physicalChart i) (P.physicalChart j) ∧
      φ i j (generationFlatToPhysical z) = generationFlatToPhysical (k5Transition i j z) := by
  let w := generationFlatToPhysical z
  let v := generationFlatToPhysical (k5Transition i j z)
  let e := P.physicalChart
  obtain ⟨⟨flat, h₂, h₄⟩, over, ⟨flat', k₂, k₄⟩⟩ := hz
  have x0 : hitBase (e i) w = 0 := b4b2_launchModelOrigin (e i) z flat
  have y0 : hitBase (e j) v = 0 := b4b2_launchModelOrigin (e j) (k5Transition i j z) flat'
  have hr : ‖hitBase (e i) w‖ < R := by rw [x0, norm_zero]; exact data.1
  have hx : ‖hitBase (e i) w‖ < R / 5 := by rw [x0, norm_zero]; exact div_pos data.1 (by norm_num)
  have ht : 0 < T := by linarith [data.1, data.2.1]
  have hw3 : ‖w 3‖ < 5 / 4 := by simpa [w, generationFlatToPhysical] using h₂.trans_le hRd
  have hw4 : ‖w 4‖ < 5 / 4 := by simpa [w, generationFlatToPhysical] using h₄.trans_le hRd
  have hv3 : ‖v 3‖ < 5 / 4 := by simpa [v, generationFlatToPhysical] using k₂.trans_le hRd
  have hv4 : ‖v 4‖ < 5 / 4 := by simpa [v, generationFlatToPhysical] using k₄.trans_le hRd
  have bound := data.2.2.2.2.2.2.2.1 (e i) _ (hitDir w) hr (by change ‖w 3‖ < 2; linarith) (by change ‖w 4‖ < 2; linarith)
  have init := data.2.2.2.2.2.2.1.2 _ _ hr bound
  have src := ((branch g F γ ρ R K T R T data data.1 le_rfl data.2.1 le_rfl).1
    _ _ (hitDir w) hx hw3 hw4).2 w 1 0
    ⟨⟨hr, by linarith, by linarith⟩, one_ne_zero, by simpa using ht, init.1,
      by simpa only [one_smul, canonDir] using init.2.1⟩
  have u3 : (e i).1 ≠ (e j).1 → w 3 ≠ 0 := fun ne => by
    have : z 2 ≠ 0 := over.2 fun eq => ne (by rw [present.2.2.2.1 i, present.2.2.2.1 j]; exact congrArg Bool.not eq)
    simpa [w, generationFlatToPhysical] using this
  have u4 : (e i).2 ≠ (e j).2 → w 4 ≠ 0 := fun ne => by
    have : z 4 ≠ 0 := over.1 fun eq => ne (by rw [present.2.2.2.1 i, present.2.2.2.1 j]; exact congrArg Bool.not eq)
    simpa [w, generationFlatToPhysical] using this
  have ang : b4b2_rechartHitDirection (e i) (e j) w = hitDir v := by
    simpa [hitDir, v, w, e, generationFlatToPhysical] using b4b2_compactPhysicalHitAngles P present i j z
  have eqang : P1P1Same (e i).1 (e i).2 (hitDir w) (e j).1 (e j).2 (hitDir v) := by
    rw [← ang]
    exact ⟨b4b2_sameRechartedHitAngle _ _ _ u3, b4b2_sameRechartedHitAngle _ _ _ u4⟩
  have both := glue g F γ ρ R K T R T K5Chart e φ data data.1 le_rfl data.2.1 le_rfl choice
    _ _ _ _ _ hx hw3 hw4 hv3 hv4 eqang
  have both' : w ∈ hitOverlap F γ T R (e i) (e j) ∧
      φ i j w = (skyBranch F γ T R (hitBase (e i) w) (e j) (hitDir v)).1 := by
    simpa only [AtlasSame, Equiv.symm_apply_apply, ← src.1] using both
  have xeq : hitBase (e i) w = hitBase (e j) v := x0.trans y0.symm
  have hr' : ‖hitBase (e j) v‖ < R := by rw [y0, norm_zero]; exact data.1
  have hx' : ‖hitBase (e j) v‖ < R / 5 := by rw [y0, norm_zero]; exact div_pos data.1 (by norm_num)
  have bound' := data.2.2.2.2.2.2.2.1 (e j) _ (hitDir v) hr' (by change ‖v 3‖ < 2; linarith) (by change ‖v 4‖ < 2; linarith)
  have init' := data.2.2.2.2.2.2.1.2 _ _ hr' bound'
  have uniq := ((branch g F γ ρ R K T R T data data.1 le_rfl data.2.1 le_rfl).1
    _ _ (hitDir v) hx' hv3 hv4).2 v 1 0
    ⟨⟨hr', by linarith, by linarith⟩, one_ne_zero, by simpa using ht, init'.1,
      by simpa only [one_smul, canonDir] using init'.2.1⟩
  exact ⟨both'.1, by rw [both'.2, xeq, ← uniq.1]⟩

private theorem b4b2_normalBound (a : Bool) (ζ : ℂ) : ‖(p1Normal a ζ).2‖ ≤ 1 := by
  unfold p1Normal
  split_ifs with h
  · exact h
  · rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (not_le.mp h))

private theorem b4b2_centralBaseZero (c : Bool × Bool) (z : ℂ × ℂ) :
    hitBase c ![0, 0, 0, z.1, z.2] = 0 := by
  funext j; unfold hitBase; split_ifs <;> rfl

private theorem b4b2_centralSkyBranchValue (branch : T_4_2_sky_branch)
    (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ R K T : ℝ) (data : IsHitFlowData g F γ ρ R K T) (c : Bool × Bool) (q : ℂ × ℂ)
    (hq₁ : ‖q.1‖ < 5 / 4) (hq₂ : ‖q.2‖ < 5 / 4) :
    skyBranch F γ T R 0 c q = (![0, 0, 0, q.1, q.2], 1, 0) := by
  have hzero : ‖(0 : Point)‖ < R := by simpa using data.1
  have hT : 0 < T := by linarith [data.1, data.2.1]
  let w : Fin 5 → ℂ := ![0, 0, 0, q.1, q.2]
  let k := (F 0).mulVec (nullDir c q)
  have hbase : hitBase c w = 0 := b4b2_centralBaseZero c q
  have hk : ‖k‖ < K := data.2.2.2.2.2.2.2.1 c 0 q hzero (by linarith) (by linarith)
  have hc : canonDir F c w = k := by simp [canonDir, hbase, hitDir, w, k]
  obtain ⟨hΓ0, hΓt, _⟩ := data.2.2.2.2.2.2.1.2 0 k hzero hk
  have hh : skyHits F γ T R 0 c q w 1 0 :=
    ⟨⟨by simpa [hbase] using data.1, by change ‖q.1‖ < 2; linarith, by change ‖q.2‖ < 2; linarith⟩,
      one_ne_zero, by simpa using hT, hΓ0.trans hbase.symm, by simpa [hc] using hΓt⟩
  obtain ⟨e₁, e₂, e₃⟩ := ((branch g F γ ρ R K T R T data data.1 le_rfl data.2.1 le_rfl).1
    0 c q (by simp; linarith [data.1]) hq₁ hq₂).2 w 1 0 hh
  exact Prod.ext e₁.symm (Prod.ext e₂.symm e₃.symm)

private theorem b4b2_centralDirectionNormalization (a b : Bool) (u : ℂ × ℂ) :
    nullDir (a, b) u = skyMult u • nullDir (skyChart a b u) (skyCoord a b u) := by
  have hsp : ∀ (c : Bool) (z : ℂ) (p : SpinIndex),
      p1Spinor c z p = (if ‖z‖ ≤ 1 then 1 else z) * p1Spinor (p1Normal c z).1 (p1Normal c z).2 p := by
    intro c z p; unfold p1Normal; by_cases h : ‖z‖ ≤ 1
    · simp [h]
    · have hn : z ≠ 0 := fun hz => h (by simp [hz])
      simp only [h, ↓reduceIte]; cases c <;> fin_cases p <;> simp [p1Spinor, p1Hat, hn]
  funext p
  simp only [nullDir, Pi.smul_apply, smul_eq_mul, skyMult, skyChart, skyCoord]
  rw [hsp a u.1 p.1, hsp b u.2 p.2]; ring

private theorem b4b2_skyMult_ne_zero (u : ℂ × ℂ) : skyMult u ≠ 0 := by
  unfold skyMult; apply mul_ne_zero <;> split_ifs with h
  · exact one_ne_zero
  · exact fun hz => h (by simp [hz])
  · exact one_ne_zero
  · exact fun hz => h (by simp [hz])

private theorem b4b2_centralPhysicalCoords (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates)
    (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ R K T : ℝ) (data : IsHitFlowData g F γ ρ R K T) (e : K5Chart ≃ Bool × Bool)
    (φ : K5Chart → K5Chart → P9Pt → P9Pt) (transitions : IsHitTransition F γ T R e φ)
    (d : K5Chart) (u : ℂ × ℂ) (hu₁ : ‖u.1‖ < 2) (hu₂ : ‖u.2‖ < 2) :
    AtlasInChart (fun i l => hitOverlap F γ T R (e i) (e l))
      (skyFamily F γ T R e 0 (e d).1 (e d).2 u) d ∧
      atlasCoord φ (skyFamily F γ T R e 0 (e d).1 (e d).2 u) d = ![0, 0, 0, u.1, u.2] := by
  let a := (e d).1; let b := (e d).2
  let c := skyChart a b u; let qc := skyCoord a b u; let i := e.symm c
  have hq₁ : ‖qc.1‖ ≤ 1 := b4b2_normalBound a u.1
  have hq₂ : ‖qc.2‖ ≤ 1 := b4b2_normalBound b u.2
  have old : skyFamily F γ T R e 0 a b u = (i, ![0, 0, 0, qc.1, qc.2]) := by
    unfold skyFamily
    rw [b4b2_centralSkyBranchValue branch g F γ ρ R K T data c qc
      (hq₁.trans_lt (by norm_num)) (hq₂.trans_lt (by norm_num))]
  let w : P9Pt := ![0, 0, 0, qc.1, qc.2]
  let w' : P9Pt := ![0, 0, 0, u.1, u.2]
  have hT : 0 < T := by linarith [data.1, data.2.1]
  have hzero : ‖(0 : Point)‖ < R := by simpa using data.1
  have hbase : hitBase c w = 0 := b4b2_centralBaseZero c qc
  have hbase' : hitBase (e d) w' = 0 := b4b2_centralBaseZero (e d) u
  have hk : ‖(F 0).mulVec (nullDir c qc)‖ < K :=
    data.2.2.2.2.2.2.2.1 c 0 qc hzero (by linarith) (by linarith)
  have hc : canonDir F c w = (F 0).mulVec (nullDir c qc) := by simp [canonDir, hbase, hitDir, w]
  obtain ⟨hΓ0, hΓt, _⟩ := data.2.2.2.2.2.2.1.2 0 _ hzero hk
  have htarget : canonDir F (e d) w' = skyMult u • (F 0).mulVec (nullDir c qc) := by
    change (F (hitBase (e d) w')).mulVec (nullDir (e d) u) = _
    rw [hbase', data.2.2.2.2.2.1.1, Matrix.one_mulVec, Matrix.one_mulVec]
    exact b4b2_centralDirectionNormalization a b u
  have inside : w ∈ hitOverlap F γ T R (e i) (e d) := by
    rw [e.apply_symm_apply]
    refine ⟨⟨by simpa [hbase] using data.1, by change ‖qc.1‖ < 2; linarith,
      by change ‖qc.2‖ < 2; linarith⟩, w', ⟨by simpa [hbase'] using data.1, hu₁, hu₂⟩,
      (skyMult u)⁻¹, 0, by simpa using hT, by rw [hbase, hc, hbase']; exact hΓ0, ?_⟩
    rw [hbase, hc, hΓt, htarget, smul_smul, inv_mul_cancel₀ (b4b2_skyMult_ne_zero u), one_smul]
  refine ⟨by rw [old]; exact inside, ?_⟩
  rw [old]; change φ i d w = w'
  obtain ⟨hwTarget, s, τ, hit, _⟩ := transitions i d w inside
  have hei : e i = c := e.apply_symm_apply c
  have hx : hitBase (e i) w = 0 := by rw [hei]; exact hbase
  have hE := est g F γ ρ R K T data
  have hk' : ‖canonDir F (e i) w‖ < K := (hE.1 (e i) w inside.1.1 inside.1.2.1 inside.1.2.2).2.2
  obtain ⟨_, _, _, hp⟩ := hE.2.2 R T le_rfl le_rfl (e i) (e d) w (φ i d w) s τ inside.1 hwTarget hit
  obtain ⟨start, speed, _⟩ := data.2.2.2.2.2.2.1.2 (hitBase (e i) w) (canonDir F (e i) w) inside.1.1 hk'
  let p : Index := (p1Hat (e d).1, p1Hat (e d).2)
  have τzero : τ = 0 := data.2.2.2.2.2.2.2.2.2.2.2.2 p (hitBase (e i) w) (canonDir F (e i) w)
    inside.1.1 hk' (lt_trans (by norm_num : (1 : ℝ) / 50 < 1 / 8) hp) τ 0 hit.1 (by simpa using hT)
    (by rw [hit.2.1, start, hx]; simp [p, hitBase])
  have atMark : hitBase (e d) (φ i d w) = 0 := by rw [← hit.2.1, τzero, start, hx]
  have hvel := hit.2.2; rw [τzero, speed] at hvel
  have sourceDir : canonDir F (e i) w = nullDir c qc := by
    change (F (hitBase (e i) w)).mulVec (nullDir (e i) (hitDir w)) = _
    rw [hx, data.2.2.2.2.2.1.1, Matrix.one_mulVec, hei]; rfl
  have targetDir : canonDir F (e d) (φ i d w) = nullDir (e d) (hitDir (φ i d w)) := by
    unfold canonDir; rw [atMark, data.2.2.2.2.2.1.1, Matrix.one_mulVec]
  rw [sourceDir, targetDir] at hvel
  have hup : nullDir (e d) u = (skyMult u * s) • nullDir (e d) (hitDir (φ i d w)) := by
    change nullDir (a, b) u = _
    rw [b4b2_centralDirectionNormalization a b u, ← show c = skyChart a b u from rfl,
      ← show qc = skyCoord a b u from rfl, hvel, smul_smul]
  have hunit : skyMult u * s = 1 := by
    have he := congrFun hup p
    simpa [p, nullDir, p1Spinor, Pi.smul_apply, smul_eq_mul] using he.symm
  rw [hunit, one_smul] at hup
  have hoth : ∀ x : Bool, p1Other x ≠ p1Hat x := fun x => by cases x <;> decide
  have h012 : (φ i d w) 0 = 0 ∧ (φ i d w) 1 = 0 ∧ (φ i d w) 2 = 0 := by
    have h0 := congrFun atMark (p1Other (e d).1, p1Hat (e d).2)
    have h1 := congrFun atMark (p1Hat (e d).1, p1Other (e d).2)
    have h2 := congrFun atMark (p1Other (e d).1, p1Other (e d).2)
    rcases hed : e d with ⟨x1, x2⟩
    rw [hed] at h0 h1 h2
    cases x1 <;> cases x2 <;> simp [hitBase, p1Hat, p1Other] at h0 h1 h2 <;> exact ⟨h0, h1, h2⟩
  have h3 : (φ i d w) 3 = u.1 := by
    simpa [nullDir, p1Spinor, hoth, hitDir] using (congrFun hup (p1Other (e d).1, p1Hat (e d).2)).symm
  have h4 : (φ i d w) 4 = u.2 := by
    simpa [nullDir, p1Spinor, hoth, hitDir] using (congrFun hup (p1Hat (e d).1, p1Other (e d).2)).symm
  funext j; fin_cases j <;> simp [w', h012.1, h012.2.1, h012.2.2, h3, h4]

private theorem b4b2_centralSkyClause (atlasSame : T_6_2_moser_overlap_atlas_same)
    (branch : T_4_2_sky_branch) (est : T_4_2_hit_estimates)
    {P : GenerationPresentation} (present : IsGenerationPresentation P)
    (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ R K T : ℝ) (data : IsHitFlowData g F γ ρ R K T)
    (transitions : IsHitTransition F γ T R P.physicalChart (hitTransition F γ T R P.physicalChart))
    (D : GenerationDomains) (hRd : D.directionRadius ≤ 2) (hone : 1 < D.directionRadius)
    (Y : StoredRayTuple ℂ) (left : AN49MoserLeftOnCharts Y D.chart)
    (hE : storedEval Y true 0 = 0)
    (hflat : ∀ i (z : P9Pt), z ∈ k5Sky → ‖z 2‖ < D.directionRadius → ‖z 4‖ < D.directionRadius →
      z ∈ D.chart i ∧ storedMoser Y i false z = generationFlatToPhysical z) :
    AN49CentralSkyClause D Y D.chart
      (fun i l => hitOverlap F γ T R (P.physicalChart i) (P.physicalChart l))
      (hitTransition F γ T R P.physicalChart) (skyFamily F γ T R P.physicalChart) := by
  intro i q hq
  have hl : P.physicalChart i = (!i.2, !i.1) := present.2.2.2.1 i
  have hq0 : ‖q 0‖ < D.directionRadius := (norm_le_pi_norm q 0).trans_lt hq
  have hq1 : ‖q 1‖ < D.directionRadius := (norm_le_pi_norm q 1).trans_lt hq
  have hu₁ : ‖(-q 0, -q 1).1‖ < 2 := by change ‖-q 0‖ < 2; rw [norm_neg]; linarith
  have hu₂ : ‖(-q 0, -q 1).2‖ < 2 := by change ‖-q 1‖ < 2; rw [norm_neg]; linarith
  obtain ⟨inside, coords⟩ := b4b2_centralPhysicalCoords branch est g F γ ρ R K T data
    P.physicalChart (hitTransition F γ T R P.physicalChart) transitions i (-q 0, -q 1) hu₁ hu₂
  rw [hl] at inside coords
  let old := skyFamily F γ T R P.physicalChart 0 (!i.2) (!i.1) (-q 0, -q 1)
  let qc := skyCoord (!i.2) (!i.1) (-q 0, -q 1)
  have hc₁ : ‖qc.1‖ ≤ 1 := b4b2_normalBound (!i.2) (-q 0)
  have hc₂ : ‖qc.2‖ ≤ 1 := b4b2_normalBound (!i.1) (-q 1)
  have hs2 : old.2 = ![0, 0, 0, qc.1, qc.2] := by
    change (skyBranch F γ T R 0 (skyChart (!i.2) (!i.1) (-q 0, -q 1)) qc).1 = _
    rw [b4b2_centralSkyBranchValue branch g F γ ρ R K T data _ qc
      (hc₁.trans_lt (by norm_num)) (hc₂.trans_lt (by norm_num))]
  let v : P9Pt := ![0, 0, -qc.1, 0, -qc.2]
  obtain ⟨hvV, hvM⟩ := hflat old.1 v ⟨rfl, rfl, rfl⟩
    (by change ‖-qc.1‖ < _; rw [norm_neg]; linarith)
    (by change ‖-qc.2‖ < _; rw [norm_neg]; linarith)
  have hvEq : storedMoser Y old.1 false v = old.2 := by
    rw [hvM, hs2]; funext j; fin_cases j <;> simp [v, generationFlatToPhysical]
  let z : P9Pt := ![0, 0, q 0, 0, q 1]
  obtain ⟨hzV, hzM⟩ := hflat i z ⟨rfl, rfl, rfl⟩ hq0 hq1
  have hzEq : atlasCoord (hitTransition F γ T R P.physicalChart) old i = storedMoser Y i false z := by
    rw [hzM]; refine coords.trans ?_; funext j; fin_cases j <;> simp [z, generationFlatToPhysical]
  have e1 : storedMoser Y old.1 true old.2 = v := by rw [← hvEq]; exact left old.1 v hvV
  have e2 : storedMoser Y i true (atlasCoord (hitTransition F γ T R P.physicalChart) old i) = z := by
    rw [hzEq]; exact left i z hzV
  have same := (atlasSame K5Chart D.chart
    (fun i l => hitOverlap F γ T R (P.physicalChart i) (P.physicalChart l))
    (hitTransition F γ T R P.physicalChart) (fun l => storedMoser Y l false)
    (fun l => storedMoser Y l true) left (old.1, v) (i, z) hvV hzV).2
    ⟨by change storedMoser Y old.1 false v ∈ _; rw [hvEq]; exact inside,
     by change hitTransition F γ T R P.physicalChart old.1 i (storedMoser Y old.1 false v) = storedMoser Y i false z;
        rw [hvEq, ← hzEq]; rfl⟩
  have hsky : launchPulledSky Y (skyFamily F γ T R P.physicalChart) 0 i.2 i.1 (q 0, q 1) =
      (old.1, v) := by simp only [launchPulledSky, hE, ← e1]; rfl
  rw [hsky]; exact same

private theorem b4b2_mixSky_of_mem {ι : Type} {r : ℝ}
    {Qin Qout : MPt → Bool → Bool → ℂ × ℂ → ι × (Fin 5 → ℂ)} {x : MPt}
    (h : x ∈ Metric.ball (0 : MPt) r) (a b : Bool) (u : ℂ × ℂ) :
    an49MixSky r Qin Qout x a b u = Qin x a b u := by
  unfold an49MixSky; split_ifs; rfl

private theorem b4b2_pointwise_bundle
    (hitAtlas : T_4_2_hit_atlas_core)
    (est : T_4_2_hit_estimates) (branch : T_4_2_sky_branch) (glue : T_4_2_sky_glue)
    (conjObj : T_6_2_an19_conj_ray_object) (atlasSame : T_6_2_moser_overlap_atlas_same)
    {k : ℕ} {P : GenerationPresentation} (present : IsGenerationPresentation P)
    {a : GenerationInput k} {g_off : GenerationParam k → ℂ → MetricField}
    {F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ}
    {γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point}
    {A_tr : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {ρ₀ R_hit T_hit nR dR δ Rd r rg aff δ₁ R₁ η m : ℝ}
    (hnR : 0 < nR) (hδ : 0 < δ) (hRd1 : 1 < Rd) (hRddR : Rd ≤ dR)
    (hRd54 : Rd ≤ 5 / 4) (hr : 0 < r)
    {p : GenerationParam k} {ε : ℂ}
    (hflow : IsHitFlowData (g_off p ε) (fun x => F_hit ((p, ε), x))
      (fun x v t => γ_hit ((p, ε), x, v, t)) ρ₀ R_hit 5 T_hit)
    (htrans : IsHitTransition (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
      T_hit R_hit P.physicalChart
      (hitTransition (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
        T_hit R_hit P.physicalChart))
    {Y : StoredRayTuple ℂ}
    (hY_left : ∀ i, ∀ z ∈ k5Tube δ Rd, storedMoser Y i true (storedMoser Y i false z) = z)
    (hY_phys : ∀ i, ∀ z ∈ k5Tube δ Rd, storedMoser Y i false z ∈ launchPhysicalTube δ₁ R₁)
    (hinto : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R_hit c)
    (hY_MfwdA : ∀ i, ∀ z ∈ k5Tube δ Rd, AnalyticAt ℂ (storedMoser Y i false) z)
    (hY_MinvA : ∀ i, ∀ z ∈ k5Tube δ Rd,
      AnalyticAt ℂ (storedMoser Y i true) (storedMoser Y i false z))
    (hY_flat : ∀ i, ∀ z ∈ k5Tube nR dR ∩ k5Sky,
      storedMoser Y i false z = generationFlatToPhysical z ∧
      fderiv ℂ (storedMoser Y i false) z = fderiv ℂ generationFlatToPhysical z)
    (hPresMoser : IsPrescribedMoser P
      (hilbertForm (g_off p ε) (fun x => F_hit ((p, ε), x)) P.physicalChart)
      (an11Domains δ Rd r rg aff δ₁ R₁ η m) Y)
    (hEv : AN12EvaluationBlock (an11Domains δ Rd r rg aff δ₁ R₁ η m) Y)
    (hGr : AN49GraphClause P (an11Domains δ Rd r rg aff δ₁ R₁ η m) Y
      (an11Domains δ Rd r rg aff δ₁ R₁ η m).chart
      (fun i j => hitOverlap (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
        T_hit R_hit (P.physicalChart i) (P.physicalChart j))
      (hitTransition (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
        T_hit R_hit P.physicalChart)
      (skyFamily (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
        T_hit R_hit P.physicalChart))
    (hRest : ∀ x ∈ ball (0 : MPt) r, ∀ i (q : K5Dir), ‖q‖ < Rd →
      atlasCoord (hitTransition (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
        T_hit R_hit P.physicalChart)
        (launchOldPoint P Y (skyFamily (fun x => F_hit ((p, ε), x))
          (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit P.physicalChart) i x q) i ∈
        canonChart R_hit (P.physicalChart i) ∧
      (∀ s, atlasCoord (hitTransition (fun x => F_hit ((p, ε), x))
        (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit P.physicalChart)
        (launchOldPoint P Y (skyFamily (fun x => F_hit ((p, ε), x))
          (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit P.physicalChart) i x q) i ∈
        (an11Domains δ Rd r rg aff δ₁ R₁ η m).core (.moser i true s)) ∧
      (storedEval Y true x, q) ∈ (an11Domains δ Rd r rg aff δ₁ R₁ η m).core (.graphBeforeEvaluation i) ∧
      Y (.graph i) (x, q) = Y (.graphBeforeEvaluation i) (storedEval Y true x, q) ∧
      ∃ u ∈ (an11Domains δ Rd r rg aff δ₁ R₁ η m).chart i, storedMoser Y i false u =
        atlasCoord (hitTransition (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
          T_hit R_hit P.physicalChart)
          (launchOldPoint P Y (skyFamily (fun x => F_hit ((p, ε), x))
            (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit P.physicalChart) i x q) i)
    (hSkyB : ∀ y ∈ ball (0 : MPt) r, ∀ (c : Bool × Bool) (u : ℂ × ℂ), ‖u.1‖ ≤ 1 → ‖u.2‖ ≤ 1 →
      ∃ v ∈ k5Tube δ Rd, storedMoser Y (P.physicalChart.symm c) false v =
        (skyBranch (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
          T_hit R_hit (storedEval Y true y) c u).1)
    (hOv : ∀ i j, launchConjugateOverlap Y (an11Domains δ Rd r rg aff δ₁ R₁ η m).chart
      (fun i j => hitOverlap (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
        T_hit R_hit (P.physicalChart i) (P.physicalChart j))
      (hitTransition (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
        T_hit R_hit P.physicalChart) i j ⊆ launchOverlapCore δ Rd η i j)
    (hPtEq : ∀ i j z, launchConjugateTransition Y
      (hitTransition (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
        T_hit R_hit P.physicalChart) i j z = storedPoint Y i j z)
    (hMultEq : ∀ i j z, an49NormalizedMultiplier Y
      (hitTransition (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
        T_hit R_hit P.physicalChart)
      (hitContactScale (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
        T_hit P.physicalChart
        (hitTransition (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
          T_hit R_hit P.physicalChart)) i j z = Y (.multiplier i j false) z)
    (hAuxMetric : ∀ Sray : RayTuple K5Chart,
      IsLaunchChartNormalization P (an11Domains δ Rd r rg aff δ₁ R₁ η m) Y
        (generationRayTupleWithFrame P (ε * a.label p) (g_off p ε)
          (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
          (fun x v t => A_tr ((p, ε), x, v, t)) R_hit T_hit) Sray →
      IsPrescribedAuxiliaryMetric (an11Domains δ Rd r rg aff δ₁ R₁ η m) Y (g_off p ε))
    (Qout : MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
    (Gt : K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (Ht : K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
    (It Xt Tt : K5Chart → P9Pt → (Fin 6 → ℂ)) :
    let D := an11Domains δ Rd r rg aff δ₁ R₁ η m
    let physical := generationRayTupleWithFrame P (ε * a.label p) (g_off p ε)
      (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
      (fun x v t => A_tr ((p, ε), x, v, t)) R_hit T_hit
    let O₀ := fun i j => hitOverlap (fun x => F_hit ((p, ε), x))
      (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit (P.physicalChart i) (P.physicalChart j)
    let φ₀ := hitTransition (fun x => F_hit ((p, ε), x))
      (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit P.physicalChart
    let c₀ := hitContactScale (fun x => F_hit ((p, ε), x))
      (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit P.physicalChart φ₀
    let Q₀ := skyFamily (fun x => F_hit ((p, ε), x))
      (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit P.physicalChart
    let normalized : RayTuple K5Chart :=
      (D.chart, launchConjugateOverlap Y D.chart O₀ φ₀,
        launchConjugateTransition Y φ₀, fun _ z => k5AlphaCLM z,
        an49NormalizedMultiplier Y φ₀ c₀,
        an49MixSky D.pointRadius (launchPulledSky Y Q₀) Qout, Gt, Ht, It, Xt, Tt)
    IsHoloAtlas 5 D.chart (launchConjugateOverlap Y D.chart O₀ φ₀)
      (launchConjugateTransition Y φ₀) ∧
    (∀ i j, launchConjugateOverlap Y D.chart O₀ φ₀ i j ⊆ launchOverlapCore δ Rd η i j) ∧
    (∀ i j, ∀ z ∈ launchConjugateOverlap Y D.chart O₀ φ₀ i j,
      launchConjugateTransition Y φ₀ i j z = storedPoint Y i j z ∧
      an49NormalizedMultiplier Y φ₀ c₀ i j z = Y (.multiplier i j false) z) ∧
    IsPrescribedMoser P (generationRayForms physical) D Y ∧
    IsLaunchChartNormalization P D Y physical normalized ∧
    IsPrescribedAuxiliaryMetric D Y (g_off p ε) ∧
    IsActualCentralStorage D Y normalized ∧
    IsPushedForwardSkies D Y physical normalized ∧
    IsConjugateNormalizedOverlaps D Y physical normalized ∧
    CentralDirectionStorage Y := by
  intro D physical O₀ φ₀ c₀ Q₀ normalized
  have hPhysAtlas : IsHoloAtlas 5 (fun i => canonChart R_hit (P.physicalChart i)) O₀ φ₀ :=
    hitAtlas (g_off p ε) (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
      ρ₀ R_hit 5 T_hit R_hit T_hit K5Chart P.physicalChart φ₀ hflow hflow.1 le_rfl hflow.2.1 le_rfl htrans
  have hConj : AN19Conj (fun i => canonChart R_hit (P.physicalChart i)) D.chart
      (fun i => storedMoser Y i false) (fun i => storedMoser Y i true) :=
    ⟨fun _ => b4b2_launchTube_isOpen δ Rd,
     fun i z hz => hinto (P.physicalChart i) (hY_phys i z hz),
     hY_MfwdA, hY_MinvA, hY_left⟩
  have hConjAtlas : IsHoloAtlas 5 D.chart (launchConjugateOverlap Y D.chart O₀ φ₀)
      (launchConjugateTransition Y φ₀) := conjObj.1 hPhysAtlas hConj
  have hMcore : ∀ j, ∀ v ∈ D.chart j, ∀ s, storedMoser Y j false v ∈ D.core (.moser j true s) := by
    obtain ⟨_, _, hm'⟩ := hPresMoser; exact fun j v hv s => (hm' j v hv).2.2.2.2.2.1 s
  have hLaunchNorm : IsLaunchChartNormalization P D Y physical normalized := by
    unfold IsLaunchChartNormalization
    refine ⟨fun _ _ _ => rfl, ?_, ?_⟩
    · intro i j z hz
      refine ⟨hz.2.1, fun s => ?_, rfl, rfl⟩
      obtain ⟨v, hv, hMv⟩ := hz.2.2
      show φ₀ i j (storedMoser Y i false z) ∈ D.core (.moser j true s)
      rw [← hMv]; exact hMcore j v hv s
    · intro x hx
      obtain ⟨e1, e2, e3, e4⟩ := hEv.1 x hx
      refine ⟨e1, e2, e3, e4, fun i q hq => ?_⟩
      obtain ⟨g1, g2, g7⟩ := hGr x hx i q hq
      obtain ⟨g3, g4, g5, g6, -⟩ := hRest x hx i q hq
      refine ⟨g1, ?_, g3, g4, g5, g6, g7⟩
      rw [b4b2_mixSky_of_mem hx]; exact g2
  have hFlatOnD : ∀ i, ∀ z ∈ D.chart i, ModelSkyIn D z →
      storedMoser Y i false z = generationFlatToPhysical z ∧
      fderiv ℂ (storedMoser Y i false) z = fderiv ℂ generationFlatToPhysical z := by
    intro i z _ ⟨⟨z0, z1, z3⟩, z2, z4⟩
    exact hY_flat i z ⟨⟨by rw [z0, norm_zero]; exact hnR, by rw [z1, norm_zero]; exact hnR,
      by rw [z3, norm_zero]; exact hnR, z2.trans_le hRddR, z4.trans_le hRddR⟩, z0, z1, z3⟩
  have hCentral : IsActualCentralStorage D Y normalized := by
    obtain ⟨e1, e2, e3, e4⟩ := hEv.2.1
    have hCenSky := b4b2_centralSkyClause atlasSame branch est present (g_off p ε)
      (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t)) ρ₀ R_hit 5 T_hit
      hflow htrans D (by show Rd ≤ 2; linarith) hRd1 Y hY_left e2
      (fun i z hs h2 h4 => ⟨b4b2_modelSkyIn_chart hδ i z ⟨hs, h2, h4⟩,
        (hFlatOnD i z (b4b2_modelSkyIn_chart hδ i z ⟨hs, h2, h4⟩) ⟨hs, h2, h4⟩).1⟩)
    refine ⟨e1, e2, e3, e4, fun i q hq => ?_, ?_, ?_⟩
    · have h0b : (0 : MPt) ∈ ball (0 : MPt) D.pointRadius := mem_ball_self hr
      simpa only [b4b2_mixSky_of_mem h0b] using hCenSky i q hq
    · intro i z hz hm'
      obtain ⟨f1, f2⟩ := hFlatOnD i z hz hm'
      exact ⟨f1, by rw [← f1]; exact hY_left i z hz, f2, fun s => by rw [← f1]; exact hMcore i z hz s⟩
    · intro i j z hz
      have zi := b4b2_modelSkyIn_chart hδ i z hz.1
      have tj := b4b2_modelSkyIn_chart hδ j (k5Transition i j z) hz.2.2
      obtain ⟨p1, p2⟩ := b4b2_launchModelPhysicalTransition branch glue P present φ₀ hflow htrans D
        hRd54 i j z hz
      have Mz := (hFlatOnD i z zi hz.1).1
      have Mt := (hFlatOnD j _ tj hz.2.2).1
      have img : φ₀ i j (storedMoser Y i false z) = storedMoser Y j false (k5Transition i j z) := by
        rw [Mz, p2, Mt]
      exact ⟨⟨zi, by rw [Mz]; exact p1, by rw [img]; exact mem_image_of_mem _ tj⟩,
        by change storedMoser Y j true (φ₀ i j (storedMoser Y i false z)) = _; rw [img]; exact hY_left j _ tj⟩
  have hPushed : IsPushedForwardSkies D Y physical normalized := by
    intro x hx a' b' u
    obtain ⟨v, hv, hMv⟩ := hSkyB x hx (skyChart (!a') (!b') (-u.1, -u.2))
      (skyCoord (!a') (!b') (-u.1, -u.2)) (b4b2_normalBound (!a') (-u.1))
      (b4b2_normalBound (!b') (-u.2))
    let old := Q₀ (storedEval Y true x) (!a') (!b') (-u.1, -u.2)
    have hMv' : storedMoser Y old.1 false v = old.2 := hMv
    have hU : old.2 ∈ canonChart R_hit (P.physicalChart old.1) := by
      rw [← hMv']; exact hinto _ (hY_phys old.1 v hv)
    obtain ⟨hOU, hid⟩ := hPhysAtlas.2.2.1 old.1
    have hJ : storedMoser Y old.1 true old.2 = v := by rw [← hMv']; exact hY_left old.1 v hv
    have hin : old.2 ∈ O₀ old.1 old.1 := by rw [hOU]; exact hU
    refine ⟨old.1, v, hv, hin, by show φ₀ old.1 old.1 old.2 = storedMoser Y old.1 false v; rw [hid old.2 hU, hMv'], ?_⟩
    rw [b4b2_mixSky_of_mem hx]
    show AtlasSame (launchConjugateOverlap Y D.chart O₀ φ₀) (launchConjugateTransition Y φ₀)
      (old.1, storedMoser Y old.1 true old.2) (old.1, v)
    rw [hJ]
    exact ⟨⟨hv, by rw [hMv']; exact hin, by rw [hMv', hid old.2 hU]; exact ⟨v, hv, hMv'⟩⟩,
      by change storedMoser Y old.1 true (φ₀ old.1 old.1 (storedMoser Y old.1 false v)) = v;
         rw [hMv', hid old.2 hU, hJ]⟩
  exact ⟨hConjAtlas, hOv, fun i j z _ => ⟨hPtEq i j z, hMultEq i j z⟩,
    hPresMoser, hLaunchNorm, hAuxMetric normalized hLaunchNorm, hCentral, hPushed,
    fun _ _ => rfl, hEv.2.2⟩

private theorem b4b2_stored_analytic {k : ℕ} {P : GenerationPresentation}
    {U₀ : Set (GenerationParam k)} {Ω_m A A₆ A₀ : Set (GenerationParam k × ℂ)}
    {S : Set ((GenerationParam k × ℂ) × MPt)}
    {F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ}
    {γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point}
    {R_hit T_hit nR dR η_4 δ Rd r₀ r rg aff δ₁ R₁ η m₀ m ρE₀ r₆ ρE : ℝ}
    {M J : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt}
    {μ : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ}
    {I E4 : (GenerationParam k × ℂ) × MPt → MPt}
    {dens : (GenerationParam k × ℂ) × MPt → ℂ}
    {G : ((GenerationParam k × ℂ) × MPt → ℂ) → (GenerationParam k × ℂ) → StoredRayTuple ℂ}
    (hU₀4A : U₀ ×ˢ ball (0 : ℂ) η_4 ⊆ A) (hU₀4A₆ : U₀ ×ˢ ball (0 : ℂ) η_4 ⊆ A₆)
    (hA₆sub : A₆ ⊆ A₀ ∩ Ω_m) (hA₆S : A₆ ×ˢ ball (0 : MPt) r₆ ⊆ S)
    (hρE_le0 : ρE ≤ ρE₀) (hρE_le6 : ρE ≤ r₆)
    (hmm₀ : m ≤ m₀) (hmrg : m ≤ rg) (hrmρE : r + m ≤ ρE) (hrmr₀ : r + m ≤ r₀)
    (hM : ∀ i, AnalyticOnNhd ℂ (M i) (Ω_m ×ˢ k5Tube nR dR))
    (hμ : ∀ i, AnalyticOnNhd ℂ (μ i) (Ω_m ×ˢ k5Tube nR dR))
    (hContact : ∀ i, ∀ w ∈ Ω_m ×ˢ k5Tube nR dR, μ i w ≠ 0)
    (hsubΩ_m : ∀ q ∈ A, ∀ z ∈ thickening m₀ (k5Tube δ Rd), (q, z) ∈ Ω_m ×ˢ k5Tube nR dR)
    (hJan : ∀ q ∈ A, ∀ i, ∀ w ∈ thickening m₀ (launchPhysicalTube δ₁ R₁), AnalyticAt ℂ (J i) (q, w))
    (hGrAn : ∀ q ∈ A, ∀ dens' i, ∀ x ∈ ball (0 : MPt) r₀, ∀ v : K5Dir, ‖v‖ < Rd + m₀ →
      AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) => G dens' w.1 (.graph i) w.2) (q, (x, v)) ∧
      ∀ s, AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) =>
        G dens' w.1 (.graphDirectionInverse i s) w.2) (q, (x, v)))
    (hGrPreAn : ∀ q ∈ A, ∀ dens' i, ∀ x ∈ ball (0 : MPt) (2 * rg), ∀ v : K5Dir, ‖v‖ < Rd + m₀ →
      AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) =>
        G dens' w.1 (.graphBeforeEvaluation i) w.2) (q, (x, v)))
    (hOvAn : ∀ q ∈ A, ∀ i j, ∀ z ∈ thickening m₀ (launchOverlapCore δ Rd η i j),
      AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × P9Pt => J j (w.1, hitTransition (fun y => F_hit (w.1, y))
        (fun x k t => γ_hit (w.1, x, k, t)) T_hit R_hit P.physicalChart i j (M i w))) (q, z) ∧
      (q, J j (q, hitTransition (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t))
        T_hit R_hit P.physicalChart i j (M i (q, z)))) ∈ Ω_m ×ˢ k5Tube nR dR ∧
      AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × P9Pt => hitContactScale (fun y => F_hit (w.1, y))
        (fun x k t => γ_hit (w.1, x, k, t)) T_hit P.physicalChart
        (hitTransition (fun y => F_hit (w.1, y)) (fun x k t => γ_hit (w.1, x, k, t))
          T_hit R_hit P.physicalChart) i j (M i w)) (q, z) ∧
      hitContactScale (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t)) T_hit P.physicalChart
        (hitTransition (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t))
          T_hit R_hit P.physicalChart) i j (M i (q, z)) ≠ 0)
    (hball₀ : ∀ q ∈ A₀, ∀ y ∈ ball (0 : MPt) ρE₀, AnalyticAt ℂ I (q, y) ∧ AnalyticAt ℂ E4 (q, y))
    (hdensA : AnalyticOnNhd ℂ dens S) (hdensNe : ∀ q x, dens (q, x) ≠ 0)
    (hGev : ∀ dens' q x, storedEval (G dens' q) true x = I (q, x) ∧ storedEval (G dens' q) false x = E4 (q, x))
    (hGdens : ∀ dens' q x, G dens' q (.density false) x = dens' (q, x) ∧ G dens' q (.density true) x = (dens' (q, x))⁻¹) :
    let φ₀ : GenerationParam k × ℂ → K5Chart → K5Chart → P9Pt → P9Pt :=
      fun q => hitTransition (fun x => F_hit (q, x)) (fun x v t => γ_hit (q, x, v, t))
        T_hit R_hit P.physicalChart
    let c₀ : GenerationParam k × ℂ → K5Chart → K5Chart → P9Pt → ℂ :=
      fun q => hitContactScale (fun x => F_hit (q, x)) (fun x v t => γ_hit (q, x, v, t))
        T_hit P.physicalChart (φ₀ q)
    let Y_base : GenerationParam k → ℂ → StoredRayTuple ℂ :=
      fun p ε => b4b2_multTuple
        (launchMoserFields M J μ φ₀ (G dens (p, ε)) (p, ε)) (φ₀ (p, ε)) (c₀ (p, ε))
    let D := an11Domains δ Rd r rg aff δ₁ R₁ η m
    (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_4, ∀ i j, ∀ z ∈ D.parent (.multiplier i j false),
      Y_base p ε (.multiplier i j false) z ≠ 0) ∧
    (∀ i inv q, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.moser i inv q) v.2.2)
      (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.moser i inv q)))) ∧
    (∀ i inv, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.moserMultiplier i inv) v.2.2)
      (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.moserMultiplier i inv)))) ∧
    (∀ i j q, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.contact i j q) v.2.2)
      (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.contact i j q)))) ∧
    (∀ i j inv, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.multiplier i j inv) v.2.2)
      (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.multiplier i j inv)))) ∧
    (∀ i, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × (MPt × K5Dir) => Y_base v.1 v.2.1 (.graph i) v.2.2)
      (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.graph i)))) ∧
    (∀ i, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × (MPt × K5Dir) =>
        Y_base v.1 v.2.1 (.graphBeforeEvaluation i) v.2.2)
      (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.graphBeforeEvaluation i)))) ∧
    (∀ i q, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × (MPt × K5Dir) =>
        Y_base v.1 v.2.1 (.graphDirectionInverse i q) v.2.2)
      (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.graphDirectionInverse i q)))) ∧
    (∀ inv q, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × MPt => Y_base v.1 v.2.1 (.evaluation inv q) v.2.2)
      (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.evaluation inv q)))) ∧
    (∀ inv, AnalyticOnNhd ℂ
      (fun v : GenerationParam k × ℂ × MPt => Y_base v.1 v.2.1 (.density inv) v.2.2)
      (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.density inv)))) := by
  intro φ₀ c₀ Y_base D
  have hmultAn : ∀ i j,
      AnalyticOnNhd ℂ (fun v : GenerationParam k × ℂ × P9Pt =>
        Y_base v.1 v.2.1 (.multiplier i j false) v.2.2)
        (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.multiplier i j false))) ∧
      ∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_4, ∀ z ∈ D.parent (.multiplier i j false),
        Y_base p ε (.multiplier i j false) z ≠ 0 := by
    intro i j
    have hcore : ∀ q ∈ A, ∀ z ∈ thickening m₀ (launchOverlapCore δ Rd η i j),
        AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × P9Pt =>
          (generationHilbertFrameSign j / generationHilbertFrameSign i) *
            c₀ w.1 i j (M i w) * μ i w * (μ j (w.1, J j (w.1, φ₀ w.1 i j (M i w))))⁻¹) (q, z) ∧
        (generationHilbertFrameSign j / generationHilbertFrameSign i) *
          c₀ q i j (M i (q, z)) * μ i (q, z) * (μ j (q, J j (q, φ₀ q i j (M i (q, z)))))⁻¹ ≠ 0 := by
      intro q hq z hz
      obtain ⟨hJ, hmem, hsc, hscne⟩ := hOvAn q hq i j z hz
      have hzt : (q, z) ∈ Ω_m ×ˢ k5Tube nR dR :=
        hsubΩ_m q hq z (thickening_subset_of_subset m₀ (fun _ hx => hx.1) hz)
      have hμj : AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × P9Pt =>
          μ j (w.1, J j (w.1, φ₀ w.1 i j (M i w)))) (q, z) :=
        (hμ j _ hmem).comp (f := fun w : (GenerationParam k × ℂ) × P9Pt =>
          (w.1, J j (w.1, φ₀ w.1 i j (M i w)))) (analyticAt_fst.prod hJ)
      have hnej := hContact j _ hmem
      refine ⟨((analyticAt_const.fun_mul hsc).fun_mul (hμ i _ hzt)).fun_mul (hμj.inv hnej),
        mul_ne_zero (mul_ne_zero (mul_ne_zero
          (div_ne_zero (b4b2_sign_ne j) (b4b2_sign_ne i)) hscne) (hContact i _ hzt))
          (inv_ne_zero hnej)⟩
    refine ⟨fun v hv => ?_, fun p hp ε hε z hz =>
      (hcore (p, ε) (hU₀4A ⟨hp, hε⟩) z (thickening_mono hmm₀ _ hz)).2⟩
    exact (hcore (v.1, v.2.1) (hU₀4A ⟨hv.1, hv.2.1⟩) v.2.2 (thickening_mono hmm₀ _ hv.2.2)).1.comp
      (f := fun v : GenerationParam k × ℂ × P9Pt => ((v.1, v.2.1), v.2.2))
      (b4b2_reassoc_analyticAt v)
  refine ⟨fun p hp ε hε i j z hz => (hmultAn i j).2 p hp ε hε z hz,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i inv q v hv
    cases inv
    · have hmem := hsubΩ_m (v.1, v.2.1) (hU₀4A ⟨hv.1, hv.2.1⟩) v.2.2 (thickening_mono hmm₀ _ hv.2.2)
      exact analyticAt_pi_iff.mp ((hM i _ hmem).comp
        (f := fun w : GenerationParam k × ℂ × P9Pt => ((w.1, w.2.1), w.2.2))
        (b4b2_reassoc_analyticAt v)) q
    · have hJ := hJan (v.1, v.2.1) (hU₀4A ⟨hv.1, hv.2.1⟩) i v.2.2 (thickening_mono hmm₀ _ hv.2.2)
      exact analyticAt_pi_iff.mp (hJ.comp
        (f := fun w : GenerationParam k × ℂ × P9Pt => ((w.1, w.2.1), w.2.2))
        (b4b2_reassoc_analyticAt v)) q
  · intro i inv v hv
    have hmem := hsubΩ_m (v.1, v.2.1) (hU₀4A ⟨hv.1, hv.2.1⟩) v.2.2 (thickening_mono hmm₀ _ hv.2.2)
    have hAμ := (hμ i _ hmem).comp
      (f := fun w : GenerationParam k × ℂ × P9Pt => ((w.1, w.2.1), w.2.2))
      (b4b2_reassoc_analyticAt v)
    cases inv
    · exact hAμ
    · exact hAμ.inv (hContact i _ hmem)
  · intro i j q v hv
    have hJ := (hOvAn (v.1, v.2.1) (hU₀4A ⟨hv.1, hv.2.1⟩) i j v.2.2 (thickening_mono hmm₀ _ hv.2.2)).1
    exact analyticAt_pi_iff.mp (hJ.comp
      (f := fun w : GenerationParam k × ℂ × P9Pt => ((w.1, w.2.1), w.2.2))
      (b4b2_reassoc_analyticAt v)) q
  · intro i j inv v hv
    cases inv
    · exact (hmultAn i j).1 v hv
    · exact ((hmultAn i j).1 v hv).inv ((hmultAn i j).2 v.1 hv.1 v.2.1 hv.2.1 v.2.2 hv.2.2)
  · intro i v hv
    obtain ⟨h1, h2⟩ := b4b2_thickProd hv.2.2
    exact ((hGrAn (v.1, v.2.1) (hU₀4A ⟨hv.1, hv.2.1⟩) dens i v.2.2.1
      (mem_ball_zero_iff.mpr (by linarith)) v.2.2.2 (by linarith)).1).comp
      (f := fun w : GenerationParam k × ℂ × (MPt × K5Dir) => ((w.1, w.2.1), w.2.2))
      (b4b2_reassoc_analyticAt v)
  · intro i v hv
    obtain ⟨h1, h2⟩ := b4b2_thickProd hv.2.2
    exact (hGrPreAn (v.1, v.2.1) (hU₀4A ⟨hv.1, hv.2.1⟩) dens i v.2.2.1
      (mem_ball_zero_iff.mpr (by linarith)) v.2.2.2 (by linarith)).comp
      (f := fun w : GenerationParam k × ℂ × (MPt × K5Dir) => ((w.1, w.2.1), w.2.2))
      (b4b2_reassoc_analyticAt v)
  · intro i q v hv
    obtain ⟨h1, h2⟩ := b4b2_thickProd hv.2.2
    exact ((hGrAn (v.1, v.2.1) (hU₀4A ⟨hv.1, hv.2.1⟩) dens i v.2.2.1
      (mem_ball_zero_iff.mpr (by linarith)) v.2.2.2 (by linarith)).2 q).comp
      (f := fun w : GenerationParam k × ℂ × (MPt × K5Dir) => ((w.1, w.2.1), w.2.2))
      (b4b2_reassoc_analyticAt v)
  · intro inv q v hv
    have hxρ : v.2.2 ∈ ball (0 : MPt) ρE := mem_ball_zero_iff.mpr ((b4b2_thickBall hv.2.2).trans_le hrmρE)
    have hb := hball₀ (v.1, v.2.1) (hA₆sub (hU₀4A₆ ⟨hv.1, hv.2.1⟩)).1 v.2.2
      (ball_subset_ball hρE_le0 hxρ)
    cases inv
    · have hE : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × MPt => E4 ((w.1, w.2.1), w.2.2) q) v :=
        analyticAt_pi_iff.mp (hb.2.comp
          (f := fun w : GenerationParam k × ℂ × MPt => ((w.1, w.2.1), w.2.2))
          (b4b2_reassoc_analyticAt v)) q
      exact hE.congr (Filter.Eventually.of_forall fun w => (congrFun (hGev dens (w.1, w.2.1) w.2.2).2 q).symm)
    · have hI : AnalyticAt ℂ (fun w : GenerationParam k × ℂ × MPt => I ((w.1, w.2.1), w.2.2) q) v :=
        analyticAt_pi_iff.mp (hb.1.comp
          (f := fun w : GenerationParam k × ℂ × MPt => ((w.1, w.2.1), w.2.2))
          (b4b2_reassoc_analyticAt v)) q
      exact hI.congr (Filter.Eventually.of_forall fun w => (congrFun (hGev dens (w.1, w.2.1) w.2.2).1 q).symm)
  · intro inv v hv
    have hxρ : v.2.2 ∈ ball (0 : MPt) r₆ :=
      mem_ball_zero_iff.mpr ((b4b2_thickBall hv.2.2).trans_le (hrmρE.trans hρE_le6))
    have hAd := (hdensA ((v.1, v.2.1), v.2.2) (hA₆S ⟨hU₀4A₆ ⟨hv.1, hv.2.1⟩, hxρ⟩)).comp
      (f := fun w : GenerationParam k × ℂ × MPt => ((w.1, w.2.1), w.2.2))
      (b4b2_reassoc_analyticAt v)
    cases inv
    · exact hAd.congr (Filter.Eventually.of_forall fun w => (hGdens dens (w.1, w.2.1) w.2.2).1.symm)
    · exact (hAd.inv (hdensNe (v.1, v.2.1) v.2.2)).congr
        (Filter.Eventually.of_forall fun w => (hGdens dens (w.1, w.2.1) w.2.2).2.symm)

private theorem b4b2_pointwise_wrap
    (hitAtlas : T_4_2_hit_atlas_core)
    (est : T_4_2_hit_estimates)
    (branch : T_4_2_sky_branch)
    (glue : T_4_2_sky_glue)
    (conjObj : T_6_2_an19_conj_ray_object)
    (atlasSame : T_6_2_moser_overlap_atlas_same)
    {k : ℕ} {P : GenerationPresentation} (present : IsGenerationPresentation P)
    {a : GenerationInput k} {U₀ U₁ : Set (GenerationParam k)}
    {η₁ ρ₀ R_hit T_hit nR dR η_4 δ Rd r₀ r rg aff δ₁ R₁ η m₀ m ρE₀ r₆ ρE : ℝ}
    {g_off : GenerationParam k → ℂ → MetricField}
    {F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ}
    {γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point}
    {A_tr : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {Ω_m A A₆ A₀ : Set (GenerationParam k × ℂ)}
    {S : Set ((GenerationParam k × ℂ) × MPt)}
    {M J : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt}
    {μ : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ}
    {I E4 : (GenerationParam k × ℂ) × MPt → MPt}
    {dens : (GenerationParam k × ℂ) × MPt → ℂ}
    {G : ((GenerationParam k × ℂ) × MPt → ℂ) → (GenerationParam k × ℂ) → StoredRayTuple ℂ}
    (hnR : 0 < nR) (hδ : 0 < δ) (hδn : δ ≤ nR) (hRd1 : 1 < Rd) (hRddR : Rd ≤ dR)
    (hRd54 : Rd ≤ 5 / 4) (hr : 0 < r) (hrr₀ : r ≤ r₀) (hrρE2 : r ≤ ρE / 2)
    (hm : 0 < m) (hmm₀ : m ≤ m₀) (hm₀ : 0 < m₀) (hρE : 0 < ρE)
    (hρE_le0 : ρE ≤ ρE₀) (hρE_le6 : ρE ≤ r₆)
    (hU₀4A : U₀ ×ˢ ball (0 : ℂ) η_4 ⊆ A) (hU₀4A₆ : U₀ ×ˢ ball (0 : ℂ) η_4 ⊆ A₆)
    (hAΩ_m : A ⊆ Ω_m) (hΩ_mSub : Ω_m ⊆ U₁ ×ˢ ball (0 : ℂ) η₁)
    (hA₆sub : A₆ ⊆ A₀ ∩ Ω_m) (hA₆S : A₆ ×ˢ ball (0 : MPt) r₆ ⊆ S)
    (hHitAt : ∀ q ∈ U₁ ×ˢ ball (0 : ℂ) η₁,
      IsHitFlowData (g_off q.1 q.2) (fun x => F_hit (q, x)) (fun x v t => γ_hit (q, x, v, t))
        ρ₀ R_hit 5 T_hit ∧
      IsTractorTransportOn (q.2 * a.label q.1) (g_off q.1 q.2) R_hit 5 T_hit
        (fun x v t => γ_hit (q, x, v, t)) (fun x v t => A_tr (q, x, v, t)) ∧
      IsHitTransition (fun x => F_hit (q, x)) (fun x v t => γ_hit (q, x, v, t))
        T_hit R_hit P.physicalChart
        (hitTransition (fun x => F_hit (q, x)) (fun x v t => γ_hit (q, x, v, t))
          T_hit R_hit P.physicalChart))
    (hM : ∀ i, AnalyticOnNhd ℂ (M i) (Ω_m ×ˢ k5Tube nR dR))
    (hContact : IsJointPhysicalContactEndpoint (P := P) (F := F_hit) (M := M)
      (O := fun _ => Ω_m ×ˢ k5Tube nR dR) (fun q => g_off q.1 q.2) μ)
    (hFlat : ∀ i, ∀ q ∈ Ω_m, ∀ z ∈ k5Tube nR dR ∩ k5Sky,
      M i (q, z) = generationFlatToPhysical z ∧
      fderiv ℂ (fun w => M i (q, w)) z = fderiv ℂ generationFlatToPhysical z)
    (hFlowM : ∀ q ∈ Ω_m, ∃ flow field : K5Chart → ℝ → P9Pt → P9Pt,
      ∀ i, ∀ z ∈ k5Tube nR dR, flow i 0 z = z ∧ P.toPhysical i (flow i 1 z) = M i (q, z) ∧
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          let u := flow i t z
          let α := hilbertForm (g_off q.1 q.2) (fun y => F_hit (q, y)) P.physicalChart
          let physicalForm := fun w =>
            (generationHilbertFrameSign i • α i (P.toPhysical i w)).comp
              (fderiv ℂ (P.toPhysical i) w)
          let form := fun w => k5AlphaCLM w + (t : ℂ) • (physicalForm w - k5AlphaCLM w)
          P.fromPhysical i (P.toPhysical i u) = u ∧
          HasDerivAt (fun s => flow i s z) (field i t u) t ∧
          form u (field i t u) = 0 ∧
          ∀ v : P9Pt, form u v = 0 →
            formDeriv form u (field i t u) v = -(physicalForm u - k5AlphaCLM u) v)
    (hball₀ : ∀ q ∈ A₀, ∀ y ∈ ball (0 : MPt) ρE₀,
      AnalyticAt ℂ I (q, y) ∧ AnalyticAt ℂ E4 (q, y) ∧
      AnalyticAt ℂ I (q, E4 (q, y)) ∧ AnalyticAt ℂ E4 (q, I (q, y)) ∧
      I (q, E4 (q, y)) = y ∧ E4 (q, I (q, y)) = y)
    (hA₆b : ∀ q ∈ A₆, ∀ y ∈ ball (0 : MPt) r₆, ‖I (q, y)‖ < R_hit / 5 ∧ ‖E4 (q, y)‖ ≤ 2 * ‖y‖)
    (hdensNe : ∀ q x, dens (q, x) ≠ 0) (hdens0 : ∀ q, dens (q, 0) = 1)
    (hAuxKer : ∀ (q : GenerationParam k × ℂ) (D : GenerationDomains) (Y : StoredRayTuple ℂ)
      (Λ : ℂ) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
      (A_t : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ_g R_g K_g T_g : ℝ)
      (Sray : RayTuple K5Chart),
      IsHitFlowData (g_off q.1 q.2) F γ ρ_g R_g K_g T_g →
      IsHitTransition F γ T_g R_g P.physicalChart (hitTransition F γ T_g R_g P.physicalChart) →
      IsLaunchChartNormalization P D Y
        (generationRayTupleWithFrame P Λ (g_off q.1 q.2) F γ A_t R_g T_g) Sray →
      IsPrescribedMoser P (hilbertForm (g_off q.1 q.2) F P.physicalChart) D Y →
      1 < D.directionRadius →
      (∀ x ∈ ball (0 : MPt) D.pointRadius, (q, x) ∈ S) →
      (∀ x, storedEval Y true x = I (q, x)) →
      (∀ x, Y (.density false) x = dens (q, x)) →
      (∀ x ∈ ball (0 : MPt) D.pointRadius, DifferentiableAt ℂ (fun y => I (q, y)) x) →
      (∀ x ∈ ball (0 : MPt) D.pointRadius, ‖I (q, x)‖ < R_g / 5) →
      (∀ x ∈ ball (0 : MPt) D.pointRadius, ∀ v : K5Dir, ‖v‖ < D.directionRadius →
        AnalyticAt ℂ (fun w : MPt × K5Dir => Y (.graph (false, false)) w) (x, v) ∧
        ∀ s, AnalyticAt ℂ (fun w : MPt × K5Dir => Y (.graphDirectionInverse (false, false) s) w)
          (x, v)) →
      (∀ z ∈ D.chart (false, false), DifferentiableAt ℂ (storedMoser Y (false, false) false) z) →
      (∀ x ∈ ball (0 : MPt) D.pointRadius, ∀ v : K5Dir, ‖v‖ < D.directionRadius →
        ∃ u ∈ D.chart (false, false), storedMoser Y (false, false) false u =
          atlasCoord (hitTransition F γ T_g R_g P.physicalChart)
            (skyFamily F γ T_g R_g P.physicalChart (storedEval Y true x)
              (P.physicalChart (false, false)).1 (P.physicalChart (false, false)).2
              (Y (.graphDirectionInverse (false, false) 0) (x, v),
                Y (.graphDirectionInverse (false, false) 1) (x, v))) (false, false)) →
      IsPrescribedAuxiliaryMetric D Y (g_off q.1 q.2))
    (hinto : ∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R_hit c)
    (hGev : ∀ dens' q x, storedEval (G dens' q) true x = I (q, x) ∧ storedEval (G dens' q) false x = E4 (q, x))
    (hGdens : ∀ dens' q x, G dens' q (.density false) x = dens' (q, x) ∧ G dens' q (.density true) x = (dens' (q, x))⁻¹)
    (hsubΩ_m : ∀ q ∈ A, ∀ z ∈ thickening m₀ (k5Tube δ Rd), (q, z) ∈ Ω_m ×ˢ k5Tube nR dR)
    (hJan : ∀ q ∈ A, ∀ i, ∀ w ∈ thickening m₀ (launchPhysicalTube δ₁ R₁), AnalyticAt ℂ (J i) (q, w))
    (hJleft : ∀ q ∈ A, ∀ i, ∀ z ∈ k5Tube δ Rd, J i (q, M i (q, z)) = z)
    (hphys : ∀ q ∈ A, ∀ i, ∀ z ∈ thickening m₀ (k5Tube δ Rd), M i (q, z) ∈ launchPhysicalTube δ₁ R₁)
    (hGrAn : ∀ q ∈ A, ∀ dens' i, ∀ x ∈ ball (0 : MPt) r₀, ∀ v : K5Dir, ‖v‖ < Rd + m₀ →
      AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) => G dens' w.1 (.graph i) w.2) (q, (x, v)) ∧
      ∀ s, AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) =>
        G dens' w.1 (.graphDirectionInverse i s) w.2) (q, (x, v)))
    (hGap : ∀ q ∈ A, ∀ Y : (GenerationParam k × ℂ) → StoredRayTuple ℂ,
      (∀ q' i z, storedMoser (Y q') i false z = M i (q', z)) →
      ∀ i j, launchConjugateOverlap (Y q) (fun _ => k5Tube δ Rd)
        (fun a b => hitOverlap (fun x => F_hit (q, x)) (fun x k t => γ_hit (q, x, k, t))
          T_hit R_hit (P.physicalChart a) (P.physicalChart b))
        (hitTransition (fun x => F_hit (q, x)) (fun x k t => γ_hit (q, x, k, t))
          T_hit R_hit P.physicalChart) i j ⊆ launchOverlapCore δ Rd η i j)
    (hBlocks : ∀ q ∈ A, ∀ r' m' : ℝ, 0 < r' → r' ≤ r₀ → 0 < m' → m' ≤ m₀ →
      ∀ (dens' : (GenerationParam k × ℂ) × MPt → ℂ), (∀ x, dens' (q, x) ≠ 0) → dens' (q, 0) = 1 →
      ∀ (μ' : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ)
        (φ₀' : GenerationParam k × ℂ → K5Chart → K5Chart → P9Pt → P9Pt),
      let D' := an11Domains δ Rd r' rg aff δ₁ R₁ η m'
      let Yp := launchMoserFields M J μ' φ₀' (G dens' q) q
      AN12EvaluationBlock D' Yp ∧
      AN49GraphClause P D' Yp D'.chart
        (fun i j => hitOverlap (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t))
          T_hit R_hit (P.physicalChart i) (P.physicalChart j))
        (hitTransition (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t))
          T_hit R_hit P.physicalChart)
        (skyFamily (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t))
          T_hit R_hit P.physicalChart) ∧
      (∀ x ∈ ball (0 : MPt) r', ∀ i (q' : K5Dir), ‖q'‖ < Rd →
        atlasCoord (hitTransition (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t))
          T_hit R_hit P.physicalChart)
          (launchOldPoint P Yp (skyFamily (fun y => F_hit (q, y))
            (fun x k t => γ_hit (q, x, k, t)) T_hit R_hit P.physicalChart) i x q') i ∈
          canonChart R_hit (P.physicalChart i) ∧
        (∀ s, atlasCoord (hitTransition (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t))
          T_hit R_hit P.physicalChart)
          (launchOldPoint P Yp (skyFamily (fun y => F_hit (q, y))
            (fun x k t => γ_hit (q, x, k, t)) T_hit R_hit P.physicalChart) i x q') i ∈
          D'.core (.moser i true s)) ∧
        (storedEval Yp true x, q') ∈ D'.core (.graphBeforeEvaluation i) ∧
        Yp (.graph i) (x, q') = Yp (.graphBeforeEvaluation i) (storedEval Yp true x, q') ∧
        ∃ u ∈ D'.chart i, storedMoser Yp i false u =
          atlasCoord (hitTransition (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t))
            T_hit R_hit P.physicalChart)
            (launchOldPoint P Yp (skyFamily (fun y => F_hit (q, y))
              (fun x k t => γ_hit (q, x, k, t)) T_hit R_hit P.physicalChart) i x q') i) ∧
      ∀ y ∈ ball (0 : MPt) r', ∀ (c : Bool × Bool) (u : ℂ × ℂ),
        ‖u.1‖ ≤ 1 → ‖u.2‖ ≤ 1 →
        ∃ v ∈ k5Tube δ Rd, storedMoser Yp (P.physicalChart.symm c) false v =
          (skyBranch (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t))
            T_hit R_hit (storedEval Yp true y) c u).1) :
    let φ₀ : GenerationParam k × ℂ → K5Chart → K5Chart → P9Pt → P9Pt :=
      fun q => hitTransition (fun x => F_hit (q, x)) (fun x v t => γ_hit (q, x, v, t))
        T_hit R_hit P.physicalChart
    let c₀ : GenerationParam k × ℂ → K5Chart → K5Chart → P9Pt → ℂ :=
      fun q => hitContactScale (fun x => F_hit (q, x)) (fun x v t => γ_hit (q, x, v, t))
        T_hit P.physicalChart (φ₀ q)
    let Y_base : GenerationParam k → ℂ → StoredRayTuple ℂ :=
      fun p ε => b4b2_multTuple
        (launchMoserFields M J μ φ₀ (G dens (p, ε)) (p, ε)) (φ₀ (p, ε)) (c₀ (p, ε))
    let D := an11Domains δ Rd r rg aff δ₁ R₁ η m
    ∀ (opt : GenerationParam k → ℂ → StoredRayTuple ℂ)
      (Qout : GenerationParam k → ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
      (G_t : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
      (H_t : GenerationParam k → ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
      (I_t X_t T_t : GenerationParam k → ℂ → K5Chart → P9Pt → (Fin 6 → ℂ)),
    ∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_4,
      let physical := generationRayTupleWithFrame P (ε * a.label p) (g_off p ε)
        (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
        (fun x v t => A_tr ((p, ε), x, v, t)) R_hit T_hit
      let Y := an49WithOptics (Y_base p ε) (opt p ε)
      let O₀ := fun i j => hitOverlap (fun x => F_hit ((p, ε), x))
        (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit
        (P.physicalChart i) (P.physicalChart j)
      let φ₀p := hitTransition (fun x => F_hit ((p, ε), x))
        (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit P.physicalChart
      let c₀p := hitContactScale (fun x => F_hit ((p, ε), x))
        (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit P.physicalChart φ₀p
      let Q₀ := skyFamily (fun x => F_hit ((p, ε), x))
        (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit P.physicalChart
      let normalized : RayTuple K5Chart :=
        (D.chart, launchConjugateOverlap Y D.chart O₀ φ₀p,
          launchConjugateTransition Y φ₀p, fun _ z => k5AlphaCLM z,
          an49NormalizedMultiplier Y φ₀p c₀p,
          an49MixSky D.pointRadius (launchPulledSky Y Q₀) (Qout p ε),
          G_t p ε, H_t p ε, I_t p ε, X_t p ε, T_t p ε)
      IsHoloAtlas 5 D.chart (launchConjugateOverlap Y D.chart O₀ φ₀p)
        (launchConjugateTransition Y φ₀p) ∧
      (∀ i j, launchConjugateOverlap Y D.chart O₀ φ₀p i j ⊆ launchOverlapCore δ Rd η i j) ∧
      (∀ i j, ∀ z ∈ launchConjugateOverlap Y D.chart O₀ φ₀p i j,
        storedPoint Y i j z = launchConjugateTransition Y φ₀p i j z ∧
        Y (.multiplier i j false) z = an49NormalizedMultiplier Y φ₀p c₀p i j z) ∧
      IsPrescribedMoser P (generationRayForms physical) D Y ∧
      IsLaunchChartNormalization P D Y physical normalized ∧
      IsPrescribedAuxiliaryMetric D Y (g_off p ε) ∧
      IsActualCentralStorage D Y normalized ∧
      IsPushedForwardSkies D Y physical normalized ∧
      IsConjugateNormalizedOverlaps D Y physical normalized ∧
      CentralDirectionStorage Y := by
  intro φ₀ c₀ Y_base D opt Qout Gt Ht It Xt Tt p hp ε hε
  have hqA : (p, ε) ∈ A := hU₀4A ⟨hp, hε⟩
  have hqA₆ : (p, ε) ∈ A₆ := hU₀4A₆ ⟨hp, hε⟩
  have hqΩ_m : (p, ε) ∈ Ω_m := hAΩ_m hqA
  have hqΩ : (p, ε) ∈ U₁ ×ˢ ball (0 : ℂ) η₁ := hΩ_mSub hqΩ_m
  let Y := an49WithOptics (Y_base p ε) (opt p ε)
  obtain ⟨hEv, hGr, hRest, hSkyB⟩ :=
    hBlocks (p, ε) hqA r m hr hrr₀ hm hmm₀ dens (hdensNe (p, ε)) (hdens0 (p, ε)) μ φ₀
  obtain ⟨flow, field, hfl⟩ := hFlowM (p, ε) hqΩ_m
  have hPresMoser : IsPrescribedMoser P
      (hilbertForm (g_off p ε) (fun x => F_hit ((p, ε), x)) P.physicalChart) D Y := by
    refine ⟨flow, field, fun i z hz => ?_⟩
    have hsubTube : z ∈ k5Tube nR dR :=
      ⟨hz.1.trans_le hδn, hz.2.1.trans_le hδn, hz.2.2.1.trans_le hδn,
        hz.2.2.2.1.trans_le hRddR, hz.2.2.2.2.trans_le hRddR⟩
    obtain ⟨h0, h1, hpath⟩ := hfl i z hsubTube
    obtain ⟨hμne, hcon⟩ := hContact i ((p, ε), z) ⟨hqΩ_m, hsubTube⟩
    exact ⟨h0, h1, hJleft (p, ε) hqA i z hz, hcon, mul_inv_cancel₀ hμne,
      fun _ => hphys (p, ε) hqA i z (self_subset_thickening hm₀ _ hz), hpath⟩
  have hAuxMetric : ∀ Sray : RayTuple K5Chart,
      IsLaunchChartNormalization P D Y
        (generationRayTupleWithFrame P (ε * a.label p) (g_off p ε)
          (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
          (fun x v t => A_tr ((p, ε), x, v, t)) R_hit T_hit) Sray →
      IsPrescribedAuxiliaryMetric D Y (g_off p ε) := fun Sray hLN =>
    hAuxKer (p, ε) D Y (ε * a.label p) (fun x => F_hit ((p, ε), x))
      (fun x v t => γ_hit ((p, ε), x, v, t)) (fun x v t => A_tr ((p, ε), x, v, t))
      ρ₀ R_hit 5 T_hit Sray (hHitAt (p, ε) hqΩ).1 (hHitAt (p, ε) hqΩ).2.2 hLN hPresMoser hRd1
      (fun x hx => hA₆S ⟨hqA₆, ball_subset_ball (hrρE2.trans ((half_le_self hρE.le).trans hρE_le6)) hx⟩)
      (fun x => (hGev dens (p, ε) x).1)
      (fun x => (hGdens dens (p, ε) x).1)
      (fun x hx => ((hball₀ (p, ε) (hA₆sub hqA₆).1 x
        (ball_subset_ball (hrρE2.trans ((half_le_self hρE.le).trans hρE_le0)) hx)).1.comp
        (f := fun y : MPt => ((p, ε), y)) (analyticAt_const.prod analyticAt_id)).differentiableAt)
      (fun x hx => (hA₆b (p, ε) hqA₆ x
        (ball_subset_ball (hrρE2.trans ((half_le_self hρE.le).trans hρE_le6)) hx)).1)
      (fun x hx v hv =>
        have hv' : ‖v‖ < Rd := hv
        let hGA := hGrAn (p, ε) hqA dens (false, false) x (ball_subset_ball hrr₀ hx) v (by linarith)
        ⟨hGA.1.comp (f := fun w : MPt × K5Dir => ((p, ε), w)) (analyticAt_const.prod analyticAt_id),
         fun s => (hGA.2 s).comp (f := fun w : MPt × K5Dir => ((p, ε), w))
           (analyticAt_const.prod analyticAt_id)⟩)
      (fun z hz => ((hM (false, false) ((p, ε), z)
        (hsubΩ_m (p, ε) hqA z (self_subset_thickening hm₀ _ hz))).comp
        (f := fun w : P9Pt => ((p, ε), w)) (analyticAt_const.prod analyticAt_id)).differentiableAt)
      (fun x hx v hv => (hRest x hx (false, false) v hv).2.2.2.2)
  exact b4b2_pointwise_bundle hitAtlas est branch glue conjObj atlasSame present
    hnR hδ hRd1 hRddR hRd54 hr (hHitAt (p, ε) hqΩ).1 (hHitAt (p, ε) hqΩ).2.2
    (Y := Y) (fun i z hz => hJleft (p, ε) hqA i z hz)
    (fun i z hz => hphys (p, ε) hqA i z (self_subset_thickening hm₀ _ hz))
    hinto
    (fun i z hz => (hM i _ (hsubΩ_m (p, ε) hqA z (self_subset_thickening hm₀ _ hz))).comp
      (f := fun w : P9Pt => ((p, ε), w)) (analyticAt_const.prod analyticAt_id))
    (fun i z hz => (hJan (p, ε) hqA i _
      (self_subset_thickening hm₀ _ (hphys (p, ε) hqA i z (self_subset_thickening hm₀ _ hz)))).comp
      (f := fun w : P9Pt => ((p, ε), w)) (analyticAt_const.prod analyticAt_id))
    (fun i z hz => hFlat i (p, ε) hqΩ_m z hz)
    hPresMoser hEv hGr hRest hSkyB
    (fun i j => hGap (p, ε) hqA (fun q => an49WithOptics (Y_base q.1 q.2) (opt q.1 q.2))
      (fun _ _ _ => rfl) i j)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hAuxMetric
    (Qout p ε) (Gt p ε) (Ht p ε) (It p ε) (Xt p ε) (Tt p ε)

private theorem b4b2_cap_branch
    (hitAtlas : T_4_2_hit_atlas_core)
    (est : T_4_2_hit_estimates)
    (branch : T_4_2_sky_branch)
    (glue : T_4_2_sky_glue)
    (conjObj : T_6_2_an19_conj_ray_object)
    (atlasSame : T_6_2_moser_overlap_atlas_same)
    {k : ℕ} {P : GenerationPresentation} (present : IsGenerationPresentation P)
    {a : GenerationInput k} {U₀ U₁ : Set (GenerationParam k)}
    (hKcl : IsCompact (closure U₀))
    {η₁ ρ₀ R_hit T_hit nR dR rPt_cap rDir_cap η_e ρE₀ r₆ ρE : ℝ}
    {g_off : GenerationParam k → ℂ → MetricField}
    {F_hit : (GenerationParam k × ℂ) × Point → Matrix Index Index ℂ}
    {γ_hit : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Point}
    {A_tr : (GenerationParam k × ℂ) × (Point × Point × ℂ) → Matrix (Fin 6) (Fin 6) ℂ}
    {Ω_m A₀ A₆ : Set (GenerationParam k × ℂ)}
    {S : Set ((GenerationParam k × ℂ) × MPt)}
    {M : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt}
    {μ : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ}
    {I E4 : (GenerationParam k × ℂ) × MPt → MPt}
    {dens : (GenerationParam k × ℂ) × MPt → ℂ}
    (hrPt_cap : 0 < rPt_cap) (hη_e : 0 < η_e) (hρE : 0 < ρE)
    (hρE_le0 : ρE ≤ ρE₀) (hρE_le6 : ρE ≤ r₆)
    (hHitFlow : IsOffshellHitFlow P a U₁ η₁ ρ₀ R_hit T_hit g_off F_hit γ_hit A_tr)
    (hΩ_mSub : Ω_m ⊆ U₁ ×ˢ ball (0 : ℂ) η₁)
    (hMoser : IsOffshellMoserSupply P Ω_m (closure U₀ ×ˢ {(0 : ℂ)}) (fun q => g_off q.1 q.2) F_hit
      nR dR M μ)
    (hA₆ : IsOpen A₆) (hCA₆ : closure U₀ ×ˢ {(0 : ℂ)} ⊆ A₆)
    (hA₆sub : A₆ ⊆ A₀ ∩ Ω_m) (hA₆S : A₆ ×ˢ ball (0 : MPt) r₆ ⊆ S)
    (hball₀ : ∀ q ∈ A₀, ∀ y ∈ ball (0 : MPt) ρE₀,
      AnalyticAt ℂ I (q, y) ∧ AnalyticAt ℂ E4 (q, y) ∧
      AnalyticAt ℂ I (q, E4 (q, y)) ∧ AnalyticAt ℂ E4 (q, I (q, y)) ∧
      I (q, E4 (q, y)) = y ∧ E4 (q, I (q, y)) = y)
    (hA₆b : ∀ q ∈ A₆, ∀ y ∈ ball (0 : MPt) r₆, ‖I (q, y)‖ < R_hit / 5 ∧ ‖E4 (q, y)‖ ≤ 2 * ‖y‖)
    (hdensA : AnalyticOnNhd ℂ dens S) (hdensNe : ∀ q x, dens (q, x) ≠ 0) (hdens0 : ∀ q, dens (q, 0) = 1)
    (hAuxKer : ∀ (q : GenerationParam k × ℂ) (D : GenerationDomains) (Y : StoredRayTuple ℂ)
      (Λ : ℂ) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
      (A_t : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ_g R_g K_g T_g : ℝ)
      (Sray : RayTuple K5Chart),
      IsHitFlowData (g_off q.1 q.2) F γ ρ_g R_g K_g T_g →
      IsHitTransition F γ T_g R_g P.physicalChart (hitTransition F γ T_g R_g P.physicalChart) →
      IsLaunchChartNormalization P D Y
        (generationRayTupleWithFrame P Λ (g_off q.1 q.2) F γ A_t R_g T_g) Sray →
      IsPrescribedMoser P (hilbertForm (g_off q.1 q.2) F P.physicalChart) D Y →
      1 < D.directionRadius →
      (∀ x ∈ ball (0 : MPt) D.pointRadius, (q, x) ∈ S) →
      (∀ x, storedEval Y true x = I (q, x)) →
      (∀ x, Y (.density false) x = dens (q, x)) →
      (∀ x ∈ ball (0 : MPt) D.pointRadius, DifferentiableAt ℂ (fun y => I (q, y)) x) →
      (∀ x ∈ ball (0 : MPt) D.pointRadius, ‖I (q, x)‖ < R_g / 5) →
      (∀ x ∈ ball (0 : MPt) D.pointRadius, ∀ v : K5Dir, ‖v‖ < D.directionRadius →
        AnalyticAt ℂ (fun w : MPt × K5Dir => Y (.graph (false, false)) w) (x, v) ∧
        ∀ s, AnalyticAt ℂ (fun w : MPt × K5Dir => Y (.graphDirectionInverse (false, false) s) w)
          (x, v)) →
      (∀ z ∈ D.chart (false, false), DifferentiableAt ℂ (storedMoser Y (false, false) false) z) →
      (∀ x ∈ ball (0 : MPt) D.pointRadius, ∀ v : K5Dir, ‖v‖ < D.directionRadius →
        ∃ u ∈ D.chart (false, false), storedMoser Y (false, false) false u =
          atlasCoord (hitTransition F γ T_g R_g P.physicalChart)
            (skyFamily F γ T_g R_g P.physicalChart (storedEval Y true x)
              (P.physicalChart (false, false)).1 (P.physicalChart (false, false)).2
              (Y (.graphDirectionInverse (false, false) 0) (x, v),
                Y (.graphDirectionInverse (false, false) 1) (x, v))) (false, false)) →
      IsPrescribedAuxiliaryMetric D Y (g_off q.1 q.2))
    {cap : ℝ} (hcap : 0 < cap)
    (hcapSpec : ∃ (A : Set (GenerationParam k × ℂ)) (δ Rd r₀ rg aff δ₁ R₁ η m₀ : ℝ)
      (J : K5Chart → (GenerationParam k × ℂ) × P9Pt → P9Pt)
      (G : ((GenerationParam k × ℂ) × MPt → ℂ) → (GenerationParam k × ℂ) → StoredRayTuple ℂ),
      A ⊆ A₀ ∧ A ⊆ Ω_m ∧ IsOpen A ∧ closure U₀ ×ˢ {(0 : ℂ)} ⊆ A ∧
      0 < δ ∧ δ ≤ nR ∧ 1 < Rd ∧ Rd ≤ dR ∧ Rd ≤ 5 / 4 ∧ Rd ≤ rDir_cap ∧
      0 < r₀ ∧ r₀ ≤ rg ∧ 0 < aff ∧ 0 < m₀ ∧ 0 < δ₁ ∧ 1 < R₁ ∧ η < 1 ∧ 3 / 4 < η - m₀ ∧
      δ₁ ≤ min cap (ρE / 12) ∧ 12 * δ₁ ≤ ρE₀ ∧ δ₁ ≤ R_hit ∧ R₁ ≤ 1 + min cap (ρE / 12) ∧
      δ + m₀ < nR ∧ Rd + m₀ < dR ∧
      (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R_hit c) ∧
      (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) ∧
      (∀ dens' q x, storedEval (G dens' q) true x = I (q, x) ∧ storedEval (G dens' q) false x = E4 (q, x)) ∧
      (∀ dens' q x, G dens' q (.density false) x = dens' (q, x) ∧ G dens' q (.density true) x = (dens' (q, x))⁻¹) ∧
      (∃ lam : ℝ, 0 < lam ∧ ∀ q ∈ A, ∀ i, ∀ z ∈ thickening m₀ (k5Tube δ Rd), lam < ‖μ i (q, z)‖) ∧
      (∀ q ∈ A, ∀ i j, ∀ z ∈ thickening m₀ (launchOverlapCore δ Rd η i j),
        (i.2 ≠ j.2 → 1 / 2 < ‖M i (q, z) 3‖) ∧ (i.1 ≠ j.1 → 1 / 2 < ‖M i (q, z) 4‖)) ∧
      (∀ q ∈ A, ∀ i j, ∀ z ∈ thickening m₀ (launchOverlapCore δ Rd η i j),
        M j (q, J j (q, hitTransition (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t))
          T_hit R_hit P.physicalChart i j (M i (q, z)))) =
          hitTransition (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t))
            T_hit R_hit P.physicalChart i j (M i (q, z))) ∧
      (∀ q ∈ A, ∀ z ∈ thickening m₀ (k5Tube δ Rd), (q, z) ∈ Ω_m ×ˢ k5Tube nR dR) ∧
      (∀ q ∈ A, ∀ i, ∀ w ∈ thickening m₀ (launchPhysicalTube δ₁ R₁), AnalyticAt ℂ (J i) (q, w)) ∧
      (∀ q ∈ A, ∀ i, ∀ z ∈ k5Tube δ Rd, J i (q, M i (q, z)) = z) ∧
      (∀ q ∈ A, ∀ i, ∀ z ∈ thickening m₀ (k5Tube δ Rd), M i (q, z) ∈ launchPhysicalTube δ₁ R₁) ∧
      (∀ q ∈ A, ∀ dens' i, ∀ x ∈ ball (0 : MPt) r₀, ∀ v : K5Dir, ‖v‖ < Rd + m₀ →
        AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) => G dens' w.1 (.graph i) w.2) (q, (x, v)) ∧
        ∀ s, AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) =>
          G dens' w.1 (.graphDirectionInverse i s) w.2) (q, (x, v))) ∧
      (∀ q ∈ A, ∀ dens' i, ∀ x ∈ ball (0 : MPt) (2 * rg), ∀ v : K5Dir, ‖v‖ < Rd + m₀ →
        AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × (MPt × K5Dir) =>
          G dens' w.1 (.graphBeforeEvaluation i) w.2) (q, (x, v))) ∧
      (∀ q ∈ A, ∀ i j, ∀ z ∈ thickening m₀ (launchOverlapCore δ Rd η i j),
        AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × P9Pt => J j (w.1, hitTransition (fun y => F_hit (w.1, y))
          (fun x k t => γ_hit (w.1, x, k, t)) T_hit R_hit P.physicalChart i j (M i w))) (q, z) ∧
        (q, J j (q, hitTransition (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t))
          T_hit R_hit P.physicalChart i j (M i (q, z)))) ∈ Ω_m ×ˢ k5Tube nR dR ∧
        AnalyticAt ℂ (fun w : (GenerationParam k × ℂ) × P9Pt => hitContactScale (fun y => F_hit (w.1, y))
          (fun x k t => γ_hit (w.1, x, k, t)) T_hit P.physicalChart
          (hitTransition (fun y => F_hit (w.1, y)) (fun x k t => γ_hit (w.1, x, k, t))
            T_hit R_hit P.physicalChart) i j (M i w)) (q, z) ∧
        hitContactScale (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t)) T_hit P.physicalChart
          (hitTransition (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t))
            T_hit R_hit P.physicalChart) i j (M i (q, z)) ≠ 0) ∧
      (∀ q ∈ A, ∀ Y : (GenerationParam k × ℂ) → StoredRayTuple ℂ,
        (∀ q' i z, storedMoser (Y q') i false z = M i (q', z)) →
        ∀ i j, launchConjugateOverlap (Y q) (fun _ => k5Tube δ Rd)
          (fun a b => hitOverlap (fun x => F_hit (q, x)) (fun x k t => γ_hit (q, x, k, t))
            T_hit R_hit (P.physicalChart a) (P.physicalChart b))
          (hitTransition (fun x => F_hit (q, x)) (fun x k t => γ_hit (q, x, k, t))
            T_hit R_hit P.physicalChart) i j ⊆ launchOverlapCore δ Rd η i j) ∧
      ∀ q ∈ A, ∀ r' m' : ℝ, 0 < r' → r' ≤ r₀ → 0 < m' → m' ≤ m₀ →
        ∀ (dens' : (GenerationParam k × ℂ) × MPt → ℂ), (∀ x, dens' (q, x) ≠ 0) → dens' (q, 0) = 1 →
        ∀ (μ' : K5Chart → (GenerationParam k × ℂ) × P9Pt → ℂ)
          (φ₀' : GenerationParam k × ℂ → K5Chart → K5Chart → P9Pt → P9Pt),
        let D' := an11Domains δ Rd r' rg aff δ₁ R₁ η m'
        let Yp := launchMoserFields M J μ' φ₀' (G dens' q) q
        AN12EvaluationBlock D' Yp ∧
        AN49GraphClause P D' Yp D'.chart
          (fun i j => hitOverlap (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t))
            T_hit R_hit (P.physicalChart i) (P.physicalChart j))
          (hitTransition (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t))
            T_hit R_hit P.physicalChart)
          (skyFamily (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t))
            T_hit R_hit P.physicalChart) ∧
        (∀ x ∈ ball (0 : MPt) r', ∀ i (q' : K5Dir), ‖q'‖ < Rd →
          atlasCoord (hitTransition (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t))
            T_hit R_hit P.physicalChart)
            (launchOldPoint P Yp (skyFamily (fun y => F_hit (q, y))
              (fun x k t => γ_hit (q, x, k, t)) T_hit R_hit P.physicalChart) i x q') i ∈
            canonChart R_hit (P.physicalChart i) ∧
          (∀ s, atlasCoord (hitTransition (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t))
            T_hit R_hit P.physicalChart)
            (launchOldPoint P Yp (skyFamily (fun y => F_hit (q, y))
              (fun x k t => γ_hit (q, x, k, t)) T_hit R_hit P.physicalChart) i x q') i ∈
            D'.core (.moser i true s)) ∧
          (storedEval Yp true x, q') ∈ D'.core (.graphBeforeEvaluation i) ∧
          Yp (.graph i) (x, q') = Yp (.graphBeforeEvaluation i) (storedEval Yp true x, q') ∧
          ∃ u ∈ D'.chart i, storedMoser Yp i false u =
            atlasCoord (hitTransition (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t))
              T_hit R_hit P.physicalChart)
              (launchOldPoint P Yp (skyFamily (fun y => F_hit (q, y))
                (fun x k t => γ_hit (q, x, k, t)) T_hit R_hit P.physicalChart) i x q') i) ∧
        ∀ y ∈ ball (0 : MPt) r', ∀ (c : Bool × Bool) (u : ℂ × ℂ),
          ‖u.1‖ ≤ 1 → ‖u.2‖ ≤ 1 →
          ∃ v ∈ k5Tube δ Rd, storedMoser Yp (P.physicalChart.symm c) false v =
            (skyBranch (fun y => F_hit (q, y)) (fun x k t => γ_hit (q, x, k, t))
              T_hit R_hit (storedEval Yp true y) c u).1) :
    ∃ (η_4 δ Rd r rg aff δ₁ R₁ η m : ℝ)
      (Y_base : GenerationParam k → ℂ → StoredRayTuple ℂ),
      0 < η_4 ∧ η_4 ≤ η_e ∧
      0 < δ ∧ δ ≤ nR ∧ 1 < Rd ∧ Rd ≤ dR ∧ Rd ≤ 5 / 4 ∧ Rd ≤ rDir_cap ∧
      0 < r ∧ r ≤ rg ∧ r ≤ ρE / 2 ∧ r ≤ rPt_cap ∧ r + m ≤ ρE ∧
      0 < aff ∧ 0 < m ∧ 0 < δ₁ ∧ 1 < R₁ ∧ η < 1 ∧ 3 / 4 < η - m ∧
      δ₁ ≤ cap ∧ 12 * δ₁ ≤ ρE ∧ δ₁ ≤ R_hit ∧ R₁ ≤ 1 + cap ∧
      δ + m < nR ∧ Rd + m < dR ∧
      (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart R_hit c) ∧
      (∀ c, launchPhysicalTube δ₁ R₁ ⊆ canonChart δ₁ c) ∧
      let D := an11Domains δ Rd r rg aff δ₁ R₁ η m
      HasCommonSkyBuffer D ∧
      (∀ s, StoredSkyCore s ⊆ D.core s) ∧
      (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_4, ∀ i, ∀ z ∈ k5Tube nR dR,
        storedMoser (Y_base p ε) i false z = M i ((p, ε), z) ∧
        Y_base p ε (.moserMultiplier i false) z = μ i ((p, ε), z) ∧
        Y_base p ε (.moserMultiplier i false) z ≠ 0) ∧
      (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_4, ∀ i, ∀ z ∈ thickening m (k5Tube δ Rd),
        storedMoser (Y_base p ε) i false z = M i ((p, ε), z) ∧
        storedMoser (Y_base p ε) i false z ∈ launchPhysicalTube δ₁ R₁ ∧
        AnalyticAt ℂ (storedMoser (Y_base p ε) i false) z ∧
        AnalyticAt ℂ (storedMoser (Y_base p ε) i true) (storedMoser (Y_base p ε) i false z) ∧
        Y_base p ε (.moserMultiplier i false) z ≠ 0 ∧
        Y_base p ε (.moserMultiplier i false) z * Y_base p ε (.moserMultiplier i true) z = 1) ∧
      (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_4, ∀ x,
        storedEval (Y_base p ε) true x = I ((p, ε), x) ∧
        storedEval (Y_base p ε) false x = E4 ((p, ε), x) ∧
        Y_base p ε (.density false) x = dens ((p, ε), x) ∧
        Y_base p ε (.density true) x = (dens ((p, ε), x))⁻¹) ∧
      (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_4, ∀ i j, ∀ z ∈ thickening m (launchOverlapCore δ Rd η i j),
        (i.2 ≠ j.2 → 1 / 2 < ‖M i ((p, ε), z) 3‖) ∧
        (i.1 ≠ j.1 → 1 / 2 < ‖M i ((p, ε), z) 4‖) ∧
        storedPoint (Y_base p ε) i j z ∈ k5Tube nR dR ∧
        Y_base p ε (.multiplier i j false) z ≠ 0 ∧
        Y_base p ε (.multiplier i j false) z * Y_base p ε (.multiplier i j true) z = 1 ∧
        storedMoser (Y_base p ε) j false (storedPoint (Y_base p ε) i j z) =
          hitTransition (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
            T_hit R_hit P.physicalChart i j (storedMoser (Y_base p ε) i false z)) ∧
      (∀ i inv q, AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.moser i inv q) v.2.2)
        (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.moser i inv q)))) ∧
      (∀ i inv, AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.moserMultiplier i inv) v.2.2)
        (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.moserMultiplier i inv)))) ∧
      (∀ i j q, AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.contact i j q) v.2.2)
        (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.contact i j q)))) ∧
      (∀ i j inv, AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × P9Pt => Y_base v.1 v.2.1 (.multiplier i j inv) v.2.2)
        (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.multiplier i j inv)))) ∧
      (∀ i, AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × (MPt × K5Dir) => Y_base v.1 v.2.1 (.graph i) v.2.2)
        (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.graph i)))) ∧
      (∀ i, AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × (MPt × K5Dir) =>
          Y_base v.1 v.2.1 (.graphBeforeEvaluation i) v.2.2)
        (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.graphBeforeEvaluation i)))) ∧
      (∀ i q, AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × (MPt × K5Dir) =>
          Y_base v.1 v.2.1 (.graphDirectionInverse i q) v.2.2)
        (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.graphDirectionInverse i q)))) ∧
      (∀ inv q, AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × MPt => Y_base v.1 v.2.1 (.evaluation inv q) v.2.2)
        (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.evaluation inv q)))) ∧
      (∀ inv, AnalyticOnNhd ℂ
        (fun v : GenerationParam k × ℂ × MPt => Y_base v.1 v.2.1 (.density inv) v.2.2)
        (U₀ ×ˢ (ball (0 : ℂ) η_4 ×ˢ D.parent (.density inv)))) ∧
      (∀ (opt : GenerationParam k → ℂ → StoredRayTuple ℂ)
         (Qout : GenerationParam k → ℂ → MPt → Bool → Bool → ℂ × ℂ → K5Chart × P9Pt)
         (G_t : GenerationParam k → ℂ → K5Chart → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
         (H_t : GenerationParam k → ℂ → K5Chart → P9Pt → Matrix (Fin 6) (Fin 6) ℂ)
         (I_t X_t T_t : GenerationParam k → ℂ → K5Chart → P9Pt → (Fin 6 → ℂ)),
        ∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_4,
          let physical := generationRayTupleWithFrame P (ε * a.label p) (g_off p ε)
            (fun x => F_hit ((p, ε), x)) (fun x v t => γ_hit ((p, ε), x, v, t))
            (fun x v t => A_tr ((p, ε), x, v, t)) R_hit T_hit
          let Y := an49WithOptics (Y_base p ε) (opt p ε)
          let O₀ := fun i j => hitOverlap (fun x => F_hit ((p, ε), x))
            (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit
            (P.physicalChart i) (P.physicalChart j)
          let φ₀ := hitTransition (fun x => F_hit ((p, ε), x))
            (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit P.physicalChart
          let c₀ := hitContactScale (fun x => F_hit ((p, ε), x))
            (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit P.physicalChart φ₀
          let Q₀ := skyFamily (fun x => F_hit ((p, ε), x))
            (fun x v t => γ_hit ((p, ε), x, v, t)) T_hit R_hit P.physicalChart
          let normalized : RayTuple K5Chart :=
            (D.chart, launchConjugateOverlap Y D.chart O₀ φ₀,
              launchConjugateTransition Y φ₀, fun _ z => k5AlphaCLM z,
              an49NormalizedMultiplier Y φ₀ c₀,
              an49MixSky D.pointRadius (launchPulledSky Y Q₀) (Qout p ε),
              G_t p ε, H_t p ε, I_t p ε, X_t p ε, T_t p ε)
          IsHoloAtlas 5 D.chart (launchConjugateOverlap Y D.chart O₀ φ₀)
            (launchConjugateTransition Y φ₀) ∧
          (∀ i j, launchConjugateOverlap Y D.chart O₀ φ₀ i j ⊆ launchOverlapCore δ Rd η i j) ∧
          (∀ i j, ∀ z ∈ launchConjugateOverlap Y D.chart O₀ φ₀ i j,
            launchConjugateTransition Y φ₀ i j z = storedPoint Y i j z ∧
            an49NormalizedMultiplier Y φ₀ c₀ i j z = Y (.multiplier i j false) z) ∧
          IsPrescribedMoser P (generationRayForms physical) D Y ∧
          IsLaunchChartNormalization P D Y physical normalized ∧
          IsPrescribedAuxiliaryMetric D Y (g_off p ε) ∧
          IsActualCentralStorage D Y normalized ∧
          IsPushedForwardSkies D Y physical normalized ∧
          IsConjugateNormalizedOverlaps D Y physical normalized ∧
          CentralDirectionStorage Y) := by
  have _ := hcap
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hHitAt⟩ := hHitFlow
  obtain ⟨_, _, hnR, _, hM, hμ, hContact, hFlat, hFlowM⟩ := hMoser
  obtain ⟨A, δ, Rd, r₀, rg, aff, δ₁, R₁, η, m₀, J, G, _, hAΩ_m, hA, hCA,
    hδ, hδn, hRd1, hRddR, hRd54, hRdCap, hr₀, hr₀rg, haff, hm₀, hδ₁, hR₁, hη1, hηm₀,
    hδ₁c, _, hδ₁R, hR₁c, hδmn₀, hRdm₀, hinto, htubeChart, hGev, hGdens,
    _, hdir, hident, hsubΩ_m, hJan, hJleft, hphys, hGrAn, hGrPreAn, hOvAn, hGap, hBlocks⟩ := hcapSpec
  obtain ⟨u4, v4, _, hv4, hCu4, h0v4, huv4⟩ :=
    generalized_tube_lemma hKcl isCompact_singleton (hA.inter hA₆) (subset_inter hCA hCA₆)
  obtain ⟨η_4₀, hη_4₀, hvb4⟩ := Metric.isOpen_iff.mp hv4 0 (h0v4 (mem_singleton 0))
  let η_4 : ℝ := min η_4₀ η_e
  have hη_4 : 0 < η_4 := lt_min hη_4₀ hη_e
  have hU₀4A : U₀ ×ˢ ball (0 : ℂ) η_4 ⊆ A := fun ⟨p, ε⟩ ⟨hp, hε⟩ =>
    (huv4 ⟨hCu4 (subset_closure hp), hvb4 (ball_subset_ball (min_le_left _ _) hε)⟩).1
  have hU₀4A₆ : U₀ ×ˢ ball (0 : ℂ) η_4 ⊆ A₆ := fun ⟨p, ε⟩ ⟨hp, hε⟩ =>
    (huv4 ⟨hCu4 (subset_closure hp), hvb4 (ball_subset_ball (min_le_left _ _) hε)⟩).2
  let r : ℝ := min (min (r₀ / 2) (ρE / 2)) rPt_cap
  let m : ℝ := min m₀ (min (r₀ / 2) (min (ρE / 2) rg))
  have hr : 0 < r := lt_min (lt_min (half_pos hr₀) (half_pos hρE)) hrPt_cap
  have hm : 0 < m := lt_min hm₀ (lt_min (half_pos hr₀) (lt_min (half_pos hρE) (lt_of_lt_of_le hr₀ hr₀rg)))
  have hrr₀2 : r ≤ r₀ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hrρE2 : r ≤ ρE / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hmm₀ : m ≤ m₀ := min_le_left _ _
  have hmr₀2 : m ≤ r₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hmρE2 : m ≤ ρE / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmrg : m ≤ rg := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrr₀ : r ≤ r₀ := by linarith
  have hrrg : r ≤ rg := hrr₀.trans hr₀rg
  have hrmρE : r + m ≤ ρE := by linarith
  have hrmr₀ : r + m ≤ r₀ := by linarith
  let φ₀ : GenerationParam k × ℂ → K5Chart → K5Chart → P9Pt → P9Pt :=
    fun q => hitTransition (fun x => F_hit (q, x)) (fun x v t => γ_hit (q, x, v, t))
      T_hit R_hit P.physicalChart
  let c₀ : GenerationParam k × ℂ → K5Chart → K5Chart → P9Pt → ℂ :=
    fun q => hitContactScale (fun x => F_hit (q, x)) (fun x v t => γ_hit (q, x, v, t))
      T_hit P.physicalChart (φ₀ q)
  let Y_base : GenerationParam k → ℂ → StoredRayTuple ℂ :=
    fun p ε => b4b2_multTuple
      (launchMoserFields M J μ φ₀ (G dens (p, ε)) (p, ε)) (φ₀ (p, ε)) (c₀ (p, ε))
  obtain ⟨hmultNe, hAnM, hAnμ, hAnCon, hAnMul, hAnGr, hAnGrPre, hAnGrInv, hAnEv, hAnDens⟩ :=
    b4b2_stored_analytic (P := P) (R_hit := R_hit) (T_hit := T_hit) (rg := rg) (aff := aff)
      (δ₁ := δ₁) (R₁ := R₁) (η := η) hU₀4A hU₀4A₆ hA₆sub hA₆S
      hρE_le0 hρE_le6 hmm₀ hmrg hrmρE hrmr₀ hM hμ
      (fun i w hw => (hContact i w hw).1) hsubΩ_m hJan hGrAn hGrPreAn hOvAn
      (fun q hq y hy => ⟨(hball₀ q hq y hy).1, (hball₀ q hq y hy).2.1⟩)
      hdensA hdensNe hGev hGdens
  refine ⟨η_4, δ, Rd, r, rg, aff, δ₁, R₁, η, m, Y_base,
    hη_4, min_le_right _ _, hδ, hδn, hRd1, hRddR, hRd54, hRdCap,
    hr, hrrg, hrρE2, min_le_right _ _, hrmρE, haff, hm, hδ₁, hR₁, hη1, by linarith,
    hδ₁c.trans (min_le_left _ _), by linarith [hδ₁c.trans (min_le_right _ _)],
    hδ₁R, hR₁c.trans (by linarith [min_le_left cap (ρE / 12)]),
    by linarith, by linarith, hinto, htubeChart,
    b4b2_hasCommonSkyBuffer hδ hRd1 hr hrrg haff hm,
    b4b2_storedSkyCore hδ hRd1 hr hrrg haff hδ₁ hR₁ hη1,
    ?_, ?_, ?_, ?_, hAnM, hAnμ, hAnCon, hAnMul, hAnGr, hAnGrPre, hAnGrInv, hAnEv, hAnDens, ?_⟩
  · intro p hp ε hε i z hz
    have hqΩm : (p, ε) ∈ Ω_m := hAΩ_m (hU₀4A ⟨hp, hε⟩)
    exact ⟨rfl, rfl, (hContact i ((p, ε), z) ⟨hqΩm, hz⟩).1⟩
  · intro p hp ε hε i z hz
    have hqA : (p, ε) ∈ A := hU₀4A ⟨hp, hε⟩
    have hzm₀ : z ∈ thickening m₀ (k5Tube δ Rd) := thickening_mono hmm₀ _ hz
    have hmem := hsubΩ_m (p, ε) hqA z hzm₀
    have hphysZ := hphys (p, ε) hqA i z hzm₀
    have hμne : μ i ((p, ε), z) ≠ 0 := (hContact i _ hmem).1
    refine ⟨rfl, hphysZ, ?_, ?_, hμne, mul_inv_cancel₀ hμne⟩
    · show AnalyticAt ℂ (fun w => M i ((p, ε), w)) z
      exact (hM i _ hmem).comp (f := fun w : P9Pt => ((p, ε), w)) (analyticAt_const.prod analyticAt_id)
    · show AnalyticAt ℂ (fun w => J i ((p, ε), w)) (M i ((p, ε), z))
      exact (hJan (p, ε) hqA i _ (self_subset_thickening hm₀ _ hphysZ)).comp
        (f := fun w : P9Pt => ((p, ε), w)) (analyticAt_const.prod analyticAt_id)
  · intro p hp ε hε x
    exact ⟨(hGev dens (p, ε) x).1, (hGev dens (p, ε) x).2,
      (hGdens dens (p, ε) x).1, (hGdens dens (p, ε) x).2⟩
  · intro p hp ε hε i j z hz
    have hqA : (p, ε) ∈ A := hU₀4A ⟨hp, hε⟩
    have hzm₀ : z ∈ thickening m₀ (launchOverlapCore δ Rd η i j) := thickening_mono hmm₀ _ hz
    have hne := hmultNe p hp ε hε i j z hz
    exact ⟨(hdir (p, ε) hqA i j z hzm₀).1, (hdir (p, ε) hqA i j z hzm₀).2,
      (hOvAn (p, ε) hqA i j z hzm₀).2.1.2, hne, mul_inv_cancel₀ hne,
      hident (p, ε) hqA i j z hzm₀⟩
  · intro opt Qout Gt Ht It Xt Tt p hp ε hε
    have hpt := b4b2_pointwise_wrap hitAtlas est branch glue conjObj atlasSame present
      hnR hδ hδn hRd1 hRddR hRd54 hr hrr₀ hrρE2 hm hmm₀ hm₀ hρE hρE_le0 hρE_le6
      hU₀4A hU₀4A₆ hAΩ_m hΩ_mSub hA₆sub hA₆S
      hHitAt hM hContact hFlat hFlowM hball₀ hA₆b hdensNe hdens0 hAuxKer
      hinto hGev hGdens hsubΩ_m hJan hJleft hphys hGrAn hGap hBlocks
      opt Qout Gt Ht It Xt Tt p hp ε hε
    exact ⟨hpt.1, hpt.2.1,
      fun i j z hz => ⟨(hpt.2.2.1 i j z hz).1.symm, (hpt.2.2.1 i j z hz).2.symm⟩,
      hpt.2.2.2⟩

private theorem b4b2_near_bounds {k : ℕ} {U₀ : Set (GenerationParam k)}
    {A₆ : Set (GenerationParam k × ℂ)} {S : Set ((GenerationParam k × ℂ) × MPt)}
    {R_hit η_e r₆ ρE : ℝ} {gf : (GenerationParam k × ℂ) → MetricField}
    {I E4 : (GenerationParam k × ℂ) × MPt → MPt} {dens : (GenerationParam k × ℂ) × MPt → ℂ}
    (hρE : 0 < ρE) (hρE_le6 : ρE ≤ r₆)
    (hU₀e : U₀ ×ˢ ball (0 : ℂ) η_e ⊆ A₆) (hA₆S : A₆ ×ˢ ball (0 : MPt) r₆ ⊆ S)
    (hSb : ∀ w ∈ S, ‖b4b2_trace I gf w / 4 - 1‖ < 1 / 2)
    (hA₆b : ∀ q ∈ A₆, ∀ y ∈ ball (0 : MPt) r₆, ‖I (q, y)‖ < R_hit / 5 ∧ ‖E4 (q, y)‖ ≤ 2 * ‖y‖)
    (hquad : ∀ q ∈ A₆, ∀ y : MPt, ‖y‖ < r₆ →
      ‖E4 (q, y) - y‖ ≤ ‖y‖ ^ 2 / r₆ ∧ ‖I (q, y) - y‖ ≤ ‖y‖ ^ 2 / r₆ ∧
      ‖b4b2_trace I gf (q, y) / 4 - 1‖ ≤ ‖y‖ / r₆)
    (hdensSq : ∀ w ∈ S, 4 * dens w ^ 2 = b4b2_trace I gf w) :
    ∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_e, ∀ y ∈ ball (0 : MPt) ρE,
      ‖I ((p, ε), y)‖ < R_hit / 5 ∧ ‖E4 ((p, ε), y)‖ ≤ 2 * ‖y‖ ∧
      ‖E4 ((p, ε), y) - y‖ ≤ ‖y‖ ^ 2 / ρE ∧ ‖I ((p, ε), y) - y‖ ≤ ‖y‖ ^ 2 / ρE ∧
      ‖dens ((p, ε), y) ^ 2 - 1‖ < 1 / 2 ∧ ‖dens ((p, ε), y) ^ 2 - 1‖ ≤ ‖y‖ / ρE := by
  intro p hp ε hε y hy
  have hqA₆ : (p, ε) ∈ A₆ := hU₀e ⟨hp, hε⟩
  have hy6 : y ∈ ball (0 : MPt) r₆ := ball_subset_ball hρE_le6 hy
  have hwS : ((p, ε), y) ∈ S := hA₆S ⟨hqA₆, hy6⟩
  have hb := hA₆b (p, ε) hqA₆ y hy6
  have hq := hquad (p, ε) hqA₆ y (mem_ball_zero_iff.mp hy6)
  have htrEq : dens ((p, ε), y) ^ 2 - 1 = b4b2_trace I gf ((p, ε), y) / 4 - 1 := by
    rw [← hdensSq ((p, ε), y) hwS]; ring
  have hsq : 0 ≤ ‖y‖ ^ 2 := by positivity
  refine ⟨hb.1, hb.2,
    hq.1.trans (div_le_div_of_nonneg_left hsq hρE hρE_le6),
    hq.2.1.trans (div_le_div_of_nonneg_left hsq hρE hρE_le6),
    by rw [htrEq]; exact hSb _ hwS,
    by rw [htrEq]; exact hq.2.2.trans (div_le_div_of_nonneg_left (norm_nonneg y) hρE hρE_le6)⟩

private theorem b4b2_eta_tube {k : ℕ} {U₀ : Set (GenerationParam k)}
    (hKcl : IsCompact (closure U₀)) {A₆ : Set (GenerationParam k × ℂ)}
    (hA₆ : IsOpen A₆) (hCA₆ : closure U₀ ×ˢ {(0 : ℂ)} ⊆ A₆) {η₁ : ℝ} (hη₁ : 0 < η₁) :
    ∃ η_e : ℝ, 0 < η_e ∧ η_e ≤ η₁ ∧ U₀ ×ˢ ball (0 : ℂ) η_e ⊆ A₆ := by
  obtain ⟨ue, ve, _, hve, hCue, h0ve, huve⟩ :=
    generalized_tube_lemma hKcl isCompact_singleton hA₆ hCA₆
  obtain ⟨η_e₀, hη_e₀, hvbe⟩ := Metric.isOpen_iff.mp hve 0 (h0ve (mem_singleton 0))
  refine ⟨min η_e₀ η₁, lt_min hη_e₀ hη₁, min_le_right _ _, fun ⟨p, ε⟩ ⟨hp, hε⟩ => ?_⟩
  exact huve ⟨hCue (subset_closure hp), hvbe (ball_subset_ball (min_le_left _ _) hε)⟩

private theorem b4b2_stage_aux (auxDens : T_5_9_offshell_aux_density_v1)
    {k : ℕ} {P : GenerationPresentation} {U₀ : Set (GenerationParam k)}
    {A₀ Ω_m : Set (GenerationParam k × ℂ)} {η₁ R_hit ρE₀ : ℝ}
    {gf : (GenerationParam k × ℂ) → MetricField}
    {I E4 : (GenerationParam k × ℂ) × MPt → MPt}
    (hKcl : IsCompact (closure U₀)) (hη₁ : 0 < η₁) (hR_hit : 0 < R_hit) (hρE₀ : 0 < ρE₀)
    (hA₀o : IsOpen A₀) (hΩ_mo : IsOpen Ω_m)
    (hCA₀ : closure U₀ ×ˢ {(0 : ℂ)} ⊆ A₀) (hCΩ_m : closure U₀ ×ˢ {(0 : ℂ)} ⊆ Ω_m)
    (hCE_an : ∀ q ∈ A₀, ∀ y ∈ ball (0 : MPt) ρE₀,
      AnalyticAt ℂ I (q, y) ∧ AnalyticAt ℂ E4 (q, y) ∧
      AnalyticAt ℂ I (q, E4 (q, y)) ∧ AnalyticAt ℂ E4 (q, I (q, y)) ∧
      I (q, E4 (q, y)) = y ∧ E4 (q, I (q, y)) = y)
    (hCE_0 : ∀ q ∈ A₀, I (q, 0) = 0 ∧ E4 (q, 0) = 0 ∧
      HasFDerivAt (fun x => I (q, x)) (ContinuousLinearMap.id ℂ MPt) 0 ∧
      HasFDerivAt (fun x => E4 (q, x)) (ContinuousLinearMap.id ℂ MPt) 0)
    (hgA0 : ∀ q ∈ Ω_m, ∀ i j, AnalyticAt ℂ (fun v : (GenerationParam k × ℂ) × MPt => gf v.1 v.2 i j) (q, 0))
    (hg0 : ∀ q ∈ Ω_m, gf q 0 = FixedTangent.metric) :
    ∃ (η_e ρE r₆ : ℝ) (A₆ : Set (GenerationParam k × ℂ))
      (S : Set ((GenerationParam k × ℂ) × MPt)) (dens : (GenerationParam k × ℂ) × MPt → ℂ),
      0 < η_e ∧ η_e ≤ η₁ ∧ 0 < ρE ∧ ρE ≤ ρE₀ ∧ ρE ≤ r₆ ∧
      IsOpen A₆ ∧ closure U₀ ×ˢ {(0 : ℂ)} ⊆ A₆ ∧ A₆ ⊆ A₀ ∩ Ω_m ∧
      A₆ ×ˢ ball (0 : MPt) r₆ ⊆ S ∧ U₀ ×ˢ ball (0 : ℂ) η_e ⊆ A₆ ∧
      AnalyticOnNhd ℂ dens S ∧ (∀ q x, dens (q, x) ≠ 0) ∧ (∀ q, dens (q, 0) = 1) ∧
      (∀ q ∈ A₆, ∀ y ∈ ball (0 : MPt) r₆, ‖I (q, y)‖ < R_hit / 5 ∧ ‖E4 (q, y)‖ ≤ 2 * ‖y‖) ∧
      (∀ p ∈ U₀, ∀ ε ∈ ball (0 : ℂ) η_e, ∀ y ∈ ball (0 : MPt) ρE,
        ‖I ((p, ε), y)‖ < R_hit / 5 ∧ ‖E4 ((p, ε), y)‖ ≤ 2 * ‖y‖ ∧
        ‖E4 ((p, ε), y) - y‖ ≤ ‖y‖ ^ 2 / ρE ∧ ‖I ((p, ε), y) - y‖ ≤ ‖y‖ ^ 2 / ρE ∧
        ‖dens ((p, ε), y) ^ 2 - 1‖ < 1 / 2 ∧ ‖dens ((p, ε), y) ^ 2 - 1‖ ≤ ‖y‖ / ρE) ∧
      (∀ (q : GenerationParam k × ℂ) (D : GenerationDomains) (Y : StoredRayTuple ℂ) (Λ : ℂ)
        (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
        (A : Point → Point → ℂ → Matrix (Fin 6) (Fin 6) ℂ) (ρ r K T : ℝ)
        (Sray : RayTuple K5Chart),
        IsHitFlowData (gf q) F γ ρ r K T →
        IsHitTransition F γ T r P.physicalChart (hitTransition F γ T r P.physicalChart) →
        IsLaunchChartNormalization P D Y (generationRayTupleWithFrame P Λ (gf q) F γ A r T) Sray →
        IsPrescribedMoser P (hilbertForm (gf q) F P.physicalChart) D Y →
        1 < D.directionRadius →
        (∀ x ∈ ball (0 : MPt) D.pointRadius, (q, x) ∈ S) →
        (∀ x, storedEval Y true x = I (q, x)) →
        (∀ x, Y (.density false) x = dens (q, x)) →
        (∀ x ∈ ball (0 : MPt) D.pointRadius, DifferentiableAt ℂ (fun y => I (q, y)) x) →
        (∀ x ∈ ball (0 : MPt) D.pointRadius, ‖I (q, x)‖ < r / 5) →
        (∀ x ∈ ball (0 : MPt) D.pointRadius, ∀ v : K5Dir, ‖v‖ < D.directionRadius →
          AnalyticAt ℂ (fun w : MPt × K5Dir => Y (.graph (false, false)) w) (x, v) ∧
          ∀ s, AnalyticAt ℂ (fun w : MPt × K5Dir => Y (.graphDirectionInverse (false, false) s) w) (x, v)) →
        (∀ z ∈ D.chart (false, false), DifferentiableAt ℂ (storedMoser Y (false, false) false) z) →
        (∀ x ∈ ball (0 : MPt) D.pointRadius, ∀ v : K5Dir, ‖v‖ < D.directionRadius →
          ∃ u ∈ D.chart (false, false), storedMoser Y (false, false) false u =
            atlasCoord (hitTransition F γ T r P.physicalChart)
              (skyFamily F γ T r P.physicalChart (storedEval Y true x)
                (P.physicalChart (false, false)).1 (P.physicalChart (false, false)).2
                (Y (.graphDirectionInverse (false, false) 0) (x, v),
                  Y (.graphDirectionInverse (false, false) 1) (x, v))) (false, false)) →
        IsPrescribedAuxiliaryMetric D Y (gf q)) := by
  have hC : IsCompact (closure U₀ ×ˢ {(0 : ℂ)}) := hKcl.prod isCompact_singleton
  rcases b4b2_auxNear hC (hA₀o.inter hΩ_mo) (subset_inter hCA₀ hCΩ_m) I E4 gf
      (div_pos hR_hit (by norm_num : (0 : ℝ) < 5)) hρE₀
      (fun q hq y hy => (hCE_an q hq.1 y hy).1)
      (fun q hq y hy => (hCE_an q hq.1 y hy).2.1)
      (fun q hq i j => hgA0 q hq.2 i j)
      (fun q hq => (hCE_0 q hq.1).1)
      (fun q hq => (hCE_0 q hq.1).2.1)
      (fun q hq => (hCE_0 q hq.1).2.2.1)
      (fun q hq => (hCE_0 q hq.1).2.2.2)
      (fun q hq => hg0 q hq.2) with
    ⟨A₆, S, r₆, hA₆o, hCA₆, hA₆sub, hr₆, hSo, hA₆S, hTrA, hTrB, hDetNe, hTr0, hA₆b, hQuad⟩
  rcases auxDens P gf I hSo hTrA hTrB hDetNe hTr0 with
    ⟨dens, hdensA, hdensNe, hdens0, hdensSq, hAuxKer⟩
  rcases b4b2_eta_tube hKcl hA₆o hCA₆ hη₁ with ⟨η_e, hη_e, hη_e1, hU₀e⟩
  have hρE : 0 < min ρE₀ r₆ := lt_min hρE₀ hr₆
  exact ⟨η_e, min ρE₀ r₆, r₆, A₆, S, dens, hη_e, hη_e1, hρE, min_le_left _ _, min_le_right _ _,
    hA₆o, hCA₆, hA₆sub, hA₆S, hU₀e, hdensA, hdensNe, hdens0, hA₆b,
    b4b2_near_bounds hρE (min_le_right _ _) hU₀e hA₆S hTrB hA₆b hQuad hdensSq, hAuxKer⟩

/-- Proof of `T_5_9_offshell_launch_core_v1` (Block I-B Card B4b2). -/
theorem S_5_9_offshell_launch_core_v1_v1
    (auxDens : T_5_9_offshell_aux_density_v1)
    (chartsEval : T_5_9_offshell_charts_eval_v1)
    (hitAtlas : T_4_2_hit_atlas_core)
    (est : T_4_2_hit_estimates)
    (branch : T_4_2_sky_branch)
    (glue : T_4_2_sky_glue)
    (conjObj : T_6_2_an19_conj_ray_object)
    (atlasSame : T_6_2_moser_overlap_atlas_same) :
    T_5_9_offshell_launch_core_v1 := by
  intro k P present a _ha U₀ U₁ _hU₀ _hret _hclU₁ hKcl η₁ ρ₀ R_hit T_hit
    g_off F_hit γ_hit A_tr hHitFlow hgA hg0 Ω_m nR dR M μ hΩ_mSub hMoser rPt_cap rDir_cap
    hrPt_cap hrDir_cap
  have hC : IsCompact (closure U₀ ×ˢ {(0 : ℂ)}) := hKcl.prod isCompact_singleton
  have ⟨_, hη₁, hR_hit, _, hRρ₀, hFA, hγA, _, hMatSky, _, _, hHitAt⟩ := hHitFlow
  have ⟨hΩ_mo, hCΩ_m, hnR, hdR, hMA, hμA, hContact, hFlat, _⟩ := hMoser
  have hρ₀ : 0 < ρ₀ := lt_trans hR_hit hRρ₀
  rcases chartsEval P present Ω_m (closure U₀ ×ˢ {(0 : ℂ)}) hΩ_mo hC hCΩ_m
      (fun q => g_off q.1 q.2) F_hit γ_hit ρ₀ R_hit 5 T_hit hR_hit
      (fun q hq => ⟨(hHitAt q (hΩ_mSub hq)).1, (hHitAt q (hΩ_mSub hq)).2.2⟩)
      (fun i j => (hFA i j).mono (prod_mono hΩ_mSub subset_rfl))
      (hγA.mono (prod_mono hΩ_mSub subset_rfl))
      (fun i => (hMatSky i).mono fun w hw => ⟨hΩ_mSub hw.1, hw.2⟩)
      nR dR M μ hnR hdR hMA hμA hContact hFlat rDir_cap hrDir_cap with
    ⟨A₀, I, E4, ρE₀, hA₀o, hCA₀, hρE₀, hCE_an, hCE_0, hCE_cap⟩
  rcases b4b2_stage_aux auxDens (P := P) (gf := fun q => g_off q.1 q.2) hKcl hη₁ hR_hit hρE₀
      hA₀o hΩ_mo hCA₀ hCΩ_m hCE_an hCE_0
      (fun q hq i j => hgA i j (q, 0) ⟨hΩ_mSub hq, mem_ball_self hρ₀⟩)
      (fun q hq => hg0 q.1 (hΩ_mSub hq).1 q.2 (hΩ_mSub hq).2) with
    ⟨η_e, ρE, r₆, A₆, S, dens, hη_e, hη_e1, hρE, hρE_le0, hρE_le6,
      hA₆o, hCA₆, hA₆sub, hA₆S, hU₀e, hdensA, hdensNe, hdens0, hA₆b, hNear, hAuxKer⟩
  refine ⟨η_e, I, E4, dens, ρE, hη_e, hη_e1, hρE, ?_, ?_, ?_, hdensNe, hdens0, hNear, ?_⟩
  · exact fun p hp ε hε y hy => hCE_an (p, ε) (hA₆sub (hU₀e ⟨hp, hε⟩)).1 y
      (ball_subset_ball hρE_le0 hy)
  · exact fun p hp ε hε => hCE_0 (p, ε) (hA₆sub (hU₀e ⟨hp, hε⟩)).1
  · exact hdensA.mono fun w hw => hA₆S ⟨hU₀e hw.1, ball_subset_ball hρE_le6 hw.2⟩
  · intro cap hcap
    exact b4b2_cap_branch hitAtlas est branch glue conjObj atlasSame present hKcl
      hrPt_cap hη_e hρE hρE_le0 hρE_le6
      hHitFlow hΩ_mSub hMoser hA₆o hCA₆ hA₆sub hA₆S hCE_an hA₆b
      hdensA hdensNe hdens0 hAuxKer hcap
      (hCE_cap (min cap (ρE / 12)) (lt_min hcap (div_pos hρE (by norm_num))))

end ProjectiveTwistorEinsteinGerms.Cards

end
