module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_j_2_regular_hit_atlas_v6
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_metric_conservation
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_implicit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_frame_near_identity
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_chart_hit
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_unique
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_hit_atlas_core
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Metric Set
open scoped Topology BigOperators

/- Localized from 4.2 (geodesic_flow_exists, geodesic_hit_data and
hit_atlas). The Ricci clause of the original hypotheses was unused. -/
/-- Christoffel symbols of a translated metric. -/
private theorem regular_flow_conn_translate (g : MetricField) (x X : Point)
    (a b m : Index) :
    connection (fun z => g (x + z)) (fun z => (g (x + z))⁻¹) X a b m =
      connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) (x + X)
        a b m := by
  have hs : ∀ i t, x + shift X i t = shift (x + X) i t := by
    intro i t
    funext j
    simp only [shift, Pi.add_apply]
    ring
  have hm : metricFirst (fun z => g (x + z)) X = metricFirst g (x + X) := by
    funext i b c
    show deriv (fun t => g (x + shift X i t) b c) 0 = deriv (fun t => g (shift (x + X) i t) b c) 0
    simp only [hs]
  unfold connection
  rw [hm]
  rfl

/-- A quadratic form scales by `c²`. -/
private theorem regular_flow_quad (C : Index → Index → ℂ) (c : ℂ) (v : Point) :
    (∑ a, ∑ b, C a b * (c * v a) * (c * v b)) = c * c * ∑ a, ∑ b, C a b * v a * v b := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The ball `‖g‖ < ρ₀` on which a marked germ is analytic, symmetric and nondegenerate. -/
private theorem regular_flow_ball (g : MetricField)
    (hg : ((∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) ∧
      (∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i) ∧ g 0 = metric)) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
        (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0 := by
  obtain ⟨hana, hsym, hg0⟩ := hg
  have e1 : ∀ᶠ y in 𝓝 (0 : Point), ∀ a b, AnalyticAt ℂ (fun x => g x a b) y := by
    rw [eventually_all]
    intro a
    rw [eventually_all]
    intro b
    exact (hana a b).eventually_analyticAt
  have hdet0 : (g 0).det ≠ 0 := by
    rw [hg0]
    exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero
  have e3 : ∀ᶠ y in 𝓝 (0 : Point), (g y).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det g hana).continuousAt.eventually_ne hdet0
  obtain ⟨ρ, hρ, hρy⟩ := Metric.eventually_nhds_iff.mp (e1.and (hsym.and e3))
  refine ⟨ρ, hρ, fun y hy => ?_⟩
  have := hρy (show dist y 0 < ρ by rwa [dist_zero_right])
  exact ⟨this.1, this.2.1, this.2.2⟩

private theorem regular_flow :
  ∀ (g : MetricField), ((∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) ∧
      (∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i) ∧ g 0 = metric) →
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      (∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
        (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0) ∧
      ∀ K δ : ℝ, 0 < K → 0 < δ →
        ∃ (R T : ℝ) (γ : Point → Point → ℂ → Point), 0 < R ∧ 0 < T ∧
          AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (flowDom R K T) ∧
          IsGeodesicFlowOn g R K T γ ∧
          ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
            ‖γ x k t‖ < ρ₀ ∧ ‖deriv (γ x k) t - k‖ ≤ δ := by
  intro g hg
  obtain ⟨ρ₀, hρ₀, h2⟩ := regular_flow_ball g hg
  refine ⟨ρ₀, hρ₀, h2, ?_⟩
  obtain ⟨hana, -, hg0⟩ := hg
  -- the geodesics of the translated metrics `z ↦ g (q + z)` from `0`
  let gf : Point → MetricField := fun q z => g (q + z)
  have hgf : ∀ a b, AnalyticAt ℂ (fun y : Point × Point => gf y.1 y.2 a b) (0, 0) := by
    intro a b
    exact (hana a b).comp_of_eq (analyticAt_fst.add analyticAt_snd) (by simp)
  have hdet : (gf 0 0).det ≠ 0 := by
    change (g (0 + 0)).det ≠ 0
    rw [add_zero, hg0]
    exact (Matrix.isUnit_det_of_right_inverse metric_mul_self).ne_zero
  obtain ⟨_, _, X, V, r, _, hr, -, -, -, hX, hV, hprop⟩ :=
    GenericAnalyticGeodesic.exists_analytic_geodesic gf (0 : Point) (0 : Point) (0 : Point)
      hgf hdet
  set y0 : (Point × Point) × ℂ := (((0 : Point), (0 : Point)), (0 : ℂ)) with hy0
  have hmem0 : y0 ∈ Metric.ball y0 r := Metric.mem_ball_self hr
  have hX0 : X y0 = 0 := (hprop y0 hmem0).2.2.2.2.2.2.2.1
  have hV0 : V y0 = 0 := (hprop y0 hmem0).2.2.2.2.2.2.2.2.1
  -- the time derivative of `V` as a partial Fréchet derivative
  have hVt : ∀ y ∈ Metric.ball y0 r, HasDerivAt (fun ζ : ℂ => V (y.1, ζ))
      (fderiv ℂ V y ((0 : Point × Point), (1 : ℂ))) y.2 := by
    intro y hy
    exact (hV y hy).differentiableAt.hasFDerivAt.comp_hasDerivAt y.2
      ((hasDerivAt_const y.2 y.1).prodMk (hasDerivAt_id y.2))
  have hA0 : fderiv ℂ V y0 ((0 : Point × Point), (1 : ℂ)) = 0 := by
    have h1 := (hprop y0 hmem0).2.2.2.2.2.2.2.2.2.2.1
    rw [(hVt y0 hmem0).unique h1, hV0]
    funext m
    simp [GenericAnalyticGeodesic.acceleration]
  have hAc : ContinuousAt (fun y => fderiv ℂ V y ((0 : Point × Point), (1 : ℂ))) y0 :=
    ((ContinuousLinearMap.apply ℂ Point ((0 : Point × Point), (1 : ℂ))).continuous.tendsto _).comp
      (hV.fderiv y0 hmem0).continuousAt
  have hev : ∀ᶠ y in 𝓝 y0, y ∈ Metric.ball y0 r ∧ ‖X y‖ < ρ₀ / 2 ∧
      ‖fderiv ℂ V y ((0 : Point × Point), (1 : ℂ))‖ < 1 := by
    have e1 : ∀ᶠ y in 𝓝 y0, y ∈ Metric.ball y0 r := Metric.ball_mem_nhds y0 hr
    have e2 : ∀ᶠ y in 𝓝 y0, X y ∈ Metric.ball (0 : Point) (ρ₀ / 2) := by
      have := (hX y0 hmem0).continuousAt.tendsto
      rw [hX0] at this
      exact this (Metric.ball_mem_nhds _ (half_pos hρ₀))
    have e3 : ∀ᶠ y in 𝓝 y0, fderiv ℂ V y ((0 : Point × Point), (1 : ℂ)) ∈
        Metric.ball (0 : Point) 1 := by
      have := hAc.tendsto
      simp only [hA0] at this
      exact this (Metric.ball_mem_nhds _ one_pos)
    filter_upwards [e1, e2, e3] with y h1 h2 h3
    exact ⟨h1, mem_ball_zero_iff.mp h2, mem_ball_zero_iff.mp h3⟩
  obtain ⟨δ, hδ, hδy⟩ := Metric.eventually_nhds_iff.mp hev
  set r' := min δ (ρ₀ / 2) with hr'
  have hr'pos : 0 < r' := lt_min hδ (half_pos hρ₀)
  have hgood : ∀ y : (Point × Point) × ℂ, ‖y.1.1‖ < r' → ‖y.1.2‖ < r' → ‖y.2‖ < r' →
      y ∈ Metric.ball y0 r ∧ ‖X y‖ < ρ₀ / 2 ∧
        ‖fderiv ℂ V y ((0 : Point × Point), (1 : ℂ))‖ < 1 := by
    intro y h1 h2 h3
    apply hδy
    rw [hy0, Prod.dist_eq, Prod.dist_eq, dist_zero_right, dist_zero_right, dist_zero_right]
    exact max_lt (max_lt (lt_of_lt_of_le h1 (min_le_left _ _))
      (lt_of_lt_of_le h2 (min_le_left _ _))) (lt_of_lt_of_le h3 (min_le_left _ _))
  intro K ε hK hε
  set e : ℝ := r' / K with he
  have hepos : 0 < e := div_pos hr'pos hK
  have hec : (e : ℂ) ≠ 0 := by exact_mod_cast hepos.ne'
  have hnorm_e : ‖(e : ℂ)‖ = e := Complex.norm_of_nonneg hepos.le
  set T : ℝ := min (e * r') (ε * e ^ 2) with hT
  have hTpos : 0 < T := lt_min (mul_pos hepos hr'pos) (mul_pos hε (pow_pos hepos 2))
  obtain ⟨γ, hγ⟩ : ∃ γ : Point → Point → ℂ → Point, ∀ x k t,
      γ x k t = x + X ((x, (e : ℂ) • k), t * (e : ℂ)⁻¹) := ⟨_, fun _ _ _ => rfl⟩
  -- the launch point stays in the good ball
  have hpt : ∀ (x k : Point) (t : ℂ), ‖x‖ < r' → ‖k‖ < K → ‖t‖ < T →
      ‖x‖ < r' ∧ ‖(e : ℂ) • k‖ < r' ∧ ‖t * (e : ℂ)⁻¹‖ < r' := by
    intro x k t hx hk ht
    refine ⟨hx, ?_, ?_⟩
    · rw [norm_smul, hnorm_e, he, div_mul_eq_mul_div, div_lt_iff₀ hK]
      exact mul_lt_mul_of_pos_left hk hr'pos
    · rw [norm_mul, norm_inv, hnorm_e, ← div_eq_mul_inv, div_lt_iff₀ hepos]
      calc ‖t‖ < T := ht
        _ ≤ e * r' := min_le_left _ _
        _ = r' * e := mul_comm _ _
  have hγd : ∀ (x k : Point) (t : ℂ), ‖x‖ < r' → ‖k‖ < K → ‖t‖ < T →
      HasDerivAt (γ x k) ((e : ℂ)⁻¹ • V ((x, (e : ℂ) • k), t * (e : ℂ)⁻¹)) t := by
    intro x k t hx hk ht
    obtain ⟨h1, h2, h3⟩ := hpt x k t hx hk ht
    obtain ⟨hyb, -, -⟩ := hgood ((x, (e : ℂ) • k), t * (e : ℂ)⁻¹) h1 h2 h3
    have hdX : HasDerivAt (fun ζ : ℂ => X ((x, (e : ℂ) • k), ζ))
        (V ((x, (e : ℂ) • k), t * (e : ℂ)⁻¹)) (t * (e : ℂ)⁻¹) :=
      (hprop _ hyb).2.2.2.2.2.2.2.2.2.1
    have hin : HasDerivAt (fun s : ℂ => s * (e : ℂ)⁻¹) (1 * (e : ℂ)⁻¹) t :=
      (hasDerivAt_id t).mul_const _
    have hc := (hdX.scomp t hin).const_add x
    rw [one_mul] at hc
    have hfun : γ x k = fun s => x + X ((x, (e : ℂ) • k), s * (e : ℂ)⁻¹) := funext (hγ x k)
    rw [hfun]
    exact hc
  have hanal : AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
      (flowDom r' K T) := by
    intro q hq
    obtain ⟨hq1, hq2, hq3⟩ := hq
    obtain ⟨h1, h2, h3⟩ := hpt q.1 q.2.1 q.2.2 hq1 hq2 hq3
    obtain ⟨hyb, -, -⟩ := hgood ((q.1, (e : ℂ) • q.2.1), q.2.2 * (e : ℂ)⁻¹) h1 h2 h3
    have ha1 : AnalyticAt ℂ (fun q : Point × Point × ℂ => q.1) q := analyticAt_fst
    have ha2 : AnalyticAt ℂ (fun q : Point × Point × ℂ => q.2.1) q :=
      analyticAt_fst.comp analyticAt_snd
    have ha3 : AnalyticAt ℂ (fun q : Point × Point × ℂ => q.2.2) q :=
      analyticAt_snd.comp analyticAt_snd
    have ha4 : AnalyticAt ℂ (fun q : Point × Point × ℂ => (e : ℂ) • q.2.1) q :=
      (analyticAt_const (v := (e : ℂ))).smul ha2
    have ha5 : AnalyticAt ℂ (fun q : Point × Point × ℂ => q.2.2 * (e : ℂ)⁻¹) q :=
      ha3.mul (analyticAt_const (v := (e : ℂ)⁻¹))
    have hin : AnalyticAt ℂ (fun q : Point × Point × ℂ =>
        ((q.1, (e : ℂ) • q.2.1), q.2.2 * (e : ℂ)⁻¹)) q := (ha1.prod ha4).prod ha5
    have hfun : (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) =
        fun q => q.1 + X ((q.1, (e : ℂ) • q.2.1), q.2.2 * (e : ℂ)⁻¹) := by
      funext q
      exact hγ _ _ _
    rw [hfun]
    exact analyticAt_fst.add ((hX _ hyb).comp_of_eq hin rfl)
  refine ⟨r', T, γ, hr'pos, hTpos, hanal,
    ⟨hanal.differentiableOn, fun x k hx hk => ⟨?_, ?_, fun t ht => ?_⟩⟩, ?_⟩
  · -- initial point
    have h0 : (0 : ℂ) * (e : ℂ)⁻¹ = 0 := zero_mul _
    obtain ⟨hyb, -, -⟩ := hgood ((x, (e : ℂ) • k), 0) hx
      (hpt x k 0 hx hk (by rw [norm_zero]; exact hTpos)).2.1 (by rw [norm_zero]; exact hr'pos)
    rw [hγ, h0, (hprop _ hyb).2.2.2.2.2.2.2.1, add_zero]
  · -- initial velocity
    have h0 : (0 : ℂ) * (e : ℂ)⁻¹ = 0 := zero_mul _
    obtain ⟨hyb, -, -⟩ := hgood ((x, (e : ℂ) • k), 0) hx
      (hpt x k 0 hx hk (by rw [norm_zero]; exact hTpos)).2.1 (by rw [norm_zero]; exact hr'pos)
    rw [(hγd x k 0 hx hk (by rw [norm_zero]; exact hTpos)).deriv, h0,
      (hprop _ hyb).2.2.2.2.2.2.2.2.1]
    exact inv_smul_smul₀ hec k
  · -- the geodesic equation
    obtain ⟨h1, h2, h3⟩ := hpt x k t hx hk ht
    obtain ⟨hyb, -, -⟩ := hgood ((x, (e : ℂ) • k), t * (e : ℂ)⁻¹) h1 h2 h3
    have hdV : HasDerivAt (fun ζ : ℂ => V ((x, (e : ℂ) • k), ζ))
        (GenericAnalyticGeodesic.acceleration gf x (X ((x, (e : ℂ) • k), t * (e : ℂ)⁻¹))
          (V ((x, (e : ℂ) • k), t * (e : ℂ)⁻¹))) (t * (e : ℂ)⁻¹) :=
      (hprop _ hyb).2.2.2.2.2.2.2.2.2.2.1
    have hin : HasDerivAt (fun s : ℂ => s * (e : ℂ)⁻¹) (1 * (e : ℂ)⁻¹) t :=
      (hasDerivAt_id t).mul_const _
    have hW := (hdV.scomp t hin).const_smul (e : ℂ)⁻¹
    have hev : deriv (γ x k) =ᶠ[𝓝 t]
        fun s => (e : ℂ)⁻¹ • V ((x, (e : ℂ) • k), s * (e : ℂ)⁻¹) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds ht] with s hs
      exact (hγd x k s hx hk hs).deriv
    refine (hW.congr_deriv ?_).congr_of_eventuallyEq hev
    have hacc : ∀ X' V' : Point, GenericAnalyticGeodesic.acceleration gf x X' V' =
        -christoffelAction g (x + X') V' V' := by
      intro X' V'
      funext m
      show -(∑ a, ∑ b, connection (fun z => g (x + z)) (fun z => (g (x + z))⁻¹) X' a b m *
          V' a * V' b) =
        -(∑ a, ∑ b, connection g (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g)
          (x + X') a b m * V' a * V' b)
      simp only [regular_flow_conn_translate]
    rw [(hγd x k t hx hk ht).deriv, hγ, hacc]
    funext m
    simp only [christoffelAction, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mul_neg,
      Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  · -- bounds
    intro x k t hx hk ht
    obtain ⟨h1, h2, h3⟩ := hpt x k t hx hk ht
    obtain ⟨hyb, hXb, -⟩ := hgood ((x, (e : ℂ) • k), t * (e : ℂ)⁻¹) h1 h2 h3
    refine ⟨?_, ?_⟩
    · rw [hγ]
      calc ‖x + X ((x, (e : ℂ) • k), t * (e : ℂ)⁻¹)‖
          ≤ ‖x‖ + ‖X ((x, (e : ℂ) • k), t * (e : ℂ)⁻¹)‖ := norm_add_le _ _
        _ < ρ₀ / 2 + ρ₀ / 2 := add_lt_add (lt_of_lt_of_le hx (min_le_right _ _)) hXb
        _ = ρ₀ := add_halves ρ₀
    · -- mean value estimate for `ζ ↦ V (·, ζ)` on the disc of radius `r'`
      have hmv : ‖V ((x, (e : ℂ) • k), t * (e : ℂ)⁻¹) - V ((x, (e : ℂ) • k), 0)‖ ≤
          1 * ‖t * (e : ℂ)⁻¹ - 0‖ := by
        apply (convex_ball (0 : ℂ) r').norm_image_sub_le_of_norm_deriv_le
          (f := fun ζ : ℂ => V ((x, (e : ℂ) • k), ζ))
        · intro ζ hζ
          obtain ⟨hyb', -, -⟩ := hgood ((x, (e : ℂ) • k), ζ) h1 h2 (mem_ball_zero_iff.mp hζ)
          exact (hVt _ hyb').differentiableAt
        · intro ζ hζ
          obtain ⟨hyb', -, hA⟩ := hgood ((x, (e : ℂ) • k), ζ) h1 h2 (mem_ball_zero_iff.mp hζ)
          rw [(hVt _ hyb').deriv]
          exact hA.le
        · exact mem_ball_zero_iff.mpr (by rw [norm_zero]; exact hr'pos)
        · exact mem_ball_zero_iff.mpr h3
      obtain ⟨hyb0, -, -⟩ := hgood ((x, (e : ℂ) • k), 0) h1 h2 (by rw [norm_zero]; exact hr'pos)
      rw [(hprop _ hyb0).2.2.2.2.2.2.2.2.1, one_mul, sub_zero] at hmv
      have ht' : ‖t * (e : ℂ)⁻¹‖ = ‖t‖ / e := by
        rw [norm_mul, norm_inv, hnorm_e, div_eq_mul_inv]
      have hmv' : ‖V ((x, (e : ℂ) • k), t * (e : ℂ)⁻¹) - (e : ℂ) • k‖ ≤ ‖t‖ / e := by
        rw [ht'] at hmv
        exact hmv
      rw [(hγd x k t hx hk ht).deriv]
      have hsplit : (e : ℂ)⁻¹ • V ((x, (e : ℂ) • k), t * (e : ℂ)⁻¹) - k =
          (e : ℂ)⁻¹ • (V ((x, (e : ℂ) • k), t * (e : ℂ)⁻¹) - (e : ℂ) • k) := by
        rw [smul_sub, inv_smul_smul₀ hec]
      rw [hsplit, norm_smul, norm_inv, hnorm_e]
      calc e⁻¹ * ‖V ((x, (e : ℂ) • k), t * (e : ℂ)⁻¹) - (e : ℂ) • k‖
          ≤ e⁻¹ * (‖t‖ / e) := by gcongr
        _ = ‖t‖ / e ^ 2 := by ring
        _ ≤ T / e ^ 2 := by gcongr
        _ ≤ ε * e ^ 2 / e ^ 2 := by gcongr; exact min_le_right _ _
        _ = ε := by rw [mul_div_assoc, div_self (pow_ne_zero 2 hepos.ne'), mul_one]

/-- A matrix entrywise `ε`-close to the identity moves vectors by at most `4 ε ‖v‖`. -/
private theorem regular_hit_data_matvec_close (M : Matrix Index Index ℂ) (v : Point) (ε : ℝ)
    (hε : 0 ≤ ε) (h : ∀ a b, ‖M a b - (1 : Matrix Index Index ℂ) a b‖ ≤ ε) :
    ‖M.mulVec v - v‖ ≤ 4 * ε * ‖v‖ := by
  have he : M.mulVec v - v = (M - 1).mulVec v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [he]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun m => ?_
  calc ‖(M - 1).mulVec v m‖ = ‖∑ b, (M - 1) m b * v b‖ := rfl
    _ ≤ ∑ b, ‖(M - 1) m b * v b‖ := norm_sum_le _ _
    _ ≤ ∑ _b : Index, ε * ‖v‖ := by
        apply Finset.sum_le_sum
        intro b _
        rw [norm_mul]
        exact mul_le_mul (h m b) (norm_le_pi_norm v b) (norm_nonneg _) hε
    _ = 4 * ε * ‖v‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring

private theorem regular_hit_data_nullDir_norm (c : Bool × Bool) (z : ℂ × ℂ) (B : ℝ)
    (hB : 1 ≤ B) (h1 : ‖z.1‖ ≤ B) (h2 : ‖z.2‖ ≤ B) : ‖nullDir c z‖ ≤ B * B := by
  have hs : ∀ (a : Bool) (ζ : ℂ) (s : SpinIndex), ‖ζ‖ ≤ B → ‖p1Spinor a ζ s‖ ≤ B := by
    intro a ζ s hζ
    unfold p1Spinor
    split_ifs
    · rw [norm_one]
      exact hB
    · exact hζ
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun p => ?_
  rw [show nullDir c z p = p1Spinor c.1 z.1 p.1 * p1Spinor c.2 z.2 p.2 from rfl, norm_mul]
  exact mul_le_mul (hs _ _ _ h1) (hs _ _ _ h2) (norm_nonneg _) (by linarith)

private theorem regular_hit_data
    (hB : T_4_2_geodesic_metric_conservation) (hC : T_4_2_hit_implicit)
    (hE : T_4_2_frame_near_identity) (hH : T_4_2_chart_hit) :
  ∀ (g : MetricField), ((∀ i j, AnalyticAt ℂ (fun x => g x i j) 0) ∧
      (∀ᶠ x in 𝓝 (0 : Point), ∀ i j, g x i j = g x j i) ∧ g 0 = metric) →
    ∃ (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point) (ρ₀ R K T : ℝ),
      0 < R ∧ 3 * R ≤ T ∧ R < ρ₀ ∧ 0 < K ∧
      (∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
        (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0) ∧
      (∀ r Tm : ℝ, 0 < r → r ≤ R → Tm ≤ T →
        IsRadialFrameOn g r F ∧ IsGeodesicFlowOn g r K Tm γ ∧
        (∀ (d : Bool × Bool) (y : Point) (z : ℂ × ℂ), ‖y‖ < r → ‖z.1‖ < 2 → ‖z.2‖ < 2 →
          ‖(F y).mulVec (nullDir d z)‖ < K) ∧
        (∀ (x k : Point) (t : ℂ), ‖x‖ < r → ‖k‖ < K → ‖t‖ < Tm → ‖γ x k t‖ < ρ₀)) ∧
      AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2) (flowDom R K T) ∧
      (∀ y : Point, ‖y‖ < R → ∀ a b : Index,
        ‖F y a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100 ∧
        ‖(F y)⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100) ∧
      (∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < K → ‖t‖ < T →
        ‖deriv (γ x k) t - k‖ ≤ 1 / 100 ∧
        metricPair (g (γ x k t)) (deriv (γ x k) t) (deriv (γ x k) t) = metricPair (g x) k k) ∧
      (∃ τ : Index → Point → Point → ℂ, ∀ p : Index,
        DifferentiableOn ℂ (fun q : Point × Point => τ p q.1 q.2)
          {q | ‖q.1‖ < R ∧ ‖q.2‖ < K ∧ 1 / 50 < ‖q.2 p‖ ∧ 2 * ‖q.1 p‖ < ‖q.2 p‖ * T} ∧
        ∀ x k : Point, ‖x‖ < R → ‖k‖ < K → 1 / 50 < ‖k p‖ →
          (∀ t t' : ℂ, ‖t‖ < T → ‖t'‖ < T → γ x k t p = γ x k t' p → t = t') ∧
          (2 * ‖x p‖ < ‖k p‖ * T →
            ‖τ p x k‖ ≤ 2 * ‖x p‖ / ‖k p‖ ∧ γ x k (τ p x k) p = 0)) ∧
      (∃ (hw : Bool × Bool → Point → ℂ × ℂ → (Fin 5 → ℂ))
        (hs hτ : Bool × Bool → Point → ℂ × ℂ → ℂ),
        (∀ c : Bool × Bool, DifferentiableOn ℂ
          (fun q : Point × (ℂ × ℂ) => (hw c q.1 q.2, hs c q.1 q.2, hτ c q.1 q.2))
          {q | ‖q.1‖ < R / 5 ∧ ‖q.2.1‖ < 5 / 4 ∧ ‖q.2.2‖ < 5 / 4}) ∧
        ∀ r Tm : ℝ, 0 < r → r ≤ R → 3 * r ≤ Tm → Tm ≤ T →
          ∀ (x : Point) (c : Bool × Bool) (z : ℂ × ℂ),
            ‖x‖ < r / 5 → ‖z.1‖ < 5 / 4 → ‖z.2‖ < 5 / 4 →
            hw c x z ∈ canonChart r c ∧ hs c x z ≠ 0 ∧
            canonHitAt F γ Tm x ((F x).mulVec (nullDir c z)) c (hw c x z) (hs c x z)
              (hτ c x z)) := by
  unfold T_4_2_geodesic_metric_conservation at hB
  unfold T_4_2_hit_implicit at hC
  unfold T_4_2_frame_near_identity at hE
  unfold T_4_2_chart_hit at hH
  intro g hg
  have hg0 : g 0 = metric := hg.2.2
  obtain ⟨ρ₀, hρ₀, h2, hflow⟩ := regular_flow g hg
  obtain ⟨RA, TA, γ, hRA, hTA, hanal, hgeo, hbd⟩ :=
    hflow 5 (1 / 100) (by norm_num) (by norm_num)
  obtain ⟨RE, F, hRE, hREρ, hF, hFc⟩ := hE g ρ₀ hρ₀ hg0 h2 (1 / 100) (by norm_num)
  set R := min (min RA RE) (TA / 3) with hR
  have hRpos : 0 < R := lt_min (lt_min hRA hRE) (by linarith)
  have hRA' : R ≤ RA := (min_le_left _ _).trans (min_le_left _ _)
  have hRE' : R ≤ RE := (min_le_left _ _).trans (min_le_right _ _)
  have hRT : 3 * R ≤ TA := by
    have := min_le_right (min RA RE) (TA / 3)
    linarith
  have hRρ : R < ρ₀ := lt_of_le_of_lt hRE' hREρ
  have hflowmono : ∀ r Tm : ℝ, r ≤ RA → Tm ≤ TA → IsGeodesicFlowOn g r 5 Tm γ := by
    intro r Tm hr hTm
    refine ⟨hgeo.1.mono fun q hq => ⟨lt_of_lt_of_le hq.1 hr, hq.2.1,
      lt_of_lt_of_le hq.2.2 hTm⟩, fun x k hx hk => ?_⟩
    obtain ⟨h0, hd0, hacc⟩ := hgeo.2 x k (lt_of_lt_of_le hx hr) hk
    exact ⟨h0, hd0, fun t ht => hacc t (lt_of_lt_of_le ht hTm)⟩
  have hframemono : ∀ r : ℝ, r ≤ RE → IsRadialFrameOn g r F := fun r hr =>
    ⟨hF.1, fun x hx => hF.2 x (Metric.ball_subset_ball hr hx)⟩
  have h4 : ∀ (d : Bool × Bool) (y : Point) (z : ℂ × ℂ), ‖y‖ < RE → ‖z.1‖ < 2 →
      ‖z.2‖ < 2 → ‖(F y).mulVec (nullDir d z)‖ < 5 := by
    intro d y z hy hz1 hz2
    have hn := regular_hit_data_nullDir_norm d z 2 (by norm_num) hz1.le hz2.le
    have hc := regular_hit_data_matvec_close (F y) (nullDir d z) (1 / 100)
      (by norm_num) (fun a b => (hFc y hy a b).1)
    calc ‖(F y).mulVec (nullDir d z)‖ =
          ‖((F y).mulVec (nullDir d z) - nullDir d z) + nullDir d z‖ := by rw [sub_add_cancel]
      _ ≤ ‖(F y).mulVec (nullDir d z) - nullDir d z‖ + ‖nullDir d z‖ := norm_add_le _ _
      _ ≤ 4 * (1 / 100) * (2 * 2) + 2 * 2 := by
          have := mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 4 * (1 / 100))
          linarith
      _ < 5 := by norm_num
  have hρ5 : ∀ (x k : Point) (t : ℂ), ‖x‖ < RA → ‖k‖ < 5 → ‖t‖ < TA → ‖γ x k t‖ < ρ₀ :=
    fun x k t hx hk ht => (hbd x k t hx hk ht).1
  have hcons := hB g ρ₀ RA 5 TA γ h2 hgeo hρ5
  -- the derivative of the flow in time
  have hflowd : ∀ (x k : Point) (t : ℂ), ‖x‖ < RA → ‖k‖ < 5 → ‖t‖ < TA →
      HasDerivAt (γ x k) (deriv (γ x k) t) t := by
    intro x k t hx hk ht
    have hm : ((x, k, t) : Point × Point × ℂ) ∈ flowDom RA 5 TA := ⟨hx, hk, ht⟩
    have hin : DifferentiableAt ℂ (fun s : ℂ => ((x, k, s) : Point × Point × ℂ)) t := by
      fun_prop
    have hcomp := (hanal _ hm).differentiableAt.comp t hin
    exact hcomp.hasDerivAt
  -- generic hits
  have hgen : ∀ p : Index, ∃ τp : Point × Point → ℂ,
      (∀ q ∈ {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < 5 ∧ 1 / 50 < ‖q.2 p‖},
        ∀ t t' : ℂ, ‖t‖ < TA → ‖t'‖ < TA → γ q.1 q.2 t p = γ q.1 q.2 t' p → t = t') ∧
        DifferentiableOn ℂ τp {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < 5 ∧
          1 / 50 < ‖q.2 p‖ ∧ 2 * ‖q.1 p‖ < ‖q.2 p‖ * TA} ∧
        ∀ q ∈ {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < 5 ∧
          1 / 50 < ‖q.2 p‖ ∧ 2 * ‖q.1 p‖ < ‖q.2 p‖ * TA},
          ‖τp q‖ ≤ 2 * ‖q.1 p‖ / ‖q.2 p‖ ∧ γ q.1 q.2 (τp q) p = 0 := by
    intro p
    have hdiff : ∀ q : Point × Point, ‖q.1‖ < R → ‖q.2‖ < 5 → ∀ t : ℂ, ‖t‖ < TA →
        DifferentiableAt ℂ (fun qt : (Point × Point) × ℂ => γ qt.1.1 qt.1.2 qt.2 p) (q, t) := by
      intro q hq1 hq2 t ht
      have hm : ((q.1, q.2, t) : Point × Point × ℂ) ∈ flowDom RA 5 TA :=
        ⟨lt_of_lt_of_le hq1 hRA', hq2, ht⟩
      have hin : DifferentiableAt ℂ
          (fun qt : (Point × Point) × ℂ => ((qt.1.1, qt.1.2, qt.2) : Point × Point × ℂ))
          (q, t) := by fun_prop
      exact differentiableAt_pi.mp ((hanal _ hm).differentiableAt.comp (q, t) hin) p
    have hder : ∀ q : Point × Point, ‖q.1‖ < R → ‖q.2‖ < 5 → 1 / 50 < ‖q.2 p‖ →
        ∀ t : ℂ, ‖t‖ < TA →
        ‖deriv (fun s => (fun qt : (Point × Point) × ℂ => γ qt.1.1 qt.1.2 qt.2 p) (q, s)) t -
          q.2 p‖ ≤ ‖q.2 p‖ / 2 := by
      intro q hq1 hq2 hq3 t ht
      have h1 := hasDerivAt_pi.mp (hflowd q.1 q.2 t (lt_of_lt_of_le hq1 hRA') hq2 ht) p
      show ‖deriv (fun s => γ q.1 q.2 s p) t - q.2 p‖ ≤ ‖q.2 p‖ / 2
      rw [h1.deriv]
      have h2' := (hbd q.1 q.2 t (lt_of_lt_of_le hq1 hRA') hq2 ht).2
      have h3 : ‖deriv (γ q.1 q.2) t p - q.2 p‖ ≤ 1 / 100 :=
        (norm_le_pi_norm (deriv (γ q.1 q.2) t - q.2) p).trans h2'
      linarith
    have hopen1 : IsOpen {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < 5 ∧ 1 / 50 < ‖q.2 p‖} :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).inter
          (isOpen_lt continuous_const
            (continuous_norm.comp ((continuous_apply p).comp continuous_snd))))
    have hopen2 : IsOpen {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < 5 ∧
        1 / 50 < ‖q.2 p‖ ∧ 2 * ‖q.1 p‖ < ‖q.2 p‖ * TA} :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        ((isOpen_lt (continuous_norm.comp continuous_snd) continuous_const).inter
          ((isOpen_lt continuous_const
            (continuous_norm.comp ((continuous_apply p).comp continuous_snd))).inter
            (isOpen_lt (continuous_const.mul
              (continuous_norm.comp ((continuous_apply p).comp continuous_fst)))
              ((continuous_norm.comp ((continuous_apply p).comp continuous_snd)).mul
                continuous_const))))
    obtain ⟨hinj, -⟩ := hC (Point × Point)
      {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < 5 ∧ 1 / 50 < ‖q.2 p‖}
      (fun qt : (Point × Point) × ℂ => γ qt.1.1 qt.1.2 qt.2 p) (fun q => q.2 p) TA (1 / 50)
      hopen1 (by norm_num) (fun q hq t ht => hdiff q hq.1 hq.2.1 t ht)
      (fun q hq => hq.2.2.le) (fun q hq t ht => hder q hq.1 hq.2.1 hq.2.2 t ht)
    obtain ⟨-, hex⟩ := hC (Point × Point)
      {q : Point × Point | ‖q.1‖ < R ∧ ‖q.2‖ < 5 ∧ 1 / 50 < ‖q.2 p‖ ∧
        2 * ‖q.1 p‖ < ‖q.2 p‖ * TA}
      (fun qt : (Point × Point) × ℂ => γ qt.1.1 qt.1.2 qt.2 p) (fun q => q.2 p) TA (1 / 50)
      hopen2 (by norm_num) (fun q hq t ht => hdiff q hq.1 hq.2.1 t ht)
      (fun q hq => hq.2.2.1.le) (fun q hq t ht => hder q hq.1 hq.2.1 hq.2.2.1 t ht)
    obtain ⟨τp, hτd, hτp⟩ := hex fun q hq => by
      have h0 : γ q.1 q.2 0 = q.1 :=
        (hgeo.2 q.1 q.2 (lt_of_lt_of_le hq.1 hRA') hq.2.1).1
      show 2 * ‖γ q.1 q.2 0 p‖ < ‖q.2 p‖ * TA
      rw [h0]
      exact hq.2.2.2
    refine ⟨τp, fun q hq t t' ht ht' he => hinj q hq t t' ht ht' he, hτd, fun q hq => ?_⟩
    obtain ⟨hb, hz⟩ := hτp q hq
    have h0 : γ q.1 q.2 0 = q.1 :=
      (hgeo.2 q.1 q.2 (lt_of_lt_of_le hq.1 hRA') hq.2.1).1
    refine ⟨?_, hz⟩
    have hb' : ‖τp q‖ ≤ 2 * ‖γ q.1 q.2 0 p‖ / ‖q.2 p‖ := hb
    rwa [h0] at hb'
  choose τ' hτ' using hgen
  have hinj := fun p => (hτ' p).1
  have hτd := fun p => (hτ' p).2.1
  have hτp := fun p => (hτ' p).2.2
  have hγH : ∀ (x k : Point) (t : ℂ), ‖x‖ < R → ‖k‖ < 5 → ‖t‖ < TA →
      γ x k 0 = x ∧ ‖deriv (γ x k) t - k‖ ≤ 1 / 100 ∧
      metricPair (g (γ x k t)) (deriv (γ x k) t) (deriv (γ x k) t) = metricPair (g x) k k := by
    intro x k t hx hk ht
    have hx' := lt_of_lt_of_le hx hRA'
    exact ⟨(hgeo.2 x k hx' hk).1, (hbd x k t hx' hk ht).2, hcons x k t hx' hk ht⟩
  have hτH : ∀ p : Index,
      DifferentiableOn ℂ (fun q : Point × Point => τ' p (q.1, q.2))
        {q | ‖q.1‖ < R ∧ ‖q.2‖ < 5 ∧ 1 / 50 < ‖q.2 p‖ ∧ 2 * ‖q.1 p‖ < ‖q.2 p‖ * TA} ∧
      ∀ x k : Point, ‖x‖ < R → ‖k‖ < 5 → 1 / 50 < ‖k p‖ → 2 * ‖x p‖ < ‖k p‖ * TA →
        ‖τ' p (x, k)‖ ≤ 2 * ‖x p‖ / ‖k p‖ ∧ γ x k (τ' p (x, k)) p = 0 :=
    fun p => ⟨hτd p, fun x k hx hk hk' hxk => hτp p (x, k) ⟨hx, hk, hk', hxk⟩⟩
  have hanalR : AnalyticOnNhd ℂ (fun q : Point × Point × ℂ => γ q.1 q.2.1 q.2.2)
      (flowDom R 5 TA) :=
    hanal.mono fun q hq => ⟨lt_of_lt_of_le hq.1 hRA', hq.2.1, hq.2.2⟩
  have hFcR : ∀ y : Point, ‖y‖ < R → ∀ a b : Index,
      ‖F y a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100 ∧
      ‖(F y)⁻¹ a b - (1 : Matrix Index Index ℂ) a b‖ ≤ 1 / 100 :=
    fun y hy => hFc y (lt_of_lt_of_le hy hRE')
  obtain ⟨hw, hs, hτc, hdiff, hhit⟩ := hH g F γ R 5 TA (fun p x k => τ' p (x, k)) hRpos hRT
    (by norm_num) (hframemono R hRE') hanalR hFcR hγH hτH
  refine ⟨F, γ, ρ₀, R, 5, TA, hRpos, hRT, hRρ, by norm_num, h2, ?_, hanalR, hFcR,
    fun x k t hx hk ht => (hγH x k t hx hk ht).2, ⟨fun p x k => τ' p (x, k), fun p => ⟨hτd p,
      fun x k hx hk hk' => ⟨fun t t' ht ht' he => hinj p (x, k) ⟨hx, hk, hk'⟩ t t' ht ht' he,
        fun hxk => hτp p (x, k) ⟨hx, hk, hk', hxk⟩⟩⟩⟩, hw, hs, hτc, hdiff, hhit⟩
  intro r Tm hr hrR hTm
  exact ⟨hframemono r (hrR.trans hRE'), hflowmono r Tm (hrR.trans hRA') hTm,
    fun d y z hy hz1 hz2 => h4 d y z (lt_of_lt_of_le hy (hrR.trans hRE')) hz1 hz2,
    fun x k t hx hk ht => hρ5 x k t (lt_of_lt_of_le hx (hrR.trans hRA')) hk
      (lt_of_lt_of_le ht hTm)⟩

theorem S_j_2_regular_hit_atlas_v6_v1
    (hB : T_4_2_geodesic_metric_conservation) (hC : T_4_2_hit_implicit)
    (hE : T_4_2_frame_near_identity) (hH : T_4_2_chart_hit)
    (hU : T_4_2_hit_unique) (hCore : T_4_2_hit_atlas_core) :
    T_j_2_regular_hit_atlas_v6 := by
  intro g hg
  obtain ⟨F, γ, ρ₀, R, K, T, hR, hRT, hRρ, hK, h2, hrt, hγa, hFc, hvel, hτ, hhw⟩ :=
    regular_hit_data hB hC hE hH g hg
  obtain ⟨hFR, hflowR, hKd, hρ⟩ := hrt R T hR le_rfl le_rfl
  have hτ' := hτ
  obtain ⟨τf, hτf⟩ := hτ'
  have hD : IsHitFlowData g F γ ρ₀ R K T :=
    ⟨hR, hRT, hRρ, hK, h2, hFR, hflowR, hKd, hρ, hγa, hFc, hvel,
      fun p x k hx hk hp => ((hτf p).2 x k hx hk hp).1⟩
  refine ⟨F, γ, ρ₀, R, K, T, hR, hRT, hRρ, hK, h2, hrt, hγa, hFc, hvel, hτ, hhw, hD, ?_⟩
  intro r Tm hr hrR h3r hTm ι e
  have hU' := hU
  unfold T_4_2_hit_unique at hU'
  have hCore' := hCore
  unfold T_4_2_hit_atlas_core at hCore'
  refine ⟨?_, fun φ hφ => hCore' g F γ ρ₀ R K T r Tm ι e φ hD hr hrR h3r hTm hφ⟩
  intro i j w hw
  have hw' := hw
  obtain ⟨hwU, w', hw'U, s, τ, hhit⟩ := hw'
  have hex : ∃ v : Fin 5 → ℂ, v ∈ canonChart r (e j) ∧ ∃ s τ : ℂ,
      canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j) v s τ :=
    ⟨w', hw'U, s, τ, hhit⟩
  have hspec : hitTransition F γ Tm r e i j w ∈ canonChart r (e j) ∧ ∃ s τ : ℂ,
      canonHitAt F γ Tm (hitBase (e i) w) (canonDir F (e i) w) (e j)
        (hitTransition F γ Tm r e i j w) s τ :=
    Classical.epsilon_spec hex
  obtain ⟨hmem, s₀, τ₀, hhit₀⟩ := hspec
  refine ⟨hmem, s₀, τ₀, hhit₀, fun w'' s'' τ'' hw'' hhit'' => ?_⟩
  obtain ⟨h1, -, h3⟩ := hU' g F γ ρ₀ R K T r Tm hD hrR (le_trans hTm le_rfl) (e i) (e j) w w''
    (hitTransition F γ Tm r e i j w) s'' s₀ τ'' τ₀ hwU hw'' hmem hhit'' hhit₀
  exact ⟨h1, h3⟩

end ProjectiveTwistorEinsteinGerms.Cards
