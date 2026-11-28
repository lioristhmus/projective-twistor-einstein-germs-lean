module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_2_geodesic_flow_exists
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric
open scoped Topology BigOperators

/-- Christoffel symbols of a translated metric. -/
theorem S_4_2_geodesic_flow_exists_v1.conn_translate (g : MetricField) (x X : Point)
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
theorem S_4_2_geodesic_flow_exists_v1.quad (C : Index → Index → ℂ) (c : ℂ) (v : Point) :
    (∑ a, ∑ b, C a b * (c * v a) * (c * v b)) = c * c * ∑ a, ∑ b, C a b * v a * v b := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- The ball `‖g‖ < ρ₀` on which a marked germ is analytic, symmetric and nondegenerate. -/
theorem S_4_2_geodesic_flow_exists_v1.ball (Λ : ℂ) (g : MetricField)
    (hg : IsMarkedEinsteinGerm Λ g) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧
      ∀ y : Point, ‖y‖ < ρ₀ → (∀ a b, AnalyticAt ℂ (fun x => g x a b) y) ∧
        (∀ a b, g y a b = g y b a) ∧ (g y).det ≠ 0 := by
  obtain ⟨hana, hsym, hg0, -⟩ := hg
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

theorem S_4_2_geodesic_flow_exists_v1 : T_4_2_geodesic_flow_exists := by
  unfold T_4_2_geodesic_flow_exists
  intro Λ g hg
  obtain ⟨ρ₀, hρ₀, h2⟩ := S_4_2_geodesic_flow_exists_v1.ball Λ g hg
  refine ⟨ρ₀, hρ₀, h2, ?_⟩
  obtain ⟨hana, -, hg0, -⟩ := hg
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
      simp only [S_4_2_geodesic_flow_exists_v1.conn_translate]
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

end ProjectiveTwistorEinsteinGerms.Cards
