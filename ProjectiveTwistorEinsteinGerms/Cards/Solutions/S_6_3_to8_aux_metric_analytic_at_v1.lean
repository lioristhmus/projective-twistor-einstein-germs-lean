module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_to8_aux_metric_analytic_at
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_partial_fderiv_apply

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent Amplitude Filter Metric

open ProjectiveTwistorEinsteinGerms.ActualNonlinearMetricPullback

open scoped Topology

/-- The entries of `σ² · (Φ(u.1, ·))^* g_{u.1}` at `u.2` are jointly analytic at `(0, 0)`. -/
private theorem to8_auxMetric_analyticAt (partialFDeriv_apply : T_6_3_partial_fderiv_apply) (Φ : ℂ × MPt → MPt) (hΦ : AnalyticAt ℂ Φ (0, 0))
    (z : Φ (0, 0) = 0) (σ : ℂ × MPt → ℂ) (hσ : AnalyticAt ℂ σ (0, 0))
    (g : ℂ → CoordinateFields.MetricField) {r : ℝ} (hr : 0 < r)
    (ag : ∀ a b, AnalyticOnNhd ℂ (fun u : ℂ × PlaneWaves.Point => g u.1 u.2 a b)
      (ball 0 r ×ˢ ball 0 r)) (a b : Index) :
    AnalyticAt ℂ (fun u : ℂ × MPt =>
      ((σ u ^ 2) • pullback (fun y => Φ (u.1, y)) (g u.1) u.2) a b) (0, 0) := by
  obtain ⟨ρ, hρ, hb⟩ := Metric.eventually_nhds_iff_ball.mp
    (hΦ.eventually_analyticAt.and hΦ.fderiv.eventually_analyticAt)
  have hJ : ∀ c e : Index, AnalyticAt ℂ
      (fun u : ℂ × MPt => jacobian (fun y => Φ (u.1, y)) u.2 c e) (0, 0) := by
    intro c e
    have eq : (fun u : ℂ × MPt => fderiv ℂ Φ u (0, Pi.single e 1) c) =ᶠ[𝓝 ((0 : ℂ), (0 : MPt))]
        fun u => jacobian (fun y => Φ (u.1, y)) u.2 c e := by
      filter_upwards [ball_mem_nhds ((0 : ℂ), (0 : MPt)) hρ] with u hu
      rw [jacobian_apply, partialFDeriv_apply Φ u.1 u.2 ((hb u hu).1.differentiableAt)]
    refine AnalyticAt.congr ?_ eq
    have hl := ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Index => ℂ) c).comp
      (ContinuousLinearMap.apply ℂ MPt ((0 : ℂ), (Pi.single e 1 : MPt)))).analyticAt
        (fderiv ℂ Φ ((0 : ℂ), (0 : MPt)))
    exact hl.comp (hb _ (mem_ball_self hρ)).2
  have hG : ∀ c d : Index, AnalyticAt ℂ (fun u : ℂ × MPt => g u.1 (Φ (u.1, u.2)) c d) (0, 0) := by
    intro c d
    have h0 : ((0 : ℂ), Φ ((0 : ℂ), (0 : MPt))) ∈ ball (0 : ℂ) r ×ˢ ball (0 : PlaneWaves.Point) r := by
      rw [z]
      exact ⟨mem_ball_self hr, mem_ball_self hr⟩
    exact AnalyticAt.comp (g := fun v : ℂ × PlaneWaves.Point => g v.1 v.2 c d)
      (f := fun u : ℂ × MPt => (u.1, Φ (u.1, u.2))) (ag c d _ h0)
      (analyticAt_fst.prod (AnalyticAt.comp (g := Φ) (f := fun u : ℂ × MPt => (u.1, u.2))
        hΦ (analyticAt_fst.prod analyticAt_snd)))
  have e : (fun u : ℂ × MPt => ((σ u ^ 2) • pullback (fun y => Φ (u.1, y)) (g u.1) u.2) a b) =
      fun u => σ u ^ 2 * ∑ d, (∑ c, jacobian (fun y => Φ (u.1, y)) u.2 c a *
        g u.1 (Φ (u.1, u.2)) c d) * jacobian (fun y => Φ (u.1, y)) u.2 d b := by
    funext u
    simp only [pullback, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply]
  rw [e]
  exact (hσ.pow 2).mul (Finset.analyticAt_fun_sum _ fun d _ =>
    (Finset.analyticAt_fun_sum _ fun c _ => (hJ c a).mul (hG c d)).mul (hJ d b))

/-- The card `T_6_3_to8_aux_metric_analytic_at`. -/
theorem S_6_3_to8_aux_metric_analytic_at_v1
    (h1 : T_6_3_partial_fderiv_apply) :
    T_6_3_to8_aux_metric_analytic_at := by
  unfold T_6_3_to8_aux_metric_analytic_at
  intro Φ hΦ z σ hσ g r hr ag a b
  exact @to8_auxMetric_analyticAt h1 Φ hΦ z σ hσ g r hr ag a b

end ProjectiveTwistorEinsteinGerms.Cards
