module

public import ProjectiveTwistorEinsteinGerms.Curvature.GenericGeodesicScaling
public import ProjectiveTwistorEinsteinGerms.Curvature.GenericGeodesicNormalChartNoComposition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualMarkedGeodesicChart

open FixedTangent PlaneWaves CoordinateFields GenericAnalyticGeodesic
open GenericGeodesicVelocityJacobian GenericGeodesicNormalChartNoComposition
open Filter
open scoped Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [CompleteSpace P]

/-- One actual geodesic family supplies the marked chart, its actual analytic
inverse, and the original ODE/scaling. No normal-metric premise is an input. -/
theorem exists_same_marked_geodesic_chart (g : P → MetricField) (q₀ : P) (x₀ : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) (q₀, x₀))
    (hd : (g q₀ x₀).det ≠ 0) (E : Point ≃ₗ[ℂ] Point) :
    ∃ (X V : Input P → Point) (r : ℝ) (h : ℂ) (χ ψ : Point → Point),
      0 < r ∧ h ≠ 0 ∧ h ∈ Metric.ball (0 : ℂ) r ∧
      AnalyticAt ℂ χ 0 ∧ AnalyticAt ℂ ψ x₀ ∧ χ 0 = x₀ ∧ ψ x₀ = 0 ∧
      HasFDerivAt χ E.toContinuousLinearEquiv.toContinuousLinearMap 0 ∧
      (∀ x, χ x = X ((q₀, h⁻¹ • E x), h)) ∧
      (fun x => ψ (χ x)) =ᶠ[𝓝 0] (fun x => x) ∧
      (fun x => χ (ψ x)) =ᶠ[𝓝 x₀] (fun x => x) ∧
      (∀ y ∈ Metric.ball ((q₀, (0 : Point)), (0 : ℂ)) r,
        X (y.1, 0) = x₀ ∧ V (y.1, 0) = y.1.2 ∧
        HasDerivAt (fun z : ℂ => X (y.1, z)) (V y) y.2 ∧
        HasDerivAt (fun z : ℂ => V (y.1, z))
          (acceleration g y.1.1 (X y) (V y)) y.2) ∧
      ∀ t : ℂ, ‖t‖ ≤ 1 → ∀ (q : P) (v : Point) (s : ℂ),
        ((q, t • v), s) ∈ Metric.ball ((q₀, (0 : Point)), (0 : ℂ)) r →
        ((q, v), t * s) ∈ Metric.ball ((q₀, (0 : Point)), (0 : ℂ)) r →
        X ((q, t • v), s) = X ((q, v), t * s) ∧
        V ((q, t • v), s) = t • V ((q, v), t * s) := by
  obtain ⟨Y, U, X, V, r, rho, hr, _hrho, _hY, _hU, hX, _hV, hprop, hjac, hscale⟩ :=
    GenericGeodesicScaling.exists_scaling_geodesic_family g q₀ x₀ hg hd
  let h : ℂ := (r / 2 : ℝ)
  have hr2 : 0 < r / 2 := half_pos hr
  have hh : h ≠ 0 := by
    change ((r / 2 : ℝ) : ℂ) ≠ 0
    exact_mod_cast (ne_of_gt hr2)
  have hhr : h ∈ Metric.ball (0 : ℂ) r := by
    simp only [Metric.mem_ball, dist_zero_right, h, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr2]
    linarith
  have hstationary : ∀ y ∈ Metric.ball ((q₀, (0 : Point)), (0 : ℂ)) r,
      y.1.2 = 0 → X y = x₀ := by
    intro y hy hv
    rcases hprop y hy with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hstat⟩
    exact (hstat hv).2.2.1
  obtain ⟨e, n, delta, eta, hdelta, heta, _he, _hne, hnfun, _hnsource,
      hn0, hDn, hnA, hniA, hnleft, hnright⟩ :=
    exists_normal_endpoint_chart X q₀ x₀ r hr h hh hhr hX hstationary
      (fun w => (hjac h hhr w).2)
  let B := E.toContinuousLinearEquiv
  let χ : Point → Point := fun x => (n (q₀, B x)).2
  let ψ : Point → Point := fun x => B.symm ((n.symm (q₀, x)).2)
  have hAn : AnalyticAt ℂ n (q₀, (0 : Point)) :=
    hnA (q₀, 0) (Metric.mem_ball_self hdelta)
  have hAni : AnalyticAt ℂ n.symm (q₀, x₀) :=
    hniA (q₀, x₀) (Metric.mem_ball_self heta)
  have hseed : AnalyticAt ℂ (fun x : Point => (q₀, B x)) 0 :=
    analyticAt_const.prod (B.toContinuousLinearMap.analyticAt 0)
  have hχ : AnalyticAt ℂ χ 0 :=
    analyticAt_snd.comp (hAn.comp_of_eq hseed (by simp))
  have hψ : AnalyticAt ℂ ψ x₀ :=
    (B.symm.toContinuousLinearMap.analyticAt _).comp
      (analyticAt_snd.comp (hAni.comp (analyticAt_const.prod analyticAt_id)))
  have hχ0 : χ 0 = x₀ := by
    simpa only [χ, map_zero] using congrArg Prod.snd hn0
  have hDχ : HasFDerivAt χ E.toContinuousLinearEquiv.toContinuousLinearMap 0 :=
    marked_endpoint_hasFDerivAt n q₀ hDn B.toContinuousLinearMap
  have hfirst (x : Point) : n (q₀, B x) = (q₀, χ x) := by
    apply Prod.ext
    · rw [hnfun]
      rfl
    · rfl
  have hseedT : Tendsto (fun x : Point => (q₀, B x)) (𝓝 0) (𝓝 (q₀, (0 : Point))) := by
    simpa only [map_zero] using hseed.continuousAt.tendsto
  have hleft : (fun x => ψ (χ x)) =ᶠ[𝓝 0] (fun x => x) := by
    filter_upwards [hseedT.eventually (Metric.ball_mem_nhds (q₀, (0 : Point)) hdelta)] with x hx
    have hl := (hnleft (q₀, B x) hx).2.2
    change B.symm ((n.symm (q₀, χ x)).2) = x
    rw [← hfirst x, hl]
    exact B.symm_apply_apply x
  have hphysicalT : Tendsto (fun x : Point => (q₀, x)) (𝓝 x₀) (𝓝 (q₀, x₀)) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have hright : (fun x => χ (ψ x)) =ᶠ[𝓝 x₀] (fun x => x) := by
    filter_upwards [hphysicalT.eventually (Metric.ball_mem_nhds (q₀, x₀) heta)] with x hx
    rcases hnright (q₀, x) hx with ⟨_, _, _, _, hni, hback⟩
    have hq : (n.symm (q₀, x)).1 = q₀ := by
      rw [hni]
    have heq : (q₀, B (ψ x)) = n.symm (q₀, x) := by
      apply Prod.ext
      · exact hq.symm
      · exact B.apply_symm_apply _
    change (n (q₀, B (ψ x))).2 = x
    rw [heq, hback]
  have hψ0 : ψ x₀ = 0 := by
    simpa only [hχ0] using hleft.self_of_nhds
  refine ⟨X, V, r, h, χ, ψ, hr, hh, hhr, hχ, hψ, hχ0, hψ0, hDχ, ?_, hleft, hright, ?_, ?_⟩
  · intro x
    change (n (q₀, B x)).2 = X ((q₀, h⁻¹ • E x), h)
    rw [hnfun]
    rfl
  · intro y hy
    rcases hprop y hy with ⟨_, _, _, _, _, _, _, hX0, hV0, hDX, hDV, _, _⟩
    exact ⟨hX0, hV0, hDX, hDV⟩
  · intro t ht q v s hleftDom hrightDom
    exact (hscale t ht q v s hleftDom hrightDom).2.2

end ProjectiveTwistorEinsteinGerms.ActualMarkedGeodesicChart
