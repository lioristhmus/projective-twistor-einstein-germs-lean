module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_finite_marked_normal_development
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_raw_metric_normal_development
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_2_joint_evaluation_pullback
public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_6_3_finite_spatial_metric_taylor_marked_normal
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGeodesicNormality
public import ProjectiveTwistorEinsteinGerms.Curvature.MultiParameterNativeJets
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualNonlinearMetricPullback
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGeodesicAcceleration

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

section JetTruncHelpers

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter
open scoped Topology

theorem S_6_2_finite_marked_normal_development_v1.amplitudeCoeff_congr_germ (k : ℕ) {f g : ℂ → ℂ}
    (h : f =ᶠ[𝓝 (0 : ℂ)] g) : ampTaylorCoeff f k = ampTaylorCoeff g k := by
  unfold ampTaylorCoeff
  rw [h.iteratedDeriv_eq k]

theorem S_6_2_finite_marked_normal_development_v1.jetTrunc_congr_germ (N : ℕ) {f g : ℂ → ℂ}
    (h : f =ᶠ[𝓝 (0 : ℂ)] g) : jetTrunc N f = jetTrunc N g := by
  unfold jetTrunc jetTruncPoly
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [amplitudeCoeff_congr_germ k h]

end JetTruncHelpers

section FiniteMarkedNormalDevelopment

open FixedTangent PlaneWaves CoordinateFields Filter Amplitude
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open ActualNonlinearMetricPullback (jacobian pullback)
open ActualGeodesicAcceleration
open scoped Topology BigOperators

private theorem S_6_2_finite_marked_normal_development_v1.radialConnection_of_geodesic (χ : Point → Point) (g : MetricField) (x : Point)
    (aχ : AnalyticAt ℂ χ x) (ag : ∀ i j, AnalyticAt ℂ (fun y => g y i j) (χ x))
    (symm : ∀ᶠ y in 𝓝 (χ x), ∀ i j, g y i j = g y j i) (nd : (pullback χ g x).det ≠ 0)
    (ode : let γ := fun t : ℂ => χ (t • x)
      HasDerivAt (deriv γ) (fun m => -(∑ a : Index, ∑ b : Index,
        connection g (ordinaryMetricInverse g) (χ x) a b m * deriv γ 1 a * deriv γ 1 b)) 1) :
    ∀ m : Index, (∑ a : Index, ∑ b : Index, connection (pullback χ g)
      (ordinaryMetricInverse (pullback χ g)) x a b m * x a * x b) = 0 := by
  let γ := fun t : ℂ => χ (t • x)
  have atOne : ContinuousAt (fun t : ℂ => t • x) 1 := continuousAt_id.smul continuousAt_const
  have near : ∀ᶠ t : ℂ in 𝓝 1, AnalyticAt ℂ χ (t • x) := by
    have tends : Tendsto (fun t : ℂ => t • x) (𝓝 1) (𝓝 x) := by
      simpa only [one_smul] using atOne.tendsto
    exact tends.eventually aχ.eventually_analyticAt
  have vel : deriv γ =ᶠ[𝓝 (1 : ℂ)] fun t => (jacobian χ (t • x)).mulVec x :=
    near.mono fun t ht => (radial_curve_derivative χ x t ht.differentiableAt).deriv
  have v1 : deriv γ 1 = (jacobian χ x).mulVec x := by simpa only [one_smul] using vel.self_of_nhds
  apply ActualGeodesicNormality.radial_zero_of_acceleration χ g x aχ ag symm nd
  intro m
  have acc := (ContinuousLinearMap.proj m : Point →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt 1 ode
  change HasDerivAt (fun t => deriv γ t m) (-(∑ a : Index, ∑ b : Index,
    connection g (ordinaryMetricInverse g) (χ x) a b m * deriv γ 1 a * deriv γ 1 b)) 1 at acc
  have agree : (fun t => deriv γ t m) =ᶠ[𝓝 (1 : ℂ)] fun t => (jacobian χ (t • x)).mulVec x m :=
    vel.mono fun t ht => congrFun ht m
  have h := (radial_velocity_derivative χ x m aχ).unique (acc.congr_of_eventuallyEq agree.symm)
  simpa only [v1] using h

/-- Develop the same jointly analytic raw metric in the marked coordinate frame.
Keep the actual radial geodesic and both inverse laws. The pulled metric's spatial
Taylor series over `A_N` has the original mark and satisfies the geodesic normal
condition of Proposition A.4. Only the retained marked Gram is required to equal η. -/
theorem S_6_2_finite_marked_normal_development_v1.finiteMarkedNormalDevelopment
    (rawMetricNormalDevelopment : T_6_2_raw_metric_normal_development)
    (jointEvaluationPullback : T_6_2_joint_evaluation_pullback)
    (finiteSpatialMetricTaylor_markedNormal : T_6_3_finite_spatial_metric_taylor_marked_normal) (N : ℕ) (g : ℂ → MetricField)
    (hol : ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => g u.1 u.2 i j) (0, 0))
    (symm : ∀ᶠ u in 𝓝 ((0 : ℂ), (0 : Point)), ∀ i j, g u.1 u.2 i j = g u.1 u.2 j i)
    (unit : (g 0 0).det ≠ 0)
    (mark : ∀ i j, jetTrunc N (fun e => g e 0 i j) = metricOver (JetAlgebra N) i j) :
    ∃ (χ ψ : ℂ × Point → Point),
      AnalyticAt ℂ χ (0, 0) ∧ AnalyticAt ℂ ψ (0, 0) ∧
      (∀ᶠ e in 𝓝 (0 : ℂ), χ (e, 0) = 0 ∧ ψ (e, 0) = 0 ∧
        HasFDerivAt (fun x => χ (e, x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
        HasFDerivAt (fun x => ψ (e, x)) (ContinuousLinearMap.id ℂ Point) 0) ∧
      (∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ψ (z.1, χ z) = z.2 ∧ χ (z.1, ψ z) = z.2) ∧
      (∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)),
        let γ := fun t : ℂ => χ (z.1, t • z.2)
        HasDerivAt (deriv γ) (fun m => -(∑ a : Index, ∑ b : Index,
          connection (g z.1) (ordinaryMetricInverse (g z.1)) (χ z) a b m *
            deriv γ 1 a * deriv γ 1 b)) 1) ∧
      let G := fun e => pullback (fun x => χ (e, x)) (g e)
      (∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => G z.1 z.2 i j) (0, 0)) ∧
      FormalNormalMetric.IsMarkedMetric (finiteSpatialMetricTaylor N G) ∧
      FormalNormalMetric.GeodesicNormal (finiteSpatialMetricTaylor N G) := by
  obtain ⟨d, r, χ, ψ, U, V, hd, hr, ou, u0, ov, v0, aχ, aψ, left, right, markψ, geo⟩ :=
    rawMetricNormalDevelopment g hol unit
  let D := Metric.ball (0 : ℂ) d ×ˢ Metric.ball (0 : Point) r
  let G := fun e => pullback (fun x => χ (e, x)) (g e)
  have inD : ((0 : ℂ), (0 : Point)) ∈ D := ⟨Metric.mem_ball_self hd, Metric.mem_ball_self hr⟩
  have c0 := (geo 0 inD.1).1
  have init : ∀ᶠ e in 𝓝 (0 : ℂ), χ (e, 0) = 0 ∧ ψ (e, 0) = 0 ∧
      HasFDerivAt (fun x => χ (e, x)) (ContinuousLinearMap.id ℂ Point) 0 ∧
      HasFDerivAt (fun x => ψ (e, x)) (ContinuousLinearMap.id ℂ Point) 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hd, markψ] with e he hp
    exact ⟨(geo e he).1, hp.1, (geo e he).2.1, hp.2⟩
  have inverse : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ψ (z.1, χ z) = z.2 ∧ χ (z.1, ψ z) = z.2 := by
    filter_upwards [ou.mem_nhds u0, ov.mem_nhds v0] with z hu hv
    exact ⟨left z hu, right z hv⟩
  have nearD : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), z ∈ D :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).mem_nhds inD
  have radial : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)),
      let γ := fun t : ℂ => χ (z.1, t • z.2)
      HasDerivAt (deriv γ) (fun m => -(∑ a : Index, ∑ b : Index,
        connection (g z.1) (ordinaryMetricInverse (g z.1)) (χ z) a b m *
          deriv γ 1 a * deriv γ 1 b)) 1 := by
    filter_upwards [nearD] with z hz
    simpa only [one_smul] using (geo z.1 hz.1).2.2 z.2 1 (by simpa only [one_smul] using hz.2)
  have holG : ∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => G z.1 z.2 i j) (0, 0) :=
    jointEvaluationPullback χ g 0 0 (aχ _ inD) (by simpa only [c0] using hol)
  have gram (e : ℂ) (he : e ∈ Metric.ball (0 : ℂ) d) : G e 0 = g e 0 := by
    have j : jacobian (fun x => χ (e, x)) 0 = 1 := by
      unfold jacobian
      rw [(geo e he).2.1.fderiv]
      exact LinearMap.toMatrix'_id
    simp only [G, pullback, j, (geo e he).1, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have unitG : (G 0 0).det ≠ 0 := by rw [gram _ inD.1]; exact unit
  have nearUnit := (AnalyticMatrixInverse.analyticAt_det
    (fun z : ℂ × Point => G z.1 z.2) holG).continuousAt.eventually_ne unitG
  have nearHol : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)),
      ∀ i j, AnalyticAt ℂ (fun u : ℂ × Point => g u.1 u.2 i j) z :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j => (hol i j).eventually_analyticAt
  have sourceT : Tendsto (fun z : ℂ × Point => (z.1, χ z)) (𝓝 (0, 0)) (𝓝 (0, 0)) := by
    simpa only [c0] using (analyticAt_fst.prod (aχ _ inD)).continuousAt.tendsto
  have symmG : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ∀ i j, G z.1 z.2 i j = G z.1 z.2 j i :=
    (sourceT.eventually symm).mono fun z hz =>
      ActualNonlinearMetricPullback.pullback_symmetric_at (fun x => χ (z.1, x)) (g z.1) z.2 hz
  have radialG : ∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), (G z.1 z.2).det ≠ 0 ∧
      ∀ m : Index, (∑ a : Index, ∑ b : Index,
        connection (G z.1) (ordinaryMetricInverse (G z.1)) z.2 a b m * z.2 a * z.2 b) = 0 := by
    filter_upwards [nearD, nearUnit, radial, sourceT.eventually nearHol,
      sourceT.eventually symm.eventually_nhds] with z hz hnd hgeo hg hs
    have pointSlice {x : Point} : AnalyticAt ℂ (fun y : Point => (z.1, y)) x :=
      analyticAt_const.prod analyticAt_id
    have holχ : AnalyticAt ℂ (fun x => χ (z.1, x)) z.2 := (aχ z hz).comp pointSlice
    have holg (i j : Index) : AnalyticAt ℂ (fun x => g z.1 x i j) (χ z) := (hg i j).comp pointSlice
    have symmg : ∀ᶠ y in 𝓝 (χ z), ∀ i j, g z.1 y i j = g z.1 y j i :=
      (pointSlice (x := χ z)).continuousAt.tendsto.eventually hs
    exact ⟨hnd, radialConnection_of_geodesic _ _ _ holχ holg symmg hnd hgeo⟩
  refine ⟨χ, ψ, aχ _ inD, aψ _ v0, init, inverse, radial, holG, ?_⟩
  apply finiteSpatialMetricTaylor_markedNormal N G holG symmG radialG
  intro i j
  have nearAmp : ∀ᶠ e in 𝓝 (0 : ℂ), e ∈ Metric.ball (0 : ℂ) d := Metric.ball_mem_nhds 0 hd
  have sameMark : (fun e => G e 0 i j) =ᶠ[𝓝 (0 : ℂ)] (fun e => g e 0 i j) :=
    nearAmp.mono fun e he => congrArg (fun M : Matrix Index Index ℂ => M i j) (gram e he)
  exact (jetTrunc_congr_germ N sameMark).trans (mark i j)


end FiniteMarkedNormalDevelopment

/-- Develop the jointly analytic raw metric in the marked frame (`finiteMarkedNormalDevelopment`). -/
theorem S_6_2_finite_marked_normal_development_v1
    (rawMetricNormalDevelopment : T_6_2_raw_metric_normal_development)
    (jointEvaluationPullback : T_6_2_joint_evaluation_pullback)
    (finiteSpatialMetricTaylor_markedNormal : T_6_3_finite_spatial_metric_taylor_marked_normal) :
    T_6_2_finite_marked_normal_development :=
  S_6_2_finite_marked_normal_development_v1.finiteMarkedNormalDevelopment rawMetricNormalDevelopment jointEvaluationPullback finiteSpatialMetricTaylor_markedNormal

end ProjectiveTwistorEinsteinGerms.Cards
