module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualMarkedMetricTaylor
public import ProjectiveTwistorEinsteinGerms.Curvature.CoordinateFields

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualNonlinearMetricPullback

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature ActualSpinTaylor Filter
open ActualMarkedMetricTaylor (matrixTaylor)
open scoped BigOperators Topology

/-- Target rows and source columns of the SAME actual derivative. -/
def jacobian (χ : Point → Point) (x : Point) : Matrix Index Index ℂ :=
  LinearMap.toMatrix' (fderiv ℂ χ x).toLinearMap

theorem jacobian_apply (χ : Point → Point) (x : Point) (a i : Index) :
    jacobian χ x a i = fderiv ℂ χ x (Pi.single i (1 : ℂ)) a := rfl

theorem jacobian_analytic (χ : Point → Point) (hχ : AnalyticAt ℂ χ 0) (a i : Index) :
    AnalyticAt ℂ (fun x => jacobian χ x a i) 0 := by
  change AnalyticAt ℂ (fun x => fderiv ℂ χ x (Pi.single i (1 : ℂ)) a) 0
  obtain ⟨p, r, hp⟩ := hχ
  exact (((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).comp
    (ContinuousLinearMap.apply ℂ Point (Pi.single i (1 : ℂ)))).comp_hasFPowerSeriesOnBall
      hp.fderiv).analyticAt

theorem jacobian_origin (χ : Point → Point) (E : Point ≃ₗ[ℂ] Point)
    (hD : HasFDerivAt χ E.toContinuousLinearEquiv.toContinuousLinearMap 0) :
    jacobian χ 0 = ActualMarkedMetricTaylor.frameMatrix E := by
  exact congrArg (fun L : Point →L[ℂ] Point => LinearMap.toMatrix' L.toLinearMap) hD.fderiv

/-- The actual nonlinear pullback; no conjugation or prescribed inverse is inserted. -/
def pullback (χ : Point → Point) (g : MetricField) : MetricField :=
  fun x => (jacobian χ x).transpose * g (χ x) * jacobian χ x

theorem pullback_analytic (χ : Point → Point) (hχ : AnalyticAt ℂ χ 0)
    (g : MetricField) (x₀ : Point) (hχ0 : χ 0 = x₀)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) x₀) :
    ∀ i j, AnalyticAt ℂ (fun x => pullback χ g x i j) 0 := by
  intro i j
  change AnalyticAt ℂ (fun x => ∑ b : Index,
    (∑ a : Index, jacobian χ x a i * g (χ x) a b) * jacobian χ x b j) 0
  apply Finset.analyticAt_fun_sum
  intro b _
  apply AnalyticAt.fun_mul _ (jacobian_analytic χ hχ b j)
  apply Finset.analyticAt_fun_sum
  intro a _
  exact (jacobian_analytic χ hχ a i).fun_mul ((hg a b).comp_of_eq hχ hχ0)

theorem pullback_origin (χ : Point → Point) (g : MetricField) (x₀ : Point)
    (E : Point ≃ₗ[ℂ] Point) (hχ0 : χ 0 = x₀)
    (hD : HasFDerivAt χ E.toContinuousLinearEquiv.toContinuousLinearMap 0)
    (hGram : (ActualMarkedMetricTaylor.frameMatrix E).transpose * g x₀ *
      ActualMarkedMetricTaylor.frameMatrix E = FixedTangent.metric) :
    pullback χ g 0 = FixedTangent.metric := by
  change (jacobian χ 0).transpose * g (χ 0) * jacobian χ 0 = _
  rw [hχ0, jacobian_origin χ E hD]
  exact hGram

theorem pullback_symmetric_at (χ : Point → Point) (g : MetricField) (x : Point)
    (hs : ∀ a b, g (χ x) a b = g (χ x) b a) :
    ∀ i j, pullback χ g x i j = pullback χ g x j i := by
  have hg : (g (χ x)).transpose = g (χ x) := by
    ext a b
    exact hs b a
  have ht : (pullback χ g x).transpose = pullback χ g x := by
    simp only [pullback, Matrix.transpose_mul, Matrix.transpose_transpose, hg, Matrix.mul_assoc]
  intro i j
  exact congrArg (fun M : Matrix Index Index ℂ => M j i) ht

theorem pullback_symmetric_germ (χ : Point → Point) (hχ : AnalyticAt ℂ χ 0)
    (g : MetricField) (x₀ : Point) (hχ0 : χ 0 = x₀)
    (hs : ∀ᶠ x in 𝓝 x₀, ∀ a b, g x a b = g x b a) :
    ∀ᶠ x in 𝓝 (0 : Point), ∀ i j, pullback χ g x i j = pullback χ g x j i := by
  have ht : Tendsto χ (𝓝 0) (𝓝 x₀) := by
    simpa only [hχ0] using hχ.continuousAt.tendsto
  filter_upwards [ht.eventually hs] with x hx
  exact pullback_symmetric_at χ g x hx

theorem pullback_origin_det_ne_zero (χ : Point → Point) (g : MetricField) (x₀ : Point)
    (E : Point ≃ₗ[ℂ] Point) (hχ0 : χ 0 = x₀)
    (hD : HasFDerivAt χ E.toContinuousLinearEquiv.toContinuousLinearMap 0)
    (hGram : (ActualMarkedMetricTaylor.frameMatrix E).transpose * g x₀ *
      ActualMarkedMetricTaylor.frameMatrix E = FixedTangent.metric) :
    (pullback χ g 0).det ≠ 0 := by
  rw [pullback_origin χ g x₀ E hχ0 hD hGram]
  exact isUnit_iff_ne_zero.mp (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self)

theorem pullback_det_germ (χ : Point → Point) (hχ : AnalyticAt ℂ χ 0)
    (g : MetricField) (x₀ : Point) (E : Point ≃ₗ[ℂ] Point) (hχ0 : χ 0 = x₀)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) x₀)
    (hD : HasFDerivAt χ E.toContinuousLinearEquiv.toContinuousLinearMap 0)
    (hGram : (ActualMarkedMetricTaylor.frameMatrix E).transpose * g x₀ *
      ActualMarkedMetricTaylor.frameMatrix E = FixedTangent.metric) :
    ∀ᶠ x in 𝓝 (0 : Point), (pullback χ g x).det ≠ 0 :=
  ActualMarkedMetricTaylor.determinant_eventually_ne_zero (pullback χ g)
    (pullback_analytic χ hχ g x₀ hχ0 hg) (pullback_origin_det_ne_zero χ g x₀ E hχ0 hD hGram)

theorem pullback_Taylor_marked (χ : Point → Point) (hχ : AnalyticAt ℂ χ 0)
    (g : MetricField) (x₀ : Point) (E : Point ≃ₗ[ℂ] Point) (hχ0 : χ 0 = x₀)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) x₀)
    (hs : ∀ᶠ x in 𝓝 x₀, ∀ a b, g x a b = g x b a)
    (hD : HasFDerivAt χ E.toContinuousLinearEquiv.toContinuousLinearMap 0)
    (hGram : (ActualMarkedMetricTaylor.frameMatrix E).transpose * g x₀ *
      ActualMarkedMetricTaylor.frameMatrix E = FixedTangent.metric) :
    FormalNormalMetric.IsMarkedMetric
      (matrixTaylor (pullback χ g) (pullback_analytic χ hχ g x₀ hχ0 hg)) := by
  refine ⟨ActualMarkedMetricTaylor.matrixTaylor_symmetric _ _
    (pullback_symmetric_germ χ hχ g x₀ hχ0 hs), ?_⟩
  rw [ActualMarkedMetricTaylor.matrixTaylor_value, pullback_origin χ g x₀ E hχ0 hD hGram,
    ActualMarkedMetricTaylor.metricOver_complex]

theorem pullback_Taylor_inverse (χ : Point → Point) (hχ : AnalyticAt ℂ χ 0)
    (g : MetricField) (x₀ : Point) (E : Point ≃ₗ[ℂ] Point) (hχ0 : χ 0 = x₀)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) x₀)
    (hD : HasFDerivAt χ E.toContinuousLinearEquiv.toContinuousLinearMap 0)
    (hGram : (ActualMarkedMetricTaylor.frameMatrix E).transpose * g x₀ *
      ActualMarkedMetricTaylor.frameMatrix E = FixedTangent.metric) :
    matrixTaylor (fun x => (pullback χ g x)⁻¹)
        (fun i j => AnalyticMatrixInverse.analyticAt_inverse_component _
          (pullback_analytic χ hχ g x₀ hχ0 hg)
          (pullback_origin_det_ne_zero χ g x₀ E hχ0 hD hGram) i j) =
      FormalNormalMetric.inverse (matrixTaylor (pullback χ g) (pullback_analytic χ hχ g x₀ hχ0 hg)) :=
  ActualMarkedMetricTaylor.matrixTaylor_inverse (pullback χ g)
    (pullback_analytic χ hχ g x₀ hχ0 hg) (pullback_origin_det_ne_zero χ g x₀ E hχ0 hD hGram)

/-- Finite Koszul uniqueness from torsion symmetry and lowered metric compatibility. -/
theorem lowerConnection_unique (F S : Index → Index → Index → ℂ)
    (hT : ∀ a b c, S a b c = S b a c)
    (hM : ∀ a b c, S a b c + S a c b = F a b c) (a b c : Index) :
    S a b c = lowerConnection F a b c := by
  have h1 := hM a b c
  have h2 := hM b a c
  have h3 := hM c a b
  rw [hT b a c] at h2
  rw [hT c a b, hT c b a] at h3
  unfold lowerConnection
  linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * h2 - (1 / 2 : ℂ) * h3

theorem raisedConnection_unique (H K : Matrix Index Index ℂ) (hi : K * H = 1)
    (F Γ : Index → Index → Index → ℂ)
    (hT : ∀ a b m, Γ a b m = Γ b a m)
    (hM : ∀ a b c, (∑ m : Index, H c m * Γ a b m) +
      (∑ m : Index, H b m * Γ a c m) = F a b c) (a b m : Index) :
    Γ a b m = (K.mulVec (fun c => lowerConnection F a b c)) m := by
  let S := fun a b c => ∑ m : Index, H c m * Γ a b m
  have hS : ∀ a b c, S a b c = lowerConnection F a b c :=
    lowerConnection_unique F S (fun a b c => by
      apply Finset.sum_congr rfl
      intro m _
      rw [hT a b m]) hM
  have hv : H.mulVec (fun m => Γ a b m) = (fun c => lowerConnection F a b c) :=
    funext (fun c => hS a b c)
  have hk := congrArg (fun v : Point => K.mulVec v) hv
  rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec] at hk
  exact congrArg (fun v : Point => v m) hk

theorem actual_connection_unique (g : MetricField) (x : Point) (hd : (g x).det ≠ 0)
    (Γ : Index → Index → Index → ℂ)
    (hT : ∀ a b m, Γ a b m = Γ b a m)
    (hM : ∀ a b c, (∑ m : Index, g x c m * Γ a b m) +
      (∑ m : Index, g x b m * Γ a c m) = metricFirst g x a b c) (a b m : Index) :
    Γ a b m = connection g (fun y => (g y)⁻¹) x a b m :=
  raisedConnection_unique (g x) (g x)⁻¹
    (Matrix.nonsing_inv_mul (g x) (isUnit_iff_ne_zero.mpr hd)) (metricFirst g x) Γ hT hM a b m

end ProjectiveTwistorEinsteinGerms.ActualNonlinearMetricPullback
