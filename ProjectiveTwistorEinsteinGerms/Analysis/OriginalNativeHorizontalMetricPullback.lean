module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeCompositeMetricPullback
public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalHorizontalCartanMetric

/-!
The horizontal pullback is the EXISTING actualMetric of the SAME original
ten-chart. This identifies the metric in the actual six-flow coordinates;
the inverse-coordinate quotient map is a subsequent theorem.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNativeHorizontalMetricPullback

open FixedTangent PlaneWaves SpinConnectionAlgebra MetricFrameOperations
open ActualGroupedAnalyticRecordSpace OriginalCartanTransport OriginalNativeCartanChart
open OriginalNativeCartanForms OriginalIndexSpinTenCoefficientBasisR1
open OriginalNativeVerticalBasicness OriginalNativeSpatialIsomorphisms
open OriginalNativeSixVerticalGenerators OriginalNativeSixFlowChart
open OriginalNativeCompositeMetricPullback OriginalHorizontalCartanSlice OriginalHorizontalCartanMetric
open ActualBilinearMetricDerivative
open scoped Topology BigOperators

theorem horizontalProjection_eq_embedding (x : Column) :
    horizontalProjection x = embedding (thetaProjection x) := by
  funext k
  obtain ⟨i, rfl⟩ := tenSlotEquiv.surjective k
  rw [embedding_apply, Equiv.symm_apply_apply]
  cases i with
  | inl a =>
    change horizontalProjection x (tenSlotEquiv (Sum.inl a)) = x (tenSlotEquiv (Sum.inl a))
    simp [horizontalProjection, Pi.single_apply]
  | inr s =>
    change horizontalProjection x (tenSlotEquiv (Sum.inr s)) = 0
    simp [horizontalProjection]

theorem operatorMatrix_mulVec (T : Point →L[ℂ] Point) (v : Point) :
    Matrix.mulVec (operatorMatrix T) v = T v := LinearMap.toMatrix'_mulVec T.toLinearMap v

variable {A R M : ℝ} {X₀ : Record R}

theorem actualMetric_pair (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x u v : Point) :
    pair (actualMetric C x) u v = pair metric (sliceTheta C x u) (sliceTheta C x v) := by
  rw [pair_eq_dot, actualMetric, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_transpose_mulVec, operatorMatrix_mulVec, dotProduct_comm,
    operatorMatrix_mulVec, ← pair_eq_dot]

theorem nativeMetric_embedding (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x u v : Point) :
    nativeMetric C (embedding x) (embedding u) (embedding v) = pair (actualMetric C x) u v := by
  rw [actualMetric_pair]
  rfl

theorem horizontal_metric_pullback (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x u v : Column) :
    nativeMetric C (horizontalProjection x) (horizontalProjection u) (horizontalProjection v) =
      pair (actualMetric C (thetaProjection x)) (thetaProjection u) (thetaProjection v) := by
  simp only [horizontalProjection_eq_embedding, nativeMetric_embedding]

/-- Full actual pullback, on the actual admissibility domain, to the already
constructed original four-metric. No descent witness is assumed. -/
theorem metric_pullback_to_actualMetric (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (Φ : VerticalIndex → Column × ℂ → Column) (ε : ℝ)
    (hA : ∀ s, AnalyticOnNhd ℂ (Φ s) (Metric.ball (0, 0) ε))
    (hODE : ∀ s y, y ∈ Metric.ball (0, 0) ε →
      HasDerivAt (fun t : ℂ => Φ s (y.1, t)) (verticalField C (generator s) (Φ s y)) y.2)
    (hMetric : ∀ s y, y ∈ Metric.ball (0, 0) ε → ∀ u v : Column,
      nativeMetric C (Φ s y) (spatialDerivative (Φ s) y u) (spatialDerivative (Φ s) y v) =
        nativeMetric C y.1 u v)
    (ss : List VerticalIndex) (x : Column) (hx : Admissible Φ ε ss x) (u v : Column) :
    nativeMetric C (composite Φ ss x) (fderiv ℂ (composite Φ ss) x u)
      (fderiv ℂ (composite Φ ss) x v) =
      pair (actualMetric C (thetaProjection x)) (thetaProjection u) (thetaProjection v) := by
  exact (metric_pullback_composite C Φ ε hA hODE hMetric ss x hx u v).trans
    (horizontal_metric_pullback C x u v)

end ProjectiveTwistorEinsteinGerms.OriginalNativeHorizontalMetricPullback
