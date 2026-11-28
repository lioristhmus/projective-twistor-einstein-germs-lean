module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeSixFlowChart

/-!
The actual six-map metric pullback. A primitive solution's full derivative
contains its spatial part AND its time-velocity term. The latter is genuinely
vertical for the original coframe, so both metric slots reduce to the spatial
pullback. The finite-list induction follows the actual composite recursion.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNativeCompositeMetricPullback

open FixedTangent PlaneWaves SpinConnectionAlgebra MetricFrameOperations
open ActualGroupedAnalyticRecordSpace OriginalCartanTransport OriginalNativeCartanChart
open OriginalNativeCartanInverse OriginalNativeCartanForms
open OriginalIndexSpinTenCoefficientBasisR1 OriginalNativeVerticalBasicness
open OriginalNativeSpatialIsomorphisms OriginalNativeSixVerticalGenerators OriginalNativeSixFlowChart
open AnalyticLocalFlow
open scoped Topology

variable {A R M : ℝ} {X₀ : Record R}

/-- This total identity uses the existing Ring.inverse definition unchanged. -/
theorem theta_vertical_total (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (B : Matrix Index Index ℂ) (hB : EtaSkew B) (x : Column) :
    theta C x (verticalField C B x) = 0 := by
  by_cases hUnit : IsUnit (coframe C x)
  · have he := congrArg (fun T : End => T (tenCoordinates 0 B))
      (Ring.mul_inverse_cancel (coframe C x) hUnit)
    change coframe C x (verticalField C B x) = tenCoordinates 0 B at he
    have hs : (theta C x (verticalField C B x), omega C x (verticalField C B x)) = (0, B) := by
      rw [split_apply, he]
      exact tenObject_tenCoordinates 0 B hB
    exact congrArg Prod.fst hs
  · have hi := Ring.inverse_non_unit (coframe C x) hUnit
    simp only [verticalField, inverseCoframe, hi, _root_.zero_apply, map_zero]

theorem joint_fderiv_decomposition (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (B : Matrix Index Index ℂ) (Φ : Column × ℂ → Column) (y : Column × ℂ)
    (hΦ : DifferentiableAt ℂ Φ y)
    (hODE : HasDerivAt (fun t : ℂ => Φ (y.1, t)) (verticalField C B (Φ y)) y.2)
    (u : Column) (t : ℂ) :
    fderiv ℂ Φ y (u, t) = spatialDerivative Φ y u + t • verticalField C B (Φ y) := by
  have hTime := time_fderiv_eq Φ (verticalField C B) y hΦ hODE
  have hArg : (u, t) = (u, 0) + t • ((0 : Column), (1 : ℂ)) := by
    apply Prod.ext <;> simp
  rw [hArg, map_add, map_smul, hTime]
  rfl

theorem theta_joint_fderiv (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (B : Matrix Index Index ℂ) (hB : EtaSkew B) (Φ : Column × ℂ → Column) (y : Column × ℂ)
    (hΦ : DifferentiableAt ℂ Φ y)
    (hODE : HasDerivAt (fun t : ℂ => Φ (y.1, t)) (verticalField C B (Φ y)) y.2)
    (u : Column) (t : ℂ) :
    theta C (Φ y) (fderiv ℂ Φ y (u, t)) = theta C (Φ y) (spatialDerivative Φ y u) := by
  rw [joint_fderiv_decomposition C B Φ y hΦ hODE u t, map_add, map_smul,
    theta_vertical_total C B hB (Φ y), smul_zero, add_zero]

/-- Both initial-point and time terms of the actual parameterized solution are retained. -/
theorem one_step_metric_pullback (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (B : Matrix Index Index ℂ) (hB : EtaSkew B) (Φ : Column × ℂ → Column)
    (p : Column → Column) (t : Column → ℂ) (x : Column)
    (hp : DifferentiableAt ℂ p x) (ht : DifferentiableAt ℂ t x)
    (hΦ : DifferentiableAt ℂ Φ (p x, t x))
    (hODE : HasDerivAt (fun z : ℂ => Φ (p x, z)) (verticalField C B (Φ (p x, t x))) (t x))
    (hMetric : ∀ u v : Column, nativeMetric C (Φ (p x, t x))
      (spatialDerivative Φ (p x, t x) u) (spatialDerivative Φ (p x, t x) v) = nativeMetric C (p x) u v)
    (u v : Column) :
    nativeMetric C (Φ (p x, t x))
      (fderiv ℂ (fun z => Φ (p z, t z)) x u) (fderiv ℂ (fun z => Φ (p z, t z)) x v) =
      nativeMetric C (p x) (fderiv ℂ p x u) (fderiv ℂ p x v) := by
  have hComp := hΦ.hasFDerivAt.comp (f := fun z => (p z, t z)) x
    (hp.hasFDerivAt.prodMk ht.hasFDerivAt)
  have hD (w : Column) : fderiv ℂ (fun z => Φ (p z, t z)) x w =
      fderiv ℂ Φ (p x, t x) (fderiv ℂ p x w, fderiv ℂ t x w) := by
    have h := congrArg (fun L : Column →L[ℂ] Column => L w) hComp.fderiv
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply] using h
  unfold nativeMetric
  rw [hD u, hD v, theta_joint_fderiv C B hB Φ (p x, t x) hΦ hODE,
    theta_joint_fderiv C B hB Φ (p x, t x) hΦ hODE]
  exact hMetric (fderiv ℂ p x u) (fderiv ℂ p x v)

theorem analyticAt_composite_of_admissible
    (Φ : VerticalIndex → Column × ℂ → Column) (ε : ℝ)
    (hA : ∀ s, AnalyticOnNhd ℂ (Φ s) (Metric.ball (0, 0) ε))
    (ss : List VerticalIndex) (x : Column) (hx : Admissible Φ ε ss x) :
    AnalyticAt ℂ (composite Φ ss) x := by
  induction ss with
  | nil => exact horizontalProjection.analyticAt x
  | cons s ss ih =>
    exact (hA s _ hx.2).comp (f := fun z : Column => (composite Φ ss z, z (verticalSlot s)))
      (x := x) ((ih hx.1).prod
        ((ContinuousLinearMap.proj (verticalSlot s) : Column →L[ℂ] ℂ).analyticAt x))

/-- The full six-solution pullback equals the actual horizontal-slice pullback. -/
theorem metric_pullback_composite (C : Chart A R M (fun i : Fin 10 => i) X₀)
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
      nativeMetric C (horizontalProjection x) (horizontalProjection u) (horizontalProjection v) := by
  induction ss generalizing x with
  | nil =>
    change nativeMetric C (horizontalProjection x) (fderiv ℂ (⇑horizontalProjection) x u)
      (fderiv ℂ (⇑horizontalProjection) x v) = _
    rw [show fderiv ℂ (⇑horizontalProjection) x = horizontalProjection from
      horizontalProjection.hasFDerivAt.fderiv]
  | cons s ss ih =>
    have hTail := analyticAt_composite_of_admissible Φ ε hA ss x hx.1
    have hStep := one_step_metric_pullback C (generator s) (generator_etaSkew s) (Φ s)
      (composite Φ ss) (fun z => z (verticalSlot s)) x hTail.differentiableAt
      ((ContinuousLinearMap.proj (verticalSlot s) : Column →L[ℂ] ℂ).analyticAt x).differentiableAt
      (hA s _ hx.2).differentiableAt (hODE s _ hx.2) (hMetric s _ hx.2) u v
    exact hStep.trans (ih x hx.1)

end ProjectiveTwistorEinsteinGerms.OriginalNativeCompositeMetricPullback
