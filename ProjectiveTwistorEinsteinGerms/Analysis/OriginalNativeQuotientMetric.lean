module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeQuotientCoordinates

/-!
Original-input local quotient metric. The actual six native maps and their
genuine inverse are constructed upstream, rather than assumed here. All
analyticity, admissibility, native kernel and metric conclusions use positive
smaller balls in the original Point/Column norms and the SAME Cartan chart.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNativeQuotientMetric

open FixedTangent PlaneWaves SpinConnectionAlgebra MetricFrameOperations Matrix
open ActualGroupedAnalyticRecordSpace OriginalCartanTransport OriginalNativeCartanChart
open OriginalNativeCartanForms OriginalNativeVerticalBasicness OriginalNativeSpatialIsomorphisms
open OriginalNativeCartanCoframe
open OriginalNativeSixVerticalGenerators OriginalNativeSixFlowChart
open OriginalNativeCompositeMetricPullback OriginalNativeHorizontalMetricPullback
open OriginalHorizontalCartanSlice OriginalHorizontalCartanMetric OriginalNativeQuotientCoordinates
open ActualBilinearMetricDerivative
open scoped Topology

variable {A R M : ℝ} {X₀ : Record R}

theorem actualMetric_nondegenerate (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (x : Point) (h : ‖1 - sliceTheta C x‖ < (1 / 2 : ℝ)) (u : Point)
    (hu : ∀ v : Point, pair (actualMetric C x) u v = 0) : u = 0 := by
  funext p
  have hp := hu (actualInverse C x *ᵥ Pi.single p (1 : ℂ))
  rw [pair_eq_dot, Matrix.mulVec_mulVec, actualMetric_mul_inverse C x h,
    Matrix.one_mulVec] at hp
  simpa only [dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply] using hp

theorem quotient_kernel_iff (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (q : Column → Point) (y : Column)
    (hSurj : Function.Surjective (fderiv ℂ q y))
    (hSmall : ‖1 - sliceTheta C (q y)‖ < (1 / 2 : ℝ))
    (hRad : ∀ u : Column, (∀ v : Column, nativeMetric C y u v = 0) ↔ theta C y u = 0)
    (hMetric : ∀ u v : Column, nativeMetric C y u v =
      pair (actualMetric C (q y)) (fderiv ℂ q y u) (fderiv ℂ q y v))
    (u : Column) : fderiv ℂ q y u = 0 ↔ theta C y u = 0 := by
  constructor
  · intro hu
    apply (hRad u).mp
    intro v
    rw [hMetric u v, hu]
    simp only [pair, Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero]
  · intro hu
    apply actualMetric_nondegenerate C (q y) hSmall
    intro w
    obtain ⟨v, rfl⟩ := hSurj w
    rw [← hMetric u v]
    exact (hRad u).mpr hu v

/-- Actual local quotient coordinates and the existing nondegenerate four-metric,
from only the original record input. This does not assert curvature/anchor
recovery, bounded-family uniformity, or the complete Proposition 4.1. -/
theorem exists_original_native_quotient_metric
    (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C ∧ ∃ r ρ : ℝ, 0 < r ∧ r ≤ C.radius ∧ 0 < ρ ∧ ρ ≤ C.radius ∧
      (∀ z ∈ Metric.ball (0 : Point) ρ,
        (∀ a b : Index, AnalyticAt ℂ (fun w => actualMetric C w a b) z) ∧
        (actualMetric C z).det ≠ 0 ∧ actualMetric C z * actualInverse C z = 1 ∧
        actualInverse C z * actualMetric C z = 1) ∧
      ∃ (Φ : VerticalIndex → Column × ℂ → Column) (ε : ℝ), 0 < ε ∧
        ∃ e : OpenPartialHomeomorph Column Column,
          (∀ x, e x = composite Φ verticalOrder x) ∧ e 0 = 0 ∧
          (0 : Column) ∈ e.source ∧ (0 : Column) ∈ e.target ∧ quotientMap e 0 = 0 ∧
          (∀ x ∈ e.source, quotientMap e (e x) = thetaProjection x) ∧
          ∃ σ δ : ℝ, 0 < σ ∧ 0 < δ ∧
            (∀ x ∈ Metric.ball (0 : Column) σ, x ∈ e.source ∧ Admissible Φ ε verticalOrder x) ∧
            AnalyticOnNhd ℂ e.symm (Metric.ball (0 : Column) δ) ∧
            AnalyticOnNhd ℂ (quotientMap e) (Metric.ball (0 : Column) δ) ∧
            ∀ y ∈ Metric.ball (0 : Column) δ,
              y ∈ e.target ∧ y ∈ Metric.ball (0 : Column) r ∧
              e.symm y ∈ Metric.ball (0 : Column) σ ∧ quotientMap e y ∈ Metric.ball (0 : Point) ρ ∧
              Function.Surjective (fderiv ℂ (quotientMap e) y) ∧
              (∀ u : Column, fderiv ℂ (quotientMap e) y u = 0 ↔ theta C y u = 0) ∧
              ∀ u v : Column, nativeMetric C y u v =
                pair (actualMetric C (quotientMap e y))
                  (fderiv ℂ (quotientMap e) y u) (fderiv ℂ (quotientMap e) y v) := by
  obtain ⟨C, hConstructed, hC, r, hr, hrC, hRank, Φ, ε, hε, hSix, _hFD,
    e, hApply, hEZero, hs, ht, hInv, hLeft, _hRight, σ, τ, hσ, hτ, hSource, hTarget⟩ :=
    exists_original_native_six_solution_chart R M hR hM X₀ hX₀
  obtain ⟨ρ, hρ, hρC, _hSliceA, hSlice⟩ := exists_slice_inverse C
  have hInvZero : e.symm 0 = 0 := by
    have h := e.left_inv hs
    rw [hEZero] at h
    exact h
  have hQZero : quotientMap e 0 = 0 := by
    simp only [quotientMap, hInvZero, map_zero]
  have hQAnalytic := quotient_analyticAt e 0 hInv
  have hBack : ∀ᶠ y in nhds (0 : Column), quotientMap e y ∈ Metric.ball (0 : Point) ρ :=
    hQAnalytic.continuousAt (by rw [hQZero]; exact Metric.ball_mem_nhds 0 hρ)
  have hNear : ∀ᶠ y in nhds (0 : Column),
      y ∈ Metric.ball (0 : Column) τ ∧ AnalyticAt ℂ e.symm y ∧
        quotientMap e y ∈ Metric.ball (0 : Point) ρ := by
    filter_upwards [Metric.ball_mem_nhds (0 : Column) hτ, hInv.eventually_analyticAt, hBack]
      with y hy hIy hQy
    exact ⟨hy, hIy, hQy⟩
  obtain ⟨δ, hδ, hDomain⟩ := Metric.eventually_nhds_iff.mp hNear
  have hA := fun s => (hSix s).1
  have hODE := fun s y hy => ((hSix s).2.2 y hy).2.1
  have hMetric := fun s y hy => ((hSix s).2.2 y hy).2.2.1
  refine ⟨C, hConstructed, hC, r, ρ, hr, hrC, hρ, hρC, ?_, Φ, ε, hε,
    e, hApply, hEZero, hs, ht, hQZero, (fun x hx => quotient_on_chart e x hx),
    σ, δ, hσ, hδ, (fun x hx => ⟨(hSource x hx).1, (hSource x hx).2.1⟩),
    (fun y hy => (hDomain hy).2.1),
    (fun y hy => quotient_analyticAt e y (hDomain hy).2.1), ?_⟩
  · intro z hz
    have hzC := Metric.ball_subset_ball hρC hz
    have hSmall := (hSlice z hz).1
    exact ⟨(fun a b => analyticAt_actualMetric_entry C z hzC a b),
      actualMetric_det_ne_zero C z hSmall, actualMetric_mul_inverse C z hSmall,
      actualInverse_mul_metric C z hSmall⟩
  · intro y hy
    have hDy := hDomain hy
    have hTy := hTarget y hDy.1
    have hSx := hSource (e.symm y) hTy.2.1
    have hEA : AnalyticAt ℂ e (e.symm y) := by
      have heq : (e : Column → Column) = composite Φ verticalOrder := funext hApply
      rw [heq]
      exact analyticAt_composite_of_admissible Φ ε hA verticalOrder (e.symm y) hSx.2.1
    have hSurj := quotient_fderiv_surjective e y hTy.1 hEA.differentiableAt hDy.2.1.differentiableAt
    have hPull (u v : Column) : nativeMetric C (e (e.symm y))
        (fderiv ℂ e (e.symm y) u) (fderiv ℂ e (e.symm y) v) =
          pair (actualMetric C (thetaProjection (e.symm y))) (thetaProjection u) (thetaProjection v) := by
      have heq : (e : Column → Column) = composite Φ verticalOrder := funext hApply
      rw [heq]
      exact metric_pullback_to_actualMetric C Φ ε hA hODE hMetric verticalOrder
        (e.symm y) hSx.2.1 u v
    have hDescent := metric_descent_at C e y hTy.1 hEA.differentiableAt hDy.2.1.differentiableAt hPull
    exact ⟨hTy.1, hTy.2.2, hTy.2.1, hDy.2.2, hSurj,
      (fun u => quotient_kernel_iff C (quotientMap e) y hSurj (hSlice _ hDy.2.2).1
        (hRank y hTy.2.2).2.2 hDescent u), hDescent⟩

end ProjectiveTwistorEinsteinGerms.OriginalNativeQuotientMetric
