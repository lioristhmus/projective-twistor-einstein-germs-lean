module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeFiniteMetricPreservation
public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMarkedOperatorInverse

/-!
The actual spatial differential of the constructed native solution is a
two-sided unit on a smaller joint domain. Its genuine surjectivity, finite
metric preservation and the exact radical characterization give both
directions of vertical-kernel transport. No inverse or transport is assumed
in the original-input endpoint.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNativeSpatialIsomorphisms

open FixedTangent PlaneWaves SpinConnectionAlgebra
open ActualGroupedAnalyticRecordSpace OriginalCartanTransport OriginalNativeCartanChart
open OriginalNativeCartanCoframe OriginalNativeCartanInverse OriginalNativeCartanForms
open OriginalNativeVerticalBasicness OriginalNativeFiniteMetricPreservation AnalyticLocalFlow
open scoped Topology

variable {A R M : ℝ} {X₀ : Record R}

def spatialDerivative (Φ : Column × ℂ → Column) (y : Column × ℂ) : End :=
  (fderiv ℂ Φ y).comp (ContinuousLinearMap.inl ℂ Column ℂ)

theorem spatialDerivative_apply (Φ : Column × ℂ → Column) (y : Column × ℂ) (u : Column) :
    spatialDerivative Φ y u = fderiv ℂ Φ y (u, 0) := rfl

theorem spatialDerivative_eq_partial (Φ : Column × ℂ → Column) (y : Column × ℂ)
    (hΦ : DifferentiableAt ℂ Φ y) :
    spatialDerivative Φ y = fderiv ℂ (fun q => Φ (q, y.2)) y.1 := by
  apply ContinuousLinearMap.ext
  intro u
  exact (spatial_fderiv_apply Φ y hΦ u).symm

theorem analyticOnNhd_spatialDerivative (Φ : Column × ℂ → Column) (q₀ : Column) (δ : ℝ)
    (hΦ : AnalyticOnNhd ℂ Φ (Metric.ball (q₀, 0) δ)) :
    AnalyticOnNhd ℂ (spatialDerivative Φ) (Metric.ball (q₀, 0) δ) := by
  intro y hy
  let L := (ContinuousLinearMap.compL ℂ Column (Column × ℂ) Column).flip
    (ContinuousLinearMap.inl ℂ Column ℂ)
  exact (L.analyticAt (fderiv ℂ Φ y)).comp (f := fderiv ℂ Φ) (hΦ.fderiv y hy)

/-- A genuine inverse of the actual initial-point differential on one smaller joint ball. -/
theorem exists_spatial_inverse_radius (Φ : Column × ℂ → Column) (q₀ : Column)
    (δ : ℝ) (hδ : 0 < δ) (hΦ : AnalyticOnNhd ℂ Φ (Metric.ball (q₀, 0) δ))
    (hInit : ∀ u : Column, fderiv ℂ Φ (q₀, 0) (u, 0) = u) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ δ ∧
      AnalyticOnNhd ℂ (fun y => Ring.inverse (spatialDerivative Φ y))
        (Metric.ball (q₀, 0) ε) ∧
      ∀ y ∈ Metric.ball (q₀, 0) ε,
        ‖1 - spatialDerivative Φ y‖ < (1 / 2 : ℝ) ∧
        spatialDerivative Φ y * Ring.inverse (spatialDerivative Φ y) = 1 ∧
        Ring.inverse (spatialDerivative Φ y) * spatialDerivative Φ y = 1 ∧
        Function.Surjective (spatialDerivative Φ y) ∧
        ‖spatialDerivative Φ y‖ ≤ 2 ∧ ‖Ring.inverse (spatialDerivative Φ y)‖ ≤ 2 := by
  have hA := analyticOnNhd_spatialDerivative Φ q₀ δ hΦ
  have hMark : spatialDerivative Φ (q₀, 0) = 1 := by
    apply ContinuousLinearMap.ext
    intro u
    exact hInit u
  have hBase : (q₀, (0 : ℂ)) ∈ Metric.ball (q₀, 0) δ := Metric.mem_ball_self hδ
  have hc : ContinuousAt (fun y => ‖1 - spatialDerivative Φ y‖) (q₀, (0 : ℂ)) :=
    (continuousAt_const.sub (hA (q₀, 0) hBase).continuousAt).norm
  have hSmall : ‖1 - spatialDerivative Φ (q₀, 0)‖ < (1 / 2 : ℝ) := by
    rw [hMark, sub_self, norm_zero]
    norm_num
  have hNear := hc.eventually (gt_mem_nhds hSmall)
  obtain ⟨s, hs, hClose⟩ := Metric.eventually_nhds_iff.mp hNear
  let ε := min s δ
  have hε : 0 < ε := lt_min hs hδ
  have hεδ : ε ≤ δ := min_le_right s δ
  have hClose' (y : Column × ℂ) (hy : y ∈ Metric.ball (q₀, 0) ε) :
      ‖1 - spatialDerivative Φ y‖ < (1 / 2 : ℝ) :=
    hClose (Metric.ball_subset_ball (min_le_left s δ) hy)
  refine ⟨ε, hε, hεδ, ?_, ?_⟩
  · intro y hy
    exact AnalyticMarkedOperatorInverse.analyticAt_inverse
      (hA y (Metric.ball_subset_ball hεδ hy)) (hClose' y hy)
  · intro y hy
    have hUnit := AnalyticMarkedOperatorInverse.isUnit_of_near_one _ (hClose' y hy)
    have hLeft := Ring.mul_inverse_cancel (spatialDerivative Φ y) hUnit
    have hRight := Ring.inverse_mul_cancel (spatialDerivative Φ y) hUnit
    have hSurj : Function.Surjective (spatialDerivative Φ y) := by
      intro w
      refine ⟨Ring.inverse (spatialDerivative Φ y) w, ?_⟩
      exact congrArg (fun T : End => T w) hLeft
    exact ⟨hClose' y hy, hLeft, hRight, hSurj,
      AnalyticMarkedOperatorInverse.norm_le_two _ (hClose' y hy),
      AnalyticMarkedOperatorInverse.norm_inverse_le_two _ (hClose' y hy)⟩

/-- A surjective actual metric-preserving differential transports the exact vertical kernel. -/
theorem theta_kernel_iff_of_metric_preservation
    (C : Chart A R M (fun i : Fin 10 => i) X₀) (q p : Column) (T : End)
    (hQ : ∀ u : Column, (∀ v : Column, nativeMetric C q u v = 0) ↔ theta C q u = 0)
    (hP : ∀ u : Column, (∀ v : Column, nativeMetric C p u v = 0) ↔ theta C p u = 0)
    (hSurj : Function.Surjective T)
    (hMetric : ∀ u v : Column, nativeMetric C p (T u) (T v) = nativeMetric C q u v)
    (u : Column) : theta C p (T u) = 0 ↔ theta C q u = 0 := by
  constructor
  · intro hp
    apply (hQ u).mp
    intro v
    rw [← hMetric u v]
    exact (hP (T u)).mpr hp (T v)
  · intro hq
    apply (hP (T u)).mp
    intro v
    obtain ⟨w, rfl⟩ := hSurj v
    rw [hMetric u w]
    exact (hQ u).mpr hq w

/-- The original-input solutions carry actual analytic differential inverses
and exact kernel transport on a single smaller joint domain for each field. -/
theorem exists_original_native_vertical_spatial_isomorphisms
    (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C ∧ ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧
      (∀ x ∈ Metric.ball (0 : Column) r, Function.Surjective (theta C x) ∧
        Module.finrank ℂ (LinearMap.ker (theta C x).toLinearMap) = 6 ∧
        ∀ u : Column, (∀ v : Column, nativeMetric C x u v = 0) ↔ theta C x u = 0) ∧
      ∀ B : Matrix Index Index ℂ, EtaSkew B → ∀ x₀ ∈ Metric.ball (0 : Column) r,
        ∃ (Φ : Column × ℂ → Column) (ε : ℝ), 0 < ε ∧
          AnalyticOnNhd ℂ Φ (Metric.ball (x₀, 0) ε) ∧
          AnalyticOnNhd ℂ (fun y => Ring.inverse (spatialDerivative Φ y))
            (Metric.ball (x₀, 0) ε) ∧
          (∀ q ∈ Metric.ball x₀ ε, Φ (q, 0) = q ∧
            fderiv ℂ (fun p => Φ (p, 0)) q = ContinuousLinearMap.id ℂ Column ∧
            ∀ u : Column, fderiv ℂ Φ (q, 0) (u, 0) = u) ∧
          ∀ y ∈ Metric.ball (x₀, 0) ε,
            Φ y ∈ Metric.ball (0 : Column) r ∧
            HasDerivAt (fun t : ℂ => Φ (y.1, t)) (verticalField C B (Φ y)) y.2 ∧
            (∀ u : Column, HasDerivAt (fun t : ℂ => fderiv ℂ Φ (y.1, t) (u, 0))
              (fderiv ℂ (verticalField C B) (Φ y) (fderiv ℂ Φ y (u, 0))) y.2) ∧
            (∀ u v : Column, nativeMetric C (Φ y) (spatialDerivative Φ y u)
              (spatialDerivative Φ y v) = nativeMetric C y.1 u v) ∧
            ‖1 - spatialDerivative Φ y‖ < (1 / 2 : ℝ) ∧
            spatialDerivative Φ y * Ring.inverse (spatialDerivative Φ y) = 1 ∧
            Ring.inverse (spatialDerivative Φ y) * spatialDerivative Φ y = 1 ∧
            Function.Surjective (spatialDerivative Φ y) ∧
            ‖spatialDerivative Φ y‖ ≤ 2 ∧ ‖Ring.inverse (spatialDerivative Φ y)‖ ≤ 2 ∧
            ∀ u : Column, theta C (Φ y) (spatialDerivative Φ y u) = 0 ↔ theta C y.1 u = 0 := by
  obtain ⟨C, hConstructed, hC, r, hr, hrC, hRank, hSolutions⟩ :=
    exists_original_vertical_metric_preserving_solutions R M hR hM X₀ hX₀
  refine ⟨C, hConstructed, hC, r, hr, hrC, hRank, ?_⟩
  intro B hB x₀ hx₀
  obtain ⟨Φ, δ, hδ, hΦ, hInit, hSol⟩ := hSolutions B hB x₀ hx₀
  obtain ⟨ε, hε, hεδ, hInv, hGood⟩ := exists_spatial_inverse_radius Φ x₀ δ hδ hΦ
    (hInit x₀ (Metric.mem_ball_self hδ)).2.2
  refine ⟨Φ, ε, hε, (fun y hy => hΦ y (Metric.ball_subset_ball hεδ hy)), hInv,
    (fun q hq => hInit q (Metric.ball_subset_ball hεδ hq)), ?_⟩
  intro y hy
  have hyδ := Metric.ball_subset_ball hεδ hy
  have hs := hSol y hyδ
  have hqNorm : ‖y.1 - x₀‖ < δ :=
    (norm_fst_le (y - (x₀, (0 : ℂ)))).trans_lt
      (show ‖y - (x₀, (0 : ℂ))‖ < δ from by simpa only [Metric.mem_ball, dist_eq_norm] using hyδ)
  have hqδ : y.1 ∈ Metric.ball x₀ δ := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hqNorm
  have hqSource := (hSol (y.1, 0) (zero_section_mem_ball x₀ y.1 δ hqδ)).1
  rw [(hInit y.1 hqδ).1] at hqSource
  have hg := hGood y hy
  have hMetric (u v : Column) : nativeMetric C (Φ y) (spatialDerivative Φ y u)
      (spatialDerivative Φ y v) = nativeMetric C y.1 u v := hs.2.2.2 u v
  refine ⟨hs.1, hs.2.1, hs.2.2.1, hMetric, hg.1, hg.2.1, hg.2.2.1,
    hg.2.2.2.1, hg.2.2.2.2.1, hg.2.2.2.2.2, ?_⟩
  exact theta_kernel_iff_of_metric_preservation C y.1 (Φ y) (spatialDerivative Φ y)
    (hRank y.1 hqSource).2.2 (hRank (Φ y) hs.1).2.2 hg.2.2.2.1 hMetric

end ProjectiveTwistorEinsteinGerms.OriginalNativeSpatialIsomorphisms
