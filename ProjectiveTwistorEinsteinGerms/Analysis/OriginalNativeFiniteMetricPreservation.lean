module

public import ProjectiveTwistorEinsteinGerms.Analysis.OriginalNativeVerticalSolutions
public import Mathlib.Analysis.Calculus.MeanValue

/-!
Finite preservation of the actual native covariant metric by the constructed
native vertical solutions. Both spatial derivative slots are differentiated.
Constancy on the complex time ball follows from the derived zero derivative.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.OriginalNativeFiniteMetricPreservation

open FixedTangent PlaneWaves SpinConnectionAlgebra MetricFrameOperations
open ActualGroupedAnalyticRecordSpace OriginalCartanTransport OriginalNativeCartanChart
open OriginalNativeCartanCoframe OriginalNativeCartanInverse OriginalNativeCartanForms
open OriginalNativeCartanStructure OriginalConstantBasisDataJacobiR1
open ActualBilinearMetricDerivative OriginalNativeVerticalBasicness
open OriginalNativeVerticalSolutions
open Matrix
open scoped Topology

variable {A R M : ℝ} {X₀ : Record R}

theorem theta_transport_derivative (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (B : Matrix Index Index ℂ) (Φ : Column × ℂ → Column) (y : Column × ℂ) (u : Column)
    (hx : Φ y ∈ Metric.ball 0 C.radius)
    (hODE : HasDerivAt (fun t : ℂ => Φ (y.1, t)) (verticalField C B (Φ y)) y.2)
    (hVar : HasDerivAt (fun t : ℂ => fderiv ℂ Φ (y.1, t) (u, 0))
      (fderiv ℂ (verticalField C B) (Φ y) (fderiv ℂ Φ y (u, 0))) y.2)
    (hLie : ∀ w : Column, lieTheta C (verticalField C B) (Φ y) w =
      -matrixAction B (theta C (Φ y) w)) :
    HasDerivAt (fun t : ℂ => theta C (Φ (y.1, t)) (fderiv ℂ Φ (y.1, t) (u, 0)))
      (-(B *ᵥ (theta C (Φ y) (fderiv ℂ Φ y (u, 0))))) y.2 := by
  have hθ := (analyticAt_theta C (Φ y) hx).differentiableAt.hasFDerivAt.comp_hasDerivAt y.2 hODE
  have hd := hθ.clm_apply hVar
  have hs := hLie (fderiv ℂ Φ y (u, 0))
  change (fderiv ℂ (theta C) (Φ y) (verticalField C B (Φ y))) (fderiv ℂ Φ y (u, 0)) +
    theta C (Φ y) (fderiv ℂ (verticalField C B) (Φ y) (fderiv ℂ Φ y (u, 0))) =
      -matrixAction B (theta C (Φ y) (fderiv ℂ Φ y (u, 0))) at hs
  simpa only [Function.comp_def, matrixAction_eq_mulVec] using hd.congr_deriv hs

theorem hasDerivAt_pullback_metric_zero (C : Chart A R M (fun i : Fin 10 => i) X₀)
    (B : Matrix Index Index ℂ) (hB : EtaSkew B) (Φ : Column × ℂ → Column)
    (y : Column × ℂ) (u v : Column) (hx : Φ y ∈ Metric.ball 0 C.radius)
    (hODE : HasDerivAt (fun t : ℂ => Φ (y.1, t)) (verticalField C B (Φ y)) y.2)
    (hVar : ∀ w : Column, HasDerivAt (fun t : ℂ => fderiv ℂ Φ (y.1, t) (w, 0))
      (fderiv ℂ (verticalField C B) (Φ y) (fderiv ℂ Φ y (w, 0))) y.2)
    (hLie : ∀ w : Column, lieTheta C (verticalField C B) (Φ y) w =
      -matrixAction B (theta C (Φ y) w)) :
    HasDerivAt (fun t : ℂ => nativeMetric C (Φ (y.1, t))
      (fderiv ℂ Φ (y.1, t) (u, 0)) (fderiv ℂ Φ (y.1, t) (v, 0))) 0 y.2 := by
  have hu := theta_transport_derivative C B Φ y u hx hODE (hVar u) hLie
  have hv := theta_transport_derivative C B Φ y v hx hODE (hVar v) hLie
  have hd := (pairCLM metric).hasDerivAt_of_bilinear (fun _ => hu) (fun _ => hv)
  let a := theta C (Φ y) (fderiv ℂ Φ y (u, 0))
  let b := theta C (Φ y) (fderiv ℂ Φ y (v, 0))
  have hZero : pair metric a (-(B *ᵥ b)) + pair metric (-(B *ᵥ a)) b = 0 := by
    calc
      _ = -(pair metric (B *ᵥ a) b + pair metric a (B *ᵥ b)) := by
        rw [pair_neg_right, pair_neg_left]
        abel
      _ = 0 := by rw [eta_skew_pair B hB a b, neg_zero]
  have hd' : HasDerivAt (fun t : ℂ => nativeMetric C (Φ (y.1, t))
      (fderiv ℂ Φ (y.1, t) (u, 0)) (fderiv ℂ Φ (y.1, t) (v, 0)))
      (pair metric a (-(B *ᵥ b)) + pair metric (-(B *ᵥ a)) b) y.2 := by
    simpa only [nativeMetric, pairCLM_apply, a, b] using hd
  exact hd'.congr_deriv hZero

/-- Constancy of the actual pullback tensor on the whole constructed time ball. -/
theorem metric_preserved_on_solution_domain
    (C : Chart A R M (fun i : Fin 10 => i) X₀) (Φ : Column × ℂ → Column)
    (x₀ : Column) (δ : ℝ) (hδ : 0 < δ)
    (hInit : ∀ q ∈ Metric.ball x₀ δ, Φ (q, 0) = q)
    (hJInit : ∀ q ∈ Metric.ball x₀ δ, ∀ u : Column, fderiv ℂ Φ (q, 0) (u, 0) = u)
    (hD : ∀ y ∈ Metric.ball (x₀, 0) δ, ∀ u v : Column,
      HasDerivAt (fun t : ℂ => nativeMetric C (Φ (y.1, t))
        (fderiv ℂ Φ (y.1, t) (u, 0)) (fderiv ℂ Φ (y.1, t) (v, 0))) 0 y.2)
    (y : Column × ℂ) (hy : y ∈ Metric.ball (x₀, 0) δ) (u v : Column) :
    nativeMetric C (Φ y) (fderiv ℂ Φ y (u, 0)) (fderiv ℂ Φ y (v, 0)) =
      nativeMetric C y.1 u v := by
  have hyNorm : ‖y - (x₀, (0 : ℂ))‖ < δ := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy
  have hqNorm : ‖y.1 - x₀‖ < δ := (norm_fst_le (y - (x₀, (0 : ℂ)))).trans_lt hyNorm
  have ht : y.2 ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    exact (norm_snd_le (y - (x₀, (0 : ℂ)))).trans_lt hyNorm
  have hq : y.1 ∈ Metric.ball x₀ δ := by
    simpa only [Metric.mem_ball, dist_eq_norm] using hqNorm
  have hPair (t : ℂ) (ht : t ∈ Metric.ball 0 δ) : (y.1, t) ∈ Metric.ball (x₀, 0) δ := by
    have htNorm : ‖t - 0‖ < δ := by simpa only [Metric.mem_ball, dist_eq_norm] using ht
    rw [Metric.mem_ball, dist_eq_norm]
    change max ‖y.1 - x₀‖ ‖t - 0‖ < δ
    exact max_lt_iff.mpr ⟨hqNorm, htNorm⟩
  let g : ℂ → ℂ := fun t => nativeMetric C (Φ (y.1, t))
    (fderiv ℂ Φ (y.1, t) (u, 0)) (fderiv ℂ Φ (y.1, t) (v, 0))
  have hg (t : ℂ) (ht : t ∈ Metric.ball 0 δ) : HasDerivAt g 0 t := hD (y.1, t) (hPair t ht) u v
  have hConst : g y.2 = g 0 := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) δ).isPreconnected
    (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hg t ht).deriv) ht (Metric.mem_ball_self hδ)
  change nativeMetric C (Φ y) (fderiv ℂ Φ y (u, 0)) (fderiv ℂ Φ y (v, 0)) =
    nativeMetric C (Φ (y.1, 0)) (fderiv ℂ Φ (y.1, 0) (u, 0))
      (fderiv ℂ Φ (y.1, 0) (v, 0)) at hConst
  rw [hInit y.1 hq, hJInit y.1 hq u, hJInit y.1 hq v] at hConst
  exact hConst

/-- Constructed finite-time preservation of the native metric from only the
original input conditions; the quotient is a later, separate construction. -/
theorem exists_original_vertical_metric_preserving_solutions
    (R M : ℝ) (hR : 0 < R) (hM : 0 ≤ M) (X₀ : Record R) (hX₀ : ‖X₀‖ ≤ M) :
    ∃ C : Chart horizontalBudget R M (fun i : Fin 10 => i) X₀,
      Constructed C ∧ HasCoframe C ∧ ∃ r : ℝ, 0 < r ∧ r ≤ C.radius ∧
      (∀ x ∈ Metric.ball (0 : Column) r, Function.Surjective (theta C x) ∧
        Module.finrank ℂ (LinearMap.ker (theta C x).toLinearMap) = 6 ∧
        ∀ u : Column, (∀ v : Column, nativeMetric C x u v = 0) ↔ theta C x u = 0) ∧
      ∀ B : Matrix Index Index ℂ, EtaSkew B → ∀ x₀ ∈ Metric.ball (0 : Column) r,
        ∃ (Φ : Column × ℂ → Column) (δ : ℝ), 0 < δ ∧
          AnalyticOnNhd ℂ Φ (Metric.ball (x₀, 0) δ) ∧
          (∀ q ∈ Metric.ball x₀ δ, Φ (q, 0) = q ∧
            fderiv ℂ (fun p => Φ (p, 0)) q = ContinuousLinearMap.id ℂ Column ∧
            ∀ u : Column, fderiv ℂ Φ (q, 0) (u, 0) = u) ∧
          ∀ y ∈ Metric.ball (x₀, 0) δ,
            Φ y ∈ Metric.ball (0 : Column) r ∧
            HasDerivAt (fun t : ℂ => Φ (y.1, t)) (verticalField C B (Φ y)) y.2 ∧
            (∀ u : Column, HasDerivAt (fun t : ℂ => fderiv ℂ Φ (y.1, t) (u, 0))
              (fderiv ℂ (verticalField C B) (Φ y) (fderiv ℂ Φ y (u, 0))) y.2) ∧
            ∀ u v : Column,
              nativeMetric C (Φ y) (fderiv ℂ Φ y (u, 0)) (fderiv ℂ Φ y (v, 0)) =
                nativeMetric C y.1 u v := by
  obtain ⟨C, hConstructed, hC, r, hr, hrC, hRank, hSolutions⟩ :=
    exists_original_native_vertical_solutions R M hR hM X₀ hX₀
  refine ⟨C, hConstructed, hC, r, hr, hrC, hRank, ?_⟩
  intro B hB x₀ hx₀
  obtain ⟨Φ, δ, hδ, hΦ, hInit, hSol⟩ := hSolutions B hB x₀ hx₀
  have hD : ∀ y ∈ Metric.ball (x₀, 0) δ, ∀ u v : Column,
      HasDerivAt (fun t : ℂ => nativeMetric C (Φ (y.1, t))
        (fderiv ℂ Φ (y.1, t) (u, 0)) (fderiv ℂ Φ (y.1, t) (v, 0))) 0 y.2 := by
    intro y hy u v
    have hs := hSol y hy
    exact hasDerivAt_pullback_metric_zero C B hB Φ y u v
      (Metric.ball_subset_ball hrC hs.1) hs.2.1 hs.2.2.1 hs.2.2.2.2
  refine ⟨Φ, δ, hδ, hΦ, hInit, ?_⟩
  intro y hy
  have hs := hSol y hy
  exact ⟨hs.1, hs.2.1, hs.2.2.1,
    metric_preserved_on_solution_domain C Φ x₀ δ hδ
      (fun q hq => (hInit q hq).1) (fun q hq => (hInit q hq).2.2) hD y hy⟩

end ProjectiveTwistorEinsteinGerms.OriginalNativeFiniteMetricPreservation
