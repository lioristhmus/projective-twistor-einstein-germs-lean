module

public import ProjectiveTwistorEinsteinGerms.Cards.Theorems.T_4_1_real_geodesic_hessian
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves Filter Matrix
open scoped Topology BigOperators

theorem S_4_1_real_geodesic_hessian_v1 : T_4_1_real_geodesic_hessian := by
  unfold T_4_1_real_geodesic_hessian
  intro χ Γ x X V hχ hX hODE p
  have hT : Tendsto (fun t : ℝ => (t : ℂ) • x) (𝓝 1) (𝓝 x) := by
    have hc : Continuous (fun t : ℝ => (t : ℂ) • x) :=
      Complex.continuous_ofReal.smul continuous_const
    have h := hc.tendsto 1
    simp only [Complex.ofReal_one, one_smul] at h
    exact h
  have hA : ∀ᶠ t in 𝓝 (1 : ℝ), AnalyticAt ℂ χ (((t : ℝ) : ℂ) • x) :=
    hT.eventually hχ.eventually_analyticAt
  have hcd : ∀ᶠ t in 𝓝 (1 : ℝ), HasDerivAt (fun s : ℝ => χ ((s : ℂ) • x))
      (ActualNonlinearMetricPullback.jacobian χ (((t : ℝ) : ℂ) • x) *ᵥ x) t := by
    filter_upwards [hA] with t ht
    have hg := ActualGeodesicAcceleration.radial_curve_derivative χ x (t : ℂ)
      ht.differentiableAt
    have hh : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id t).ofReal_comp
    exact (hg.scomp t hh).congr_deriv (one_smul ℂ _)
  have hXc : ∀ᶠ t in 𝓝 (1 : ℝ), (fun s : ℝ => χ ((s : ℂ) • x)) =ᶠ[𝓝 t] X :=
    hX.eventually_nhds
  have hVJ : ∀ᶠ t in 𝓝 (1 : ℝ),
      V t = ActualNonlinearMetricPullback.jacobian χ (((t : ℝ) : ℂ) • x) *ᵥ x := by
    filter_upwards [hcd, hXc, hODE] with t hc he ho
    exact ho.1.unique (hc.congr_of_eventuallyEq he.symm)
  have hV1 := hODE.self_of_nhds
  have hVp : HasDerivAt (fun t : ℝ => V t p)
      (-(∑ a : Index, ∑ b : Index, Γ (X 1) a b p * V 1 a * V 1 b)) 1 :=
    (ContinuousLinearMap.proj p : Point →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt 1 hV1.2
  have hH : HasDerivAt
      (fun t : ℝ => (ActualNonlinearMetricPullback.jacobian χ ((t : ℂ) • x) *ᵥ x) p)
      (ActualGeodesicAcceleration.hessianAction χ x x p) 1 := by
    have h := ActualGeodesicAcceleration.radial_velocity_derivative χ x p hχ
    rw [← Complex.ofReal_one] at h
    exact h.comp_ofReal
  have hHV : (fun t : ℝ => V t p) =ᶠ[𝓝 1]
      (fun t : ℝ => (ActualNonlinearMetricPullback.jacobian χ ((t : ℂ) • x) *ᵥ x) p) :=
    hVJ.mono fun t ht => congrArg (fun v : Point => v p) ht
  have heq := hVp.unique (hH.congr_of_eventuallyEq hHV)
  have hX1 : χ x = X 1 := by
    have h := hX.self_of_nhds
    simp only [Complex.ofReal_one, one_smul] at h
    exact h
  have hV1' : V 1 = ActualNonlinearMetricPullback.jacobian χ x *ᵥ x := by
    have h := hVJ.self_of_nhds
    simp only [Complex.ofReal_one, one_smul] at h
    exact h
  rw [← heq, hX1, hV1']

end ProjectiveTwistorEinsteinGerms.Cards
