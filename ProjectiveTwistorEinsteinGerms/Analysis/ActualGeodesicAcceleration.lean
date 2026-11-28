module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualGeodesicAcceleration

open FixedTangent PlaneWaves CoordinateFields Filter Matrix
open ActualCoordinateCalculus ActualSpinTaylor
open ActualNonlinearMetricPullback (jacobian pullback)
open ActualRadialNormalBridge GenericAnalyticGeodesic AnalyticRadialLift
open GenericGeodesicVelocityJacobian (Input)
open scoped BigOperators Topology

def hessianAction (χ : Point → Point) (x v : Point) : Point := fun p =>
  ∑ a : Index, ∑ b : Index,
    coordPartial a (fun y => jacobian χ y p b) x * v a * v b

theorem radial_parameter_derivative (v : Point) (t : ℂ) :
    HasDerivAt (fun s : ℂ => s • v) v t := by
  simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const v

theorem radial_curve_derivative (χ : Point → Point) (v : Point) (t : ℂ)
    (hχ : DifferentiableAt ℂ χ (t • v)) :
    HasDerivAt (fun s : ℂ => χ (s • v)) (jacobian χ (t • v) *ᵥ v) t := by
  have hd := hχ.hasFDerivAt.comp_hasDerivAt t (radial_parameter_derivative v t)
  exact hd.congr_deriv (LinearMap.toMatrix'_mulVec (fderiv ℂ χ (t • v)).toLinearMap v).symm

theorem radial_scalar_derivative (f : Point → ℂ) (v : Point) (t : ℂ)
    (hf : DifferentiableAt ℂ f (t • v)) :
    HasDerivAt (fun s : ℂ => f (s • v))
      (∑ a : Index, coordPartial a f (t • v) * v a) t := by
  have hd := hf.hasFDerivAt.comp_hasDerivAt t (radial_parameter_derivative v t)
  apply hd.congr_deriv
  rw [clm_apply_coordinate_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [coordPartial_eq_fderiv f (t • v) hf a]

theorem radial_velocity_derivative (χ : Point → Point) (v : Point) (p : Index)
    (hχ : AnalyticAt ℂ χ v) :
    HasDerivAt (fun t : ℂ => (jacobian χ (t • v) *ᵥ v) p)
      (hessianAction χ v v p) 1 := by
  have hd (b : Index) :=
    (radial_scalar_derivative (fun y => jacobian χ y p b) v 1
      (by simpa only [one_smul] using
        (jacobian_analytic_at χ v hχ p b).differentiableAt)).mul_const (v b)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => hd b)
  apply hsum.congr_deriv
  simp only [one_smul, hessianAction, Finset.sum_mul]
  exact Finset.sum_comm

theorem acceleration_scale {P : Type*} (g : P → MetricField) (q : P)
    (x v : Point) (c : ℂ) :
    acceleration g q x (c • v) = (c * c) • acceleration g q x v := by
  funext p
  simp only [acceleration, Pi.smul_apply, smul_eq_mul, mul_neg]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem rescaled_time_derivative (h t : ℂ) :
    HasDerivAt (fun s : ℂ => (s / 2) * h) (h / 2) t := by
  apply (((hasDerivAt_id t).div_const (2 : ℂ)).mul_const h).congr_deriv
  ring

variable {P : Type*}

theorem rescaled_ODE (g : P → MetricField) (q : P) (v : Point)
    (X V : Input P → Point) (h t : ℂ)
    (hX : HasDerivAt (fun s : ℂ => X ((q, v), s))
      (V ((q, v), (t / 2) * h)) ((t / 2) * h))
    (hV : HasDerivAt (fun s : ℂ => V ((q, v), s))
      (acceleration g q (X ((q, v), (t / 2) * h))
        (V ((q, v), (t / 2) * h))) ((t / 2) * h)) :
    HasDerivAt (fun s : ℂ => X ((q, v), (s / 2) * h))
      ((h / 2) • V ((q, v), (t / 2) * h)) t ∧
    HasDerivAt (fun s : ℂ => V ((q, v), (s / 2) * h))
      ((h / 2) • acceleration g q (X ((q, v), (t / 2) * h))
        (V ((q, v), (t / 2) * h))) t := by
  have hdX := HasDerivAt.scomp (𝕜 := ℂ) (𝕜' := ℂ)
    (g₁ := fun s : ℂ => X ((q, v), s)) (h := fun s : ℂ => (s / 2) * h)
    t hX (rescaled_time_derivative h t)
  have hdV := HasDerivAt.scomp (𝕜 := ℂ) (𝕜' := ℂ)
    (g₁ := fun s : ℂ => V ((q, v), s)) (h := fun s : ℂ => (s / 2) * h)
    t hV (rescaled_time_derivative h t)
  exact ⟨hdX, hdV⟩

variable [NormedAddCommGroup P]

/-- The genuine second derivative is obtained from the SAME ODE and curve germ.
No acceleration or normality equation is an added hypothesis. -/
theorem equation_of_same_geodesic (g : P → MetricField) (q₀ : P)
    (r : ℝ) (h : ℂ) (hhr : h ∈ Metric.ball (0 : ℂ) r)
    (E : Point ≃ₗ[ℂ] Point) (X V : Input P → Point) (χ : Point → Point)
    (hχ : AnalyticAt ℂ χ 0)
    (hχX : ∀ x, χ x = X ((q₀, h⁻¹ • E x), h))
    (hODE : ∀ y ∈ Metric.ball ((q₀, (0 : Point)), (0 : ℂ)) r,
      HasDerivAt (fun s : ℂ => X (y.1, s)) (V y) y.2 ∧
      HasDerivAt (fun s : ℂ => V (y.1, s))
        (acceleration g y.1.1 (X y) (V y)) y.2)
    (hscale : ∀ t : ℂ, ‖t‖ ≤ 1 → ∀ (q : P) (v : Point) (s : ℂ),
      ((q, t • v), s) ∈ Metric.ball ((q₀, (0 : Point)), (0 : ℂ)) r →
      ((q, v), t * s) ∈ Metric.ball ((q₀, (0 : Point)), (0 : ℂ)) r →
      X ((q, t • v), s) = X ((q, v), t * s)) :
    ∀ᶠ ξ in 𝓝 (0 : Point), ∀ p : Index,
      hessianAction χ ξ ξ p =
        acceleration g q₀ (χ ξ) (jacobian χ ξ *ᵥ ξ) p := by
  have hT : Tendsto (fun z : Point × ℂ => z.2 • z.1)
      (𝓝 ((0 : Point), (1 : ℂ))) (𝓝 (0 : Point)) := by
    have hc : Continuous (fun z : Point × ℂ => z.2 • z.1) :=
      continuous_snd.smul continuous_fst
    simpa only [smul_zero] using
      (hc.continuousAt (x := ((0 : Point), (1 : ℂ)))).tendsto
  have hA := (hT.eventually hχ.eventually_analyticAt).curry_nhds
  have hdom := (radial_scaling_domain q₀ r h hhr E).curry_nhds
  have hcur := radial_curve_germ q₀ r h hhr E X χ hχX hscale
  filter_upwards [hA, hdom, hcur] with ξ hAξ hdomξ hcurξ
  let c : ℂ := h / 2
  let Y : ℂ → Point := fun t => X ((q₀, launchVelocity E h ξ), (t / 2) * h)
  let Z : ℂ → Point := fun t => V ((q₀, launchVelocity E h ξ), (t / 2) * h)
  have hD : ∀ᶠ t in 𝓝 (1 : ℂ),
      HasDerivAt Y (c • Z t) t ∧
      HasDerivAt Z (c • acceleration g q₀ (Y t) (Z t)) t := by
    filter_upwards [hdomξ] with t ht
    have ho := hODE (rightInput q₀ E h (ξ, t)) ht.2.1
    exact rescaled_ODE g q₀ (launchVelocity E h ξ) X V h t ho.1 ho.2
  have hvel : (fun t : ℂ => jacobian χ (t • ξ) *ᵥ ξ) =ᶠ[𝓝 (1 : ℂ)]
      (fun t => c • Z t) := by
    filter_upwards [hAξ, hD, hcurξ.deriv] with t ht hdt he
    exact (radial_curve_derivative χ ξ t ht.differentiableAt).deriv.symm.trans
      (he.trans hdt.1.deriv)
  have hχξ : AnalyticAt ℂ χ ξ := by
    simpa only [one_smul] using hAξ.self_of_nhds
  have hv : jacobian χ ξ *ᵥ ξ = c • Z 1 := by
    simpa only [one_smul] using hvel.self_of_nhds
  have hy : χ ξ = Y 1 := by
    simpa only [one_smul] using hcurξ.self_of_nhds
  intro p
  have hp := (ContinuousLinearMap.proj p : Point →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt 1
    (hD.self_of_nhds.2.const_smul c)
  have hproj : (fun t : ℂ => (jacobian χ (t • ξ) *ᵥ ξ) p) =ᶠ[𝓝 (1 : ℂ)]
      (fun t => (c • Z t) p) :=
    hvel.mono (fun _ he => congrArg (fun v : Point => v p) he)
  have hsecond : hessianAction χ ξ ξ p =
      (c • (c • acceleration g q₀ (Y 1) (Z 1))) p :=
    (radial_velocity_derivative χ ξ p hχξ).unique (hp.congr_of_eventuallyEq hproj)
  calc
    hessianAction χ ξ ξ p = (c • (c • acceleration g q₀ (Y 1) (Z 1))) p := hsecond
    _ = acceleration g q₀ (χ ξ) (jacobian χ ξ *ᵥ ξ) p := by
      rw [hv, hy, acceleration_scale, smul_smul]

end ProjectiveTwistorEinsteinGerms.ActualGeodesicAcceleration
