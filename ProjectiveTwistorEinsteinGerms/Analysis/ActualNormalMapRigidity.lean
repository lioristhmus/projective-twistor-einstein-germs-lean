module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialStateNeighborhood
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGeodesicLocalUniqueness

/-!
An arbitrary actual analytic marked isometry between radial normal metrics is
the identity germ. Common-interval containment and the actual ODE are derived;
the original-chart wrapper separately supplies all normal-metric hypotheses.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualNormalMapRigidity

open FixedTangent PlaneWaves CoordinateFields ActualNonlinearMetricPullback
open ActualMetricCovariantSlotCommutator ActualIsometryGeodesicLaw
open ActualNormalIsometryRadialODE ActualRadialStateNeighborhood
open ActualGeodesicLocalUniqueness Filter Set
open scoped Topology

theorem unit_norm_real_time (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖(s : ℂ)‖ ≤ 1 := by
  simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2

/-- The ordinary analytic normal-metric rigidity theorem. The zero-connection
and radial hypotheses are actual coefficients, not a geodesic-preservation witness. -/
theorem normal_map_identity (F : Point → Point) (g h : MetricField)
    (hF : AnalyticAt ℂ F 0) (hF0 : F 0 = 0)
    (hFD : HasFDerivAt F (ContinuousLinearMap.id ℂ Point) 0)
    (hg : ∀ p q, AnalyticAt ℂ (fun x => g x p q) 0)
    (hh : ∀ p q, AnalyticAt ℂ (fun x => h x p q) 0)
    (hdg : (g 0).det ≠ 0) (hdh : (h 0).det ≠ 0)
    (hsh : ∀ᶠ x in 𝓝 (0 : Point), ∀ p q, h x p q = h x q p)
    (hzero_g : ∀ a b p, connection g (ordinaryMetricInverse g) 0 a b p = 0)
    (hzero_h : ∀ a b p, connection h (ordinaryMetricInverse h) 0 a b p = 0)
    (hRg : ∀ᶠ x in 𝓝 (0 : Point), connectionAcceleration g x x = 0)
    (hRh : ∀ᶠ x in 𝓝 (0 : Point), connectionAcceleration h x x = 0)
    (he : g =ᶠ[𝓝 (0 : Point)] pullback F h) :
    F =ᶠ[𝓝 (0 : Point)] (fun x => x) := by
  have htF : Tendsto F (𝓝 (0 : Point)) (𝓝 (0 : Point)) := by
    simpa only [hF0] using hF.continuousAt.tendsto
  have hAg : ∀ᶠ x in 𝓝 (0 : Point), (g x).det ≠ 0 :=
    (AnalyticMatrixInverse.analyticAt_det g hg).continuousAt.eventually_ne hdg
  have hAh : ∀ᶠ x in 𝓝 (0 : Point), ∀ p q, AnalyticAt ℂ (fun y => h y p q) x :=
    eventually_all.mpr (fun p => eventually_all.mpr (fun q => (hh p q).eventually_analyticAt))
  have hEh : ∀ᶠ x in 𝓝 (0 : Point), ∀ᶠ y in 𝓝 x, ∀ p q, h y p q = h y q p :=
    eventually_eventually_nhds.mpr hsh
  have hE : ∀ᶠ x in 𝓝 (0 : Point), g =ᶠ[𝓝 x] pullback F h :=
    eventually_eventually_nhds.mpr he
  have hlocal : ∀ᶠ x in 𝓝 (0 : Point),
      AnalyticAt ℂ F x ∧ (g x).det ≠ 0 ∧ (g =ᶠ[𝓝 x] pullback F h) ∧
      (∀ p q, AnalyticAt ℂ (fun y => h y p q) (F x)) ∧
      (∀ᶠ y in 𝓝 (F x), ∀ p q, h y p q = h y q p) ∧
      connectionAcceleration g x x = 0 ∧ connectionAcceleration h x x = 0 := by
    filter_upwards [hF.eventually_analyticAt, hAg, hE, htF.eventually hAh,
      htF.eventually hEh, hRg, hRh] with x hFx hgx hEx hhx hsx hRgx hRhx
    exact ⟨hFx, hgx, hEx, hhx, hsx, hRgx, hRhx⟩
  obtain ⟨K, r, hr, hL⟩ := exists_state_ball_lipschitz h (0 : Point × Point) hh hdh
  have hJ0 : jacobian F 0 = 1 := by
    unfold jacobian
    rw [hFD.fderiv]
    exact LinearMap.toMatrix'_id
  filter_upwards [eventually_unit_radial hlocal, eventually_radial_state_mem F hF hF0 r hr,
    eventually_radial_pair_mem r hr] with v hloc hmemF hmemQ
  let f : ℝ → Point × Point := fun s => stateLift F ((s : ℂ) • v, v)
  let q : ℝ → Point × Point := fun s => ((s : ℂ) • v, v)
  have hfD (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt f (geodesicVectorField h (f s)) s := by
    have hc := hloc (s : ℂ) (unit_norm_real_time s hs)
    have hz := source_radial_zero g v (s : ℂ) hzero_g hc.2.2.2.2.2.1
    have hd := isometry_radial_ODE F g h v (s : ℂ) hc.1 hc.2.2.2.1
      hc.2.2.2.2.1 hc.2.1 hc.2.2.1 hz
    simpa only [mul_one, one_smul, f, stateLift] using
      AnalyticLinearODE.hasDerivAt_real_complex_line
        (fun t : ℂ => (F (t • v), (jacobian F (t • v)).mulVec v))
        1 s (geodesicVectorField h (f s)) (by simpa only [mul_one, f, stateLift] using! hd)
  have hqD (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      HasDerivAt q (geodesicVectorField h (q s)) s := by
    have hc := hloc (s : ℂ) (unit_norm_real_time s hs)
    have hz := source_radial_zero h v (s : ℂ) hzero_h hc.2.2.2.2.2.2
    have hd : HasDerivAt (fun t : ℂ => (t • v, v)) (v, (0 : Point)) (s : ℂ) :=
      (ActualGeodesicAcceleration.radial_parameter_derivative v (s : ℂ)).prodMk
        (hasDerivAt_const (s : ℂ) v)
    have hreal := AnalyticLinearODE.hasDerivAt_real_complex_line
      (fun t : ℂ => (t • v, v)) 1 s (v, (0 : Point)) (by simpa only [mul_one] using hd)
    simpa only [mul_one, one_smul, q, geodesicVectorField, hz, neg_zero] using hreal
  have hinit : f 0 = q 0 := by
    simp only [f, q, stateLift, Complex.ofReal_zero, zero_smul, hF0, hJ0, Matrix.one_mulVec]
  have hcompare := trajectories_eq_on_Icc h (0 : Point × Point) K r 0 1 f q hL
    (fun s hs => (hfD s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hqD s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hfD s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    (fun s hs => (hqD s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    (fun s hs => hmemF (s : ℂ) (unit_norm_real_time s ⟨hs.1, hs.2.le⟩))
    (fun s hs => hmemQ (s : ℂ) (unit_norm_real_time s ⟨hs.1, hs.2.le⟩)) hinit
  have hp := congrArg Prod.fst (hcompare 1 ⟨zero_le_one, le_rfl⟩)
  simpa only [f, q, stateLift, Complex.ofReal_one, one_smul] using hp

end ProjectiveTwistorEinsteinGerms.ActualNormalMapRigidity
