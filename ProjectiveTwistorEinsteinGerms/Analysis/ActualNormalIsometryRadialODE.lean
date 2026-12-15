module

public import ProjectiveTwistorEinsteinGerms.Analysis.ActualIsometryGeodesicLaw
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualGeodesicAcceleration

/-!
The actual radial image of a metric isometry satisfies the target geodesic ODE.
The zero-time source equation uses its actual zero Christoffel coefficients.
No ODE uniqueness or common-interval containment is asserted here.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.ActualNormalIsometryRadialODE

open FixedTangent PlaneWaves CoordinateFields ActualNonlinearMetricPullback
open ActualCoordinateCalculus ActualMetricCovariantSlotCommutator
open ActualIsometryGeodesicLaw Filter
open scoped BigOperators Topology

def geodesicVectorField (g : MetricField) (z : Point × Point) : Point × Point :=
  (z.2, -connectionAcceleration g z.1 z.2)

theorem analyticAt_geodesicVectorField (g : MetricField) (z : Point × Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun x => g x a b) z.1) (hd : (g z.1).det ≠ 0) :
    AnalyticAt ℂ (geodesicVectorField g) z := by
  refine analyticAt_snd.prod ?_
  apply AnalyticAt.neg
  apply AnalyticAt.pi
  intro p
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  have hc := (ActualMetricCovariantSlotCommutator.analyticAt_connection g z.1 hg hd a b p).comp
    (f := fun y : Point × Point => y.1) analyticAt_fst
  have hv (i : Index) : AnalyticAt ℂ (fun y : Point × Point => y.2 i) z :=
    ((ContinuousLinearMap.proj i : Point →L[ℂ] ℂ).analyticAt z.2).comp analyticAt_snd
  exact (hc.fun_mul (hv a)).fun_mul (hv b)

theorem connectionAcceleration_smul (g : MetricField) (x v : Point) (t : ℂ) :
    connectionAcceleration g x (t • v) = (t * t) • connectionAcceleration g x v := by
  funext p
  simp only [connectionAcceleration, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Radial normality supplies the source equation at nonzero time; the actual
origin connection supplies it at zero, without division by zero. -/
theorem source_radial_zero (g : MetricField) (v : Point) (t : ℂ)
    (hzero : ∀ a b p, connection g (ordinaryMetricInverse g) 0 a b p = 0)
    (hrad : connectionAcceleration g (t • v) (t • v) = 0) :
    connectionAcceleration g (t • v) v = 0 := by
  by_cases ht : t = 0
  · subst t
    funext p
    simp only [zero_smul, connectionAcceleration, hzero, zero_mul, Finset.sum_const_zero,
      Pi.zero_apply]
  · have hs := connectionAcceleration_smul g (t • v) v t
    rw [hrad] at hs
    exact (smul_eq_zero.mp hs.symm).resolve_left (mul_ne_zero ht ht)

theorem radial_jacobian_velocity_derivative (F : Point → Point) (v : Point) (t : ℂ)
    (hF : AnalyticAt ℂ F (t • v)) :
    HasDerivAt (fun s : ℂ => (jacobian F (s • v)).mulVec v)
      (coordinateHessian F (t • v) v) t := by
  have hp (p : Index) :
      HasDerivAt (fun s : ℂ => (jacobian F (s • v)).mulVec v p)
        (coordinateHessian F (t • v) v p) t := by
    have hd (b : Index) :=
      (ActualGeodesicAcceleration.radial_scalar_derivative
        (fun y => jacobian F y p b) v t
        (ActualCoordinateCalculus.jacobian_analytic_at F (t • v) hF p b).differentiableAt).mul_const (v b)
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun b _ => hd b)
    apply hsum.congr_deriv
    simp only [coordinateHessian, Finset.sum_mul]
    exact Finset.sum_comm
  have reconstruct (w : Point) : (∑ p : Index, w p • Pi.single p (1 : ℂ)) = w := by
    funext q
    simp [Finset.sum_apply, Pi.single_apply]
  have hd : HasDerivAt
      (fun s : ℂ => ∑ p : Index, (jacobian F (s • v)).mulVec v p •
        (Pi.single p (1 : ℂ) : Point))
      (∑ p : Index, coordinateHessian F (t • v) v p •
        (Pi.single p (1 : ℂ) : Point)) t :=
    HasDerivAt.fun_sum (u := Finset.univ)
      (fun p _ => (hp p).smul_const (Pi.single p (1 : ℂ) : Point))
  simpa only [reconstruct] using hd

/-- The ODE is derived from the actual isometry equation, rather than supplied
as a geodesic-preservation witness. -/
theorem isometry_radial_ODE (F : Point → Point) (g h : MetricField) (v : Point) (t : ℂ)
    (hF : AnalyticAt ℂ F (t • v))
    (hh : ∀ p q, AnalyticAt ℂ (fun y => h y p q) (F (t • v)))
    (hs : ∀ᶠ y in 𝓝 (F (t • v)), ∀ p q, h y p q = h y q p)
    (hd : (g (t • v)).det ≠ 0) (he : g =ᶠ[𝓝 (t • v)] pullback F h)
    (hsource : connectionAcceleration g (t • v) v = 0) :
    HasDerivAt (fun s : ℂ => (F (s • v), (jacobian F (s • v)).mulVec v))
      (geodesicVectorField h (F (t • v), (jacobian F (t • v)).mulVec v)) t := by
  have ha := isometry_acceleration_law F g h (t • v) v hF hh hs hd he
  rw [hsource, Matrix.mulVec_zero] at ha
  have hH : coordinateHessian F (t • v) v =
      -connectionAcceleration h (F (t • v)) ((jacobian F (t • v)).mulVec v) := by
    exact eq_neg_of_add_eq_zero_left ha.symm
  have hv := radial_jacobian_velocity_derivative F v t hF
  rw [hH] at hv
  exact (ActualGeodesicAcceleration.radial_curve_derivative F v t hF.differentiableAt).prodMk hv

end ProjectiveTwistorEinsteinGerms.ActualNormalIsometryRadialODE
