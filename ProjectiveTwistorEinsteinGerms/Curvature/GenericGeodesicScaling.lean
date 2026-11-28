module

public import ProjectiveTwistorEinsteinGerms.Curvature.GenericGeodesicVelocityJacobian
public import Mathlib.Tactic.Ring

/-!
# Velocity/time scaling of the same actual geodesic family

The candidate is the actual path at time t*h, with only its velocity
displacement multiplied by t.  The negative Christoffel contraction is
quadratic in velocity.  An ordinary integral identity and the same-rho
path uniqueness identify this candidate with the path launched at t*v.
No scaling, solution, integrability, or inverse witness is an input.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.GenericGeodesicScaling

open FixedTangent PlaneWaves CoordinateFields GenericAnalyticGeodesic
open AnalyticRadialLift AnalyticNonlinearVolterra AnalyticNonlinearVolterraUniqueness
open GenericGeodesicVelocityJacobian
open scoped BigOperators Topology Interval

def stateScale (t : ℂ) : State →L[ℂ] State :=
  (ContinuousLinearMap.fst ℂ Point Point).prod
    (t • ContinuousLinearMap.snd ℂ Point Point)

def scaledPath (t : ℂ) (f : Path State) : Path State :=
  ⟨fun s => stateScale t (f s), (stateScale t).continuous.comp f.continuous⟩

theorem stateScale_apply (t : ℂ) (w : State) :
    stateScale t w = (w.1, t • w.2) := rfl

theorem norm_stateScale_le (t : ℂ) (ht : ‖t‖ ≤ 1) (w : State) :
    ‖stateScale t w‖ ≤ ‖w‖ := by
  change max ‖w.1‖ ‖t • w.2‖ ≤ max ‖w.1‖ ‖w.2‖
  rw [norm_smul]
  exact max_le_max le_rfl (mul_le_of_le_one_left (norm_nonneg w.2) ht)

theorem norm_scaledPath_le (t : ℂ) (ht : ‖t‖ ≤ 1) (f : Path State) :
    ‖scaledPath t f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro s
  exact (norm_stateScale_le t ht (f s)).trans (f.norm_coe_le_norm s)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
variable (g : P → MetricField)

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
private theorem acceleration_scale (q : P) (x v : Point) (t : ℂ) :
    acceleration g q x (t • v) = (t * t) • acceleration g q x v := by
  funext m
  simp only [acceleration, Pi.smul_apply, smul_eq_mul, mul_neg]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
private theorem translatedVectorField_scale (x₀ : Point) (q : P) (v : Point)
    (t : ℂ) (w : State) :
    translatedVectorField g x₀ ((q, t • v), stateScale t w) =
      t • stateScale t (translatedVectorField g x₀ ((q, v), w)) := by
  apply Prod.ext
  · change t • v + t • w.2 = t • (v + w.2)
    exact (smul_add t v w.2).symm
  · change acceleration g q (x₀ + w.1) (t • v + t • w.2) =
      t • (t • acceleration g q (x₀ + w.1) (v + w.2))
    rw [← smul_add, acceleration_scale, smul_smul]

/-- For nonzero t the explicitly invertible state map commutes with the
ordinary Bochner integral, even without an extra integrability hypothesis.
The t=0 equation is dealt with separately, rather than using this for a
noninjective projection. -/
private theorem integral_stateScale (t : ℂ) (ht : t ≠ 0)
    (f : ℝ → State) (a b : ℝ) :
    (∫ s in a..b, stateScale t (f s)) = stateScale t (∫ s in a..b, f s) := by
  let e : State ≃L[ℂ] State :=
    (ContinuousLinearEquiv.refl ℂ Point).prodCongr
      ((Units.mk0 t ht) • ContinuousLinearEquiv.refl ℂ Point)
  have he (w : State) : e w = stateScale t w := rfl
  simp_rw [← he]
  simp_rw [intervalIntegral, e.integral_comp_comm, map_sub]

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
theorem scaled_path_equation (x₀ : Point) (q : P) (v : Point) (t h : ℂ)
    (f : Path State)
    (hf : Equation (translatedVectorField g x₀) 0 ((q, v), t * h) f) :
    Equation (translatedVectorField g x₀) 0 ((q, t • v), h) (scaledPath t f) := by
  by_cases ht : t = 0
  · subst t
    have hfzero : f = ContinuousMap.const Segment (0 : State) := by
      apply ContinuousMap.ext
      intro s
      simpa only [zero_mul, zero_smul, zero_add, ContinuousMap.const_apply] using hf s
    have hmapzero : scaledPath 0 f = ContinuousMap.const Segment (0 : State) := by
      rw [hfzero]
      apply ContinuousMap.ext
      intro s
      change stateScale 0 (0 : State) = 0
      exact map_zero _
    rw [hmapzero]
    simpa only [zero_smul] using GenericGeodesicStationary.zero_path_equation g x₀ q h
  · intro s
    have he := congrArg (fun w : State => stateScale t w) (hf s)
    simp only [zero_add, map_smul] at he
    change stateScale t (f s) = (0 : State) + h •
      (∫ u in (0 : ℝ)..(s : ℝ),
        translatedVectorField g x₀ ((q, t • v),
          stateScale t (f (Set.projIcc (0 : ℝ) 1 zero_le_one u))))
    rw [zero_add]
    simp_rw [translatedVectorField_scale]
    rw [intervalIntegral.integral_smul, integral_stateScale t ht]
    calc
      _ = (t * h) • stateScale t
          (∫ u in (0 : ℝ)..(s : ℝ), translatedVectorField g x₀
            ((q, v), f (Set.projIcc (0 : ℝ) 1 zero_le_one u))) := he
      _ = _ := by rw [smul_smul, mul_comm h t]

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
theorem scaling_of_local_uniqueness (x₀ : Point) (q : P) (v : Point) (t h : ℂ)
    (ht : ‖t‖ ≤ 1) (Y : Launch P × ℂ → Path State) (U : Launch P × ℂ → State)
    (X V : Launch P × ℂ → Point) (rho : ℝ)
    (hclose : Y ((q, v), t * h) ∈
      Metric.ball (ContinuousMap.const Segment (0 : State)) rho)
    (hEquation : Equation (translatedVectorField g x₀) 0
      ((q, v), t * h) (Y ((q, v), t * h)))
    (hunique : ∀ f ∈ Metric.ball (ContinuousMap.const Segment (0 : State)) rho,
      Equation (translatedVectorField g x₀) 0 ((q, t • v), h) f →
        f = Y ((q, t • v), h))
    (hleft : ∀ s : Segment, Y ((q, t • v), h) s =
      U (AnalyticVolterraCommonBall.timeScale s ((q, t • v), h)))
    (hright : ∀ s : Segment, Y ((q, v), t * h) s =
      U (AnalyticVolterraCommonBall.timeScale s ((q, v), t * h)))
    (hXVleft : (X ((q, t • v), h), V ((q, t • v), h)) =
      (x₀ + (U ((q, t • v), h)).1, t • v + (U ((q, t • v), h)).2))
    (hXVright : (X ((q, v), t * h), V ((q, v), t * h)) =
      (x₀ + (U ((q, v), t * h)).1, v + (U ((q, v), t * h)).2)) :
    Y ((q, t • v), h) = scaledPath t (Y ((q, v), t * h)) ∧
      U ((q, t • v), h) = stateScale t (U ((q, v), t * h)) ∧
      X ((q, t • v), h) = X ((q, v), t * h) ∧
      V ((q, t • v), h) = t • V ((q, v), t * h) := by
  have hnorm : ‖Y ((q, v), t * h)‖ < rho := by
    simpa only [ContinuousMap.const_zero, Metric.mem_ball, dist_zero_right] using! hclose
  have hscaledclose : scaledPath t (Y ((q, v), t * h)) ∈
      Metric.ball (ContinuousMap.const Segment (0 : State)) rho := by
    simpa only [ContinuousMap.const_zero, Metric.mem_ball, dist_zero_right] using!
      (norm_scaledPath_le t ht (Y ((q, v), t * h))).trans_lt hnorm
  have hpath : Y ((q, t • v), h) = scaledPath t (Y ((q, v), t * h)) :=
    (hunique _ hscaledclose (scaled_path_equation g x₀ q v t h _ hEquation)).symm
  let oneSegment : Segment := ⟨1, zero_le_one, le_rfl⟩
  have hleftEnd : Y ((q, t • v), h) oneSegment = U ((q, t • v), h) := by
    simpa only [oneSegment, AnalyticVolterraCommonBall.timeScale,
      Complex.ofReal_one, one_mul] using hleft oneSegment
  have hrightEnd : Y ((q, v), t * h) oneSegment = U ((q, v), t * h) := by
    simpa only [oneSegment, AnalyticVolterraCommonBall.timeScale,
      Complex.ofReal_one, one_mul] using hright oneSegment
  have hU : U ((q, t • v), h) = stateScale t (U ((q, v), t * h)) := by
    calc
      _ = Y ((q, t • v), h) oneSegment := hleftEnd.symm
      _ = scaledPath t (Y ((q, v), t * h)) oneSegment :=
        congrArg (fun f : Path State => f oneSegment) hpath
      _ = stateScale t (Y ((q, v), t * h) oneSegment) := rfl
      _ = _ := congrArg (fun w : State => stateScale t w) hrightEnd
  have hXleft := congrArg Prod.fst hXVleft
  have hXright := congrArg Prod.fst hXVright
  have hVleft := congrArg Prod.snd hXVleft
  have hVright := congrArg Prod.snd hXVright
  have hX : X ((q, t • v), h) = X ((q, v), t * h) := by
    calc
      _ = x₀ + (U ((q, t • v), h)).1 := hXleft
      _ = x₀ + (U ((q, v), t * h)).1 := by rw [hU]; rfl
      _ = _ := hXright.symm
  have hV : V ((q, t • v), h) = t • V ((q, v), t * h) := by
    calc
      _ = t • v + (U ((q, t • v), h)).2 := hVleft
      _ = t • v + t • (U ((q, v), t * h)).2 := by rw [hU]; rfl
      _ = t • (v + (U ((q, v), t * h)).2) := (smul_add _ _ _).symm
      _ = _ := congrArg (fun w : Point => t • w) hVright.symm
  exact ⟨hpath, hU, hX, hV⟩

variable [CompleteSpace P]

/-- The same actual family, radii, path data, stationarity and velocity
Jacobian are retained, with the derived complex velocity/time scaling. -/
theorem exists_scaling_geodesic_family (q₀ : P) (x₀ : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) (q₀, x₀))
    (hdet : (g q₀ x₀).det ≠ 0) :
    ∃ (Y : Input P → Path State) (U : Input P → State) (X V : Input P → Point)
      (r rho : ℝ), 0 < r ∧ 0 < rho ∧
      AnalyticOnNhd ℂ Y (Metric.ball ((q₀, (0 : Point)), 0) r) ∧
      AnalyticOnNhd ℂ U (Metric.ball ((q₀, (0 : Point)), 0) r) ∧
      AnalyticOnNhd ℂ X (Metric.ball ((q₀, (0 : Point)), 0) r) ∧
      AnalyticOnNhd ℂ V (Metric.ball ((q₀, (0 : Point)), 0) r) ∧
      (∀ y ∈ Metric.ball ((q₀, (0 : Point)), 0) r,
        Y y ∈ Metric.ball (ContinuousMap.const Segment (0 : State)) rho ∧
        Equation (translatedVectorField g x₀) 0 y (Y y) ∧
        (∀ s : Segment, Y y s = U (AnalyticVolterraCommonBall.timeScale s y)) ∧
        (X y, V y) = (x₀ + (U y).1, y.1.2 + (U y).2) ∧
        (∀ s : Segment,
          (x₀ + (Y y s).1, y.1.2 + (Y y s).2) =
            (X (AnalyticVolterraCommonBall.timeScale s y),
              V (AnalyticVolterraCommonBall.timeScale s y)) ∧
          (g y.1.1 (x₀ + (Y y s).1)).det ≠ 0) ∧
        (g y.1.1 (X y)).det ≠ 0 ∧
        U (y.1, 0) = 0 ∧ X (y.1, 0) = x₀ ∧ V (y.1, 0) = y.1.2 ∧
        HasDerivAt (fun zeta : ℂ => X (y.1, zeta)) (V y) y.2 ∧
        HasDerivAt (fun zeta : ℂ => V (y.1, zeta))
          (acceleration g y.1.1 (X y) (V y)) y.2 ∧
        (∀ f ∈ Metric.ball (ContinuousMap.const Segment (0 : State)) rho,
          Equation (translatedVectorField g x₀) 0 y f → f = Y y) ∧
        (y.1.2 = 0 → Y y = ContinuousMap.const Segment (0 : State) ∧
          U y = 0 ∧ X y = x₀ ∧ V y = 0)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r, ∀ w : Point,
        fderiv ℂ (fun v : Point => V ((q₀, v), z)) 0 w = w ∧
        fderiv ℂ (fun v : Point => X ((q₀, v), z)) 0 w = z • w) ∧
      ∀ (t : ℂ), ‖t‖ ≤ 1 → ∀ (q : P) (v : Point) (h : ℂ),
        ((q, t • v), h) ∈ Metric.ball ((q₀, (0 : Point)), 0) r →
        ((q, v), t * h) ∈ Metric.ball ((q₀, (0 : Point)), 0) r →
        Y ((q, t • v), h) = scaledPath t (Y ((q, v), t * h)) ∧
        U ((q, t • v), h) = stateScale t (U ((q, v), t * h)) ∧
        X ((q, t • v), h) = X ((q, v), t * h) ∧
        V ((q, t • v), h) = t • V ((q, v), t * h) := by
  obtain ⟨Y, U, X, V, r, rho, hr, hrho, hY, hU, hX, hV, hprop, hjac⟩ :=
    GenericGeodesicVelocityJacobian.exists_geodesic_family_with_velocity_jacobian g q₀ x₀ hg hdet
  refine ⟨Y, U, X, V, r, rho, hr, hrho, hY, hU, hX, hV, hprop, hjac, ?_⟩
  intro t ht q v h hleft hright
  rcases hprop ((q, t • v), h) hleft with
    ⟨_hclose, _hEquation, hscaleLeft, hXVleft, _hpath, _hnd,
      _hU0, _hX0, _hV0, _hDX, _hDV, hunique, _hstationary⟩
  rcases hprop ((q, v), t * h) hright with
    ⟨hclose, hEquation, hscaleRight, hXVright, _hpathRight, _hndRight,
      _hU0Right, _hX0Right, _hV0Right, _hDXRight, _hDVRight, _huniqueRight, _hstationaryRight⟩
  exact scaling_of_local_uniqueness g x₀ q v t h ht Y U X V rho
    hclose hEquation hunique hscaleLeft hscaleRight hXVleft hXVright

end ProjectiveTwistorEinsteinGerms.GenericGeodesicScaling
