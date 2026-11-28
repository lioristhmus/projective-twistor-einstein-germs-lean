module

public import ProjectiveTwistorEinsteinGerms.Curvature.GenericAnalyticGeodesic

/-!
# Zero launch stationarity of the constructed general metric-germ family

The actual negative Christoffel contraction vanishes at zero velocity.
The explicit constant zero path therefore satisfies the actual integral
equation for every time multiplier and lies in the original state ball.
The constructed family's actual local uniqueness identifies its path and
endpoint with zero. All metric-germ and common-ball data are retained.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.GenericGeodesicStationary

open FixedTangent PlaneWaves CoordinateFields AnalyticRadialLift GenericAnalyticGeodesic
open AnalyticNonlinearVolterra AnalyticNonlinearVolterraUniqueness
open scoped BigOperators Topology

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]
variable (g : P → MetricField)

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
theorem acceleration_zero (q : P) (x : Point) : acceleration g q x 0 = 0 := by
  ext m
  simp only [acceleration, Pi.zero_apply, mul_zero, Finset.sum_const_zero, neg_zero]

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
theorem translatedVectorField_zero (x₀ : Point) (q : P) :
    translatedVectorField g x₀ ((q, 0), (0 : State)) = 0 := by
  change ((0 : Point) + 0, acceleration g q (x₀ + 0) (0 + 0)) = 0
  simp only [add_zero, acceleration_zero]
  apply Prod.ext <;> simp

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
theorem zero_path_equation (x₀ : Point) (q : P) (z : ℂ) :
    Equation (translatedVectorField g x₀) 0 ((q, 0), z)
      (ContinuousMap.const Segment (0 : State)) := by
  intro s
  simp only [ContinuousMap.const_apply, translatedVectorField_zero,
    intervalIntegral.integral_zero, smul_zero, zero_add]

theorem zero_path_mem_state_ball (rho : ℝ) (hrho : 0 < rho) :
    ContinuousMap.const Segment (0 : State) ∈
      Metric.ball (ContinuousMap.const Segment (0 : State)) rho :=
  Metric.mem_ball_self hrho

omit [NormedAddCommGroup P] [NormedSpace ℂ P] in
theorem stationary_of_local_uniqueness (x₀ : Point) (q : P) (z : ℂ)
    (Y : Launch P × ℂ → Path State) (U : Launch P × ℂ → State)
    (X V : Launch P × ℂ → Point) (rho : ℝ) (hrho : 0 < rho)
    (hunique : ∀ f ∈ Metric.ball (ContinuousMap.const Segment (0 : State)) rho,
      Equation (translatedVectorField g x₀) 0 ((q, 0), z) f → f = Y ((q, 0), z))
    (hscale : ∀ s : Segment, Y ((q, 0), z) s =
      U (AnalyticVolterraCommonBall.timeScale s ((q, 0), z)))
    (hXV : (X ((q, 0), z), V ((q, 0), z)) =
      (x₀ + (U ((q, 0), z)).1, (0 : Point) + (U ((q, 0), z)).2)) :
    Y ((q, 0), z) = ContinuousMap.const Segment (0 : State) ∧
      U ((q, 0), z) = 0 ∧ X ((q, 0), z) = x₀ ∧ V ((q, 0), z) = 0 := by
  have hY : Y ((q, 0), z) = ContinuousMap.const Segment (0 : State) :=
    (hunique (ContinuousMap.const Segment (0 : State))
      (zero_path_mem_state_ball rho hrho) (zero_path_equation g x₀ q z)).symm
  let oneSegment : Segment := ⟨1, zero_le_one, le_rfl⟩
  have hone : AnalyticVolterraCommonBall.timeScale oneSegment ((q, (0 : Point)), z) =
      ((q, (0 : Point)), z) := by
    apply Prod.ext
    · rfl
    · change (1 : ℂ) * z = z
      exact one_mul _
  have hU : U ((q, 0), z) = 0 := by
    have hh := hscale oneSegment
    rw [hone, hY, ContinuousMap.const_apply] at hh
    exact hh.symm
  have hX : X ((q, 0), z) = x₀ := by
    have hh := congrArg Prod.fst hXV
    rw [hU] at hh
    simpa only [Prod.fst_zero, add_zero] using hh
  have hV : V ((q, 0), z) = 0 := by
    have hh := congrArg Prod.snd hXV
    rw [hU] at hh
    simpa only [Prod.snd_zero, add_zero] using hh
  exact ⟨hY, hU, hX, hV⟩

variable [CompleteSpace P]

/-- The actual general metric-germ geodesic family with zero-launch
stationarity added on its original common ball and state ball. -/
theorem exists_stationary_geodesic_family (q₀ : P) (x₀ : Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) (q₀, x₀))
    (hdet : (g q₀ x₀).det ≠ 0) :
    ∃ (Y : Launch P × ℂ → Path State) (U : Launch P × ℂ → State)
      (X V : Launch P × ℂ → Point) (r rho : ℝ), 0 < r ∧ 0 < rho ∧
      AnalyticOnNhd ℂ Y (Metric.ball ((q₀, (0 : Point)), 0) r) ∧
      AnalyticOnNhd ℂ U (Metric.ball ((q₀, (0 : Point)), 0) r) ∧
      AnalyticOnNhd ℂ X (Metric.ball ((q₀, (0 : Point)), 0) r) ∧
      AnalyticOnNhd ℂ V (Metric.ball ((q₀, (0 : Point)), 0) r) ∧
      ∀ y ∈ Metric.ball ((q₀, (0 : Point)), 0) r,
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
        U (y.1, 0) = 0 ∧
        X (y.1, 0) = x₀ ∧ V (y.1, 0) = y.1.2 ∧
        HasDerivAt (fun zeta : ℂ => X (y.1, zeta)) (V y) y.2 ∧
        HasDerivAt (fun zeta : ℂ => V (y.1, zeta))
          (acceleration g y.1.1 (X y) (V y)) y.2 ∧
        (∀ f ∈ Metric.ball (ContinuousMap.const Segment (0 : State)) rho,
          Equation (translatedVectorField g x₀) 0 y f → f = Y y) ∧
        (y.1.2 = 0 → Y y = ContinuousMap.const Segment (0 : State) ∧
          U y = 0 ∧ X y = x₀ ∧ V y = 0) := by
  obtain ⟨Y, U, X, V, r, rho, hr, hrho, hY, hU, hX, hV, hprop⟩ :=
    exists_analytic_geodesic g q₀ x₀ 0 hg hdet
  refine ⟨Y, U, X, V, r, rho, hr, hrho, hY, hU, hX, hV, ?_⟩
  intro y hy
  rcases y with ⟨⟨q, v⟩, z⟩
  rcases hprop ((q, v), z) hy with
    ⟨hclose, hEquation, hscale, hXV, hpath, hnondegenerate, hU0, hX0, hV0, hDX, hDV, hunique⟩
  refine ⟨hclose, hEquation, hscale, hXV, hpath, hnondegenerate, hU0, hX0, hV0,
    hDX, hDV, hunique, ?_⟩
  intro hv
  change v = 0 at hv
  subst v
  exact stationary_of_local_uniqueness g x₀ q z Y U X V rho hrho hunique hscale hXV

end ProjectiveTwistorEinsteinGerms.GenericGeodesicStationary
