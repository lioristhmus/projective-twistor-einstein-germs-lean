module

public import ProjectiveTwistorEinsteinGerms.Curvature.GenericGeodesicStationary
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.PathConnected

/-!
# The actual initial-velocity Jacobian of a general metric-germ geodesic

Mixed directional derivatives are interchanged using joint analyticity.
At a stationary zero launch, both velocity factors in the actual
Christoffel contraction vanish. The velocity variation is therefore
constant in complex time, and the position variation is time times the
initial direction. The common disk is the original common ball's time
slice; time one is not assumed to belong to it.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.GenericGeodesicVelocityJacobian

open FixedTangent PlaneWaves CoordinateFields GenericAnalyticGeodesic
open AnalyticRadialLift AnalyticNonlinearVolterra AnalyticNonlinearVolterraUniqueness
open DirectionalDerivatives Set
open scoped BigOperators Topology
open Filter

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

abbrev Input (P : Type*) := Launch P × ℂ

def velocityCLM : Point →L[ℂ] Input P :=
  ((0 : Point →L[ℂ] P).prod (ContinuousLinearMap.id ℂ Point)).prod
    (0 : Point →L[ℂ] ℂ)

def velocityDirection (w : Point) : Input P := ((0, w), 0)
def timeDirection : Input P := ((0, 0), 1)

theorem velocitySlice_hasFDerivAt (q : P) (z : ℂ) :
    HasFDerivAt (fun v : Point => ((q, v), z)) (velocityCLM (P := P)) 0 := by
  exact ((hasFDerivAt_const q (0 : Point)).prodMk
    (hasFDerivAt_id (0 : Point))).prodMk (hasFDerivAt_const z (0 : Point))

theorem timeSlice_hasDerivAt (q : Launch P) (z : ℂ) :
    HasDerivAt (fun zeta : ℂ => (q, zeta)) (timeDirection (P := P)) z :=
  (hasDerivAt_const z q).prodMk (hasDerivAt_id z)

theorem directional_timeSlice {f : Input P → ℂ} {u : Input P}
    (hf : AnalyticAt ℂ f u) :
    HasDerivAt (fun zeta : ℂ => f (u.1, zeta))
      (directional (timeDirection (P := P)) f u) u.2 :=
  hf.differentiableAt.hasFDerivAt.comp_hasDerivAt u.2 (timeSlice_hasDerivAt u.1 u.2)

theorem fderiv_velocitySlice_apply {f : Input P → ℂ} (q : P) (z : ℂ)
    (hf : AnalyticAt ℂ f ((q, 0), z)) (w : Point) :
    fderiv ℂ (fun v : Point => f ((q, v), z)) 0 w =
      directional (velocityDirection (P := P) w) f ((q, 0), z) := by
  have hd := hf.differentiableAt.hasFDerivAt.comp (0 : Point)
    (velocitySlice_hasFDerivAt q z)
  exact congrArg (fun L : Point →L[ℂ] ℂ => L w) hd.fderiv

omit [NormedSpace ℂ P] in
theorem zero_launch_mem_ball (q : P) {r : ℝ} (z : ℂ)
    (hz : z ∈ Metric.ball (0 : ℂ) r) :
    ((q, (0 : Point)), z) ∈ Metric.ball ((q, (0 : Point)), 0) r := by
  rw [Metric.mem_ball, dist_eq_norm]
  change max ‖(q, (0 : Point)) - (q, 0)‖ ‖z - 0‖ < r
  rw [sub_self, norm_zero, sub_zero, max_eq_right (norm_nonneg z)]
  simpa only [Metric.mem_ball, dist_zero_right] using hz

theorem eq_value_zero_on_disk (f : ℂ → ℂ) (r : ℝ) (hr : 0 < r)
    (hd : ∀ z ∈ Metric.ball (0 : ℂ) r, HasDerivAt f 0 z)
    (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) r) : f z = f 0 :=
  Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) r).isPreconnected
    (fun z hz => (hd z hz).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z hz).deriv) hz (Metric.mem_ball_self hr)

/-- Only the actual composed acceleration is differentiated here. Both
actual velocity factors vanish at the stationary zero launch. -/
theorem acceleration_component_hasFDerivAt_zero (g : P → MetricField) (q : P)
    (x₀ : Point) (z : ℂ) (X V : Input P → Point)
    (hg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) (q, x₀))
    (hdet : (g q x₀).det ≠ 0)
    (hX : AnalyticAt ℂ X ((q, 0), z)) (hV : AnalyticAt ℂ V ((q, 0), z))
    (hXzero : X ((q, 0), z) = x₀) (hVzero : V ((q, 0), z) = 0) (i : Index) :
    HasFDerivAt (fun y : Input P => acceleration g y.1.1 (X y) (V y) i)
      (0 : Input P →L[ℂ] ℂ) ((q, 0), z) := by
  have hlift : AnalyticAt ℂ (fun y : Input P => (y.1.1, X y)) ((q, 0), z) :=
    (analyticAt_fst.comp analyticAt_fst).prod hX
  have hv (a : Index) : HasFDerivAt (fun y : Input P => V y a)
      ((ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).comp
        (fderiv ℂ V ((q, 0), z))) ((q, 0), z) :=
    (ContinuousLinearMap.proj a : Point →L[ℂ] ℂ).hasFDerivAt.comp ((q, 0), z)
      hV.differentiableAt.hasFDerivAt
  have hprod (a b : Index) : HasFDerivAt (fun y : Input P =>
      connection (g y.1.1) (inverseField g y.1.1) (X y) a b i * V y a * V y b)
      (0 : Input P →L[ℂ] ℂ) ((q, 0), z) := by
    have hG : AnalyticAt ℂ (fun y : Input P =>
        connection (g y.1.1) (inverseField g y.1.1) (X y) a b i) ((q, 0), z) := by
      have hbase : AnalyticAt ℂ (fun y : P × Point =>
          connection (g y.1) (inverseField g y.1) y.2 a b i) (q, X ((q, 0), z)) := by
        simpa only [hXzero] using analyticAt_connection_joint g hg hdet a b i
      exact hbase.comp (f := fun y : Input P => (y.1.1, X y)) hlift
    have hd := (hG.differentiableAt.hasFDerivAt.fun_mul (hv a)).fun_mul (hv b)
    apply hd.congr_fderiv
    apply ContinuousLinearMap.ext
    intro w
    simp only [add_apply, smul_apply, hVzero, Pi.zero_apply, zero_apply,
      smul_eq_mul, mul_zero, zero_mul, add_zero]
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
    HasFDerivAt.fun_sum (u := Finset.univ) (fun b _ => hprod a b))
  simpa only [acceleration, Finset.sum_const_zero, neg_zero] using! hs.neg

/-- The Jacobian is derived from actual geodesic ODE data and stationarity,
with no parameter-linearization witness among the hypotheses. -/
theorem velocity_jacobian_of_actual_family (g : P → MetricField) (q₀ : P)
    (x₀ : Point) (X V : Input P → Point) (r : ℝ) (hr : 0 < r)
    (hg : ∀ a b, AnalyticAt ℂ (fun y : P × Point => g y.1 y.2 a b) (q₀, x₀))
    (hdet : (g q₀ x₀).det ≠ 0)
    (hX : AnalyticOnNhd ℂ X (Metric.ball ((q₀, (0 : Point)), 0) r))
    (hV : AnalyticOnNhd ℂ V (Metric.ball ((q₀, (0 : Point)), 0) r))
    (hXzero : ∀ z ∈ Metric.ball (0 : ℂ) r, X ((q₀, 0), z) = x₀)
    (hVzero : ∀ z ∈ Metric.ball (0 : ℂ) r, V ((q₀, 0), z) = 0)
    (hXinit : ∀ y : Input P, y ∈ Metric.ball ((q₀, (0 : Point)), 0) r → X (y.1, 0) = x₀)
    (hVinit : ∀ y : Input P, y ∈ Metric.ball ((q₀, (0 : Point)), 0) r → V (y.1, 0) = y.1.2)
    (hDX : ∀ y ∈ Metric.ball ((q₀, (0 : Point)), 0) r,
      HasDerivAt (fun zeta : ℂ => X (y.1, zeta)) (V y) y.2)
    (hDV : ∀ y ∈ Metric.ball ((q₀, (0 : Point)), 0) r,
      HasDerivAt (fun zeta : ℂ => V (y.1, zeta))
        (acceleration g y.1.1 (X y) (V y)) y.2) :
    ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ w : Point,
      fderiv ℂ (fun v : Point => V ((q₀, v), z)) 0 w = w ∧
      fderiv ℂ (fun v : Point => X ((q₀, v), z)) 0 w = z • w := by
  intro z hz w
  have hcenter : ((q₀, (0 : Point)), (0 : ℂ)) ∈
      Metric.ball ((q₀, (0 : Point)), 0) r := Metric.mem_ball_self hr
  have hcoord (i : Index) :
      fderiv ℂ (fun v : Point => V ((q₀, v), z) i) 0 w = w i ∧
      fderiv ℂ (fun v : Point => X ((q₀, v), z) i) 0 w = z * w i := by
    let fX : Input P → ℂ := fun y => X y i
    let fV : Input P → ℂ := fun y => V y i
    let K : Input P := velocityDirection w
    let S : ℂ → ℂ := fun t => directional K fV ((q₀, 0), t)
    let T : ℂ → ℂ := fun t => directional K fX ((q₀, 0), t)
    have hFX : ∀ y ∈ Metric.ball ((q₀, (0 : Point)), 0) r, AnalyticAt ℂ fX y := by
      intro y hy
      exact ((ContinuousLinearMap.proj i : Point →L[ℂ] ℂ).analyticAt (X y)).comp (hX y hy)
    have hFV : ∀ y ∈ Metric.ball ((q₀, (0 : Point)), 0) r, AnalyticAt ℂ fV y := by
      intro y hy
      exact ((ContinuousLinearMap.proj i : Point →L[ℂ] ℂ).analyticAt (V y)).comp (hV y hy)
    have hSd : ∀ t ∈ Metric.ball (0 : ℂ) r, HasDerivAt S 0 t := by
      intro t ht
      have hut := zero_launch_mem_ball q₀ t ht
      have htime : directional (timeDirection (P := P)) fV =ᶠ[𝓝 ((q₀, 0), t)]
          (fun y : Input P => acceleration g y.1.1 (X y) (V y) i) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hut] with y hy
        have hd : HasDerivAt (fun zeta : ℂ => fV (y.1, zeta))
            (acceleration g y.1.1 (X y) (V y) i) y.2 :=
          (ContinuousLinearMap.proj i : Point →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt y.2
            (hDV y hy)
        exact (directional_timeSlice (hFV y hy)).unique hd
      have heq := (directional_congr K htime).eq_of_nhds
      have hacc := acceleration_component_hasFDerivAt_zero g q₀ x₀ t X V hg hdet
        (hX ((q₀, 0), t) hut) (hV ((q₀, 0), t) hut) (hXzero t ht) (hVzero t ht) i
      have hs := directional_timeSlice (analyticAt_directional (hFV ((q₀, 0), t) hut) K)
      change HasDerivAt S
        (directional (timeDirection (P := P)) (directional K fV) ((q₀, 0), t)) t at hs
      apply hs.congr_deriv
      rw [directional_commute (hFV ((q₀, 0), t) hut) (timeDirection (P := P)) K, heq]
      exact congrArg (fun L : Input P →L[ℂ] ℂ => L K) hacc.fderiv
    have hTd : ∀ t ∈ Metric.ball (0 : ℂ) r, HasDerivAt T (S t) t := by
      intro t ht
      have hut := zero_launch_mem_ball q₀ t ht
      have htime : directional (timeDirection (P := P)) fX =ᶠ[𝓝 ((q₀, 0), t)] fV := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hut] with y hy
        have hd : HasDerivAt (fun zeta : ℂ => fX (y.1, zeta)) (fV y) y.2 :=
          (ContinuousLinearMap.proj i : Point →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt y.2
            (hDX y hy)
        exact (directional_timeSlice (hFX y hy)).unique hd
      have heq := (directional_congr K htime).eq_of_nhds
      have ht' := directional_timeSlice (analyticAt_directional (hFX ((q₀, 0), t) hut) K)
      change HasDerivAt T
        (directional (timeDirection (P := P)) (directional K fX) ((q₀, 0), t)) t at ht'
      apply ht'.congr_deriv
      exact (directional_commute (hFX ((q₀, 0), t) hut)
        (timeDirection (P := P)) K).trans heq
    have hlaunch : ∀ᶠ v : Point in 𝓝 0,
        ((q₀, v), (0 : ℂ)) ∈ Metric.ball ((q₀, (0 : Point)), 0) r :=
      (velocitySlice_hasFDerivAt q₀ 0).continuousAt.tendsto.eventually
        (Metric.ball_mem_nhds ((q₀, (0 : Point)), (0 : ℂ)) hr)
    have hVgerm : (fun v : Point => fV ((q₀, v), 0)) =ᶠ[𝓝 0] (fun v : Point => v i) := by
      filter_upwards [hlaunch] with v hv
      exact congrFun (hVinit ((q₀, v), 0) hv) i
    have hXgerm : (fun v : Point => fX ((q₀, v), 0)) =ᶠ[𝓝 0]
        (fun _ : Point => x₀ i) := by
      filter_upwards [hlaunch] with v hv
      exact congrFun (hXinit ((q₀, v), 0) hv) i
    have hS0 : S 0 = w i := by
      change directional (velocityDirection (P := P) w) fV ((q₀, 0), 0) = w i
      rw [← fderiv_velocitySlice_apply q₀ 0 (hFV ((q₀, 0), 0) hcenter) w]
      have hproj : fderiv ℂ (fun v : Point => v i) 0 =
          (ContinuousLinearMap.proj i : Point →L[ℂ] ℂ) :=
        (ContinuousLinearMap.proj i : Point →L[ℂ] ℂ).hasFDerivAt.fderiv
      exact congrArg (fun L : Point →L[ℂ] ℂ => L w)
        ((hVgerm.fderiv_eq (𝕜 := ℂ)).trans hproj)
    have hT0 : T 0 = 0 := by
      change directional (velocityDirection (P := P) w) fX ((q₀, 0), 0) = 0
      rw [← fderiv_velocitySlice_apply q₀ 0 (hFX ((q₀, 0), 0) hcenter) w]
      have hconst : fderiv ℂ (fun _ : Point => x₀ i) 0 = (0 : Point →L[ℂ] ℂ) :=
        (hasFDerivAt_const (x₀ i) (0 : Point)).fderiv
      exact congrArg (fun L : Point →L[ℂ] ℂ => L w)
        ((hXgerm.fderiv_eq (𝕜 := ℂ)).trans hconst)
    have hSconstant : ∀ t ∈ Metric.ball (0 : ℂ) r, S t = w i := by
      intro t ht
      exact (eq_value_zero_on_disk S r hr hSd t ht).trans hS0
    have hQd : ∀ t ∈ Metric.ball (0 : ℂ) r,
        HasDerivAt (fun t : ℂ => T t - t * w i) 0 t := by
      intro t ht
      have hT' := hTd t ht
      rw [hSconstant t ht] at hT'
      have hmul : HasDerivAt (fun t : ℂ => t * w i) (w i) t := hasDerivAt_mul_const (w i)
      simpa only [sub_self] using! hT'.fun_sub hmul
    have hQzero := eq_value_zero_on_disk (fun t : ℂ => T t - t * w i) r hr hQd z hz
    have hTvalue : T z = z * w i := by
      apply sub_eq_zero.mp
      simpa only [hT0, zero_mul, sub_zero] using hQzero
    exact ⟨(fderiv_velocitySlice_apply q₀ z (hFV ((q₀, 0), z)
      (zero_launch_mem_ball q₀ z hz)) w).trans (hSconstant z hz),
      (fderiv_velocitySlice_apply q₀ z (hFX ((q₀, 0), z)
        (zero_launch_mem_ball q₀ z hz)) w).trans hTvalue⟩
  have hVslice : DifferentiableAt ℂ (fun v : Point => V ((q₀, v), z)) 0 :=
    (hV ((q₀, 0), z) (zero_launch_mem_ball q₀ z hz)).differentiableAt.comp 0
      (velocitySlice_hasFDerivAt q₀ z).differentiableAt
  have hXslice : DifferentiableAt ℂ (fun v : Point => X ((q₀, v), z)) 0 :=
    (hX ((q₀, 0), z) (zero_launch_mem_ball q₀ z hz)).differentiableAt.comp 0
      (velocitySlice_hasFDerivAt q₀ z).differentiableAt
  constructor
  · ext i
    have he := congrArg (fun L : Point →L[ℂ] ℂ => L w) (fderiv_apply hVslice i)
    exact he.symm.trans (hcoord i).1
  · ext i
    change (fderiv ℂ (fun v : Point => X ((q₀, v), z)) 0 w) i = z * w i
    have he := congrArg (fun L : Point →L[ℂ] ℂ => L w) (fderiv_apply hXslice i)
    exact he.symm.trans (hcoord i).2

variable [CompleteSpace P]

/-- The Jacobian of the actual constructed general metric-germ family,
retaining all common-ball path, endpoint and stationarity data. -/
theorem exists_geodesic_family_with_velocity_jacobian (g : P → MetricField)
    (q₀ : P) (x₀ : Point)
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
      ∀ z ∈ Metric.ball (0 : ℂ) r, ∀ w : Point,
        fderiv ℂ (fun v : Point => V ((q₀, v), z)) 0 w = w ∧
        fderiv ℂ (fun v : Point => X ((q₀, v), z)) 0 w = z • w := by
  obtain ⟨Y, U, X, V, r, rho, hr, hrho, hY, hU, hX, hV, hprop⟩ :=
    GenericGeodesicStationary.exists_stationary_geodesic_family g q₀ x₀ hg hdet
  have hderived : ∀ y ∈ Metric.ball ((q₀, (0 : Point)), 0) r,
      X (y.1, 0) = x₀ ∧ V (y.1, 0) = y.1.2 ∧
      HasDerivAt (fun zeta : ℂ => X (y.1, zeta)) (V y) y.2 ∧
      HasDerivAt (fun zeta : ℂ => V (y.1, zeta))
        (acceleration g y.1.1 (X y) (V y)) y.2 ∧
      (y.1.2 = 0 → X y = x₀ ∧ V y = 0) := by
    intro y hy
    rcases hprop y hy with
      ⟨_hclose, _hEquation, _hscale, _hXV, _hpath, _hnondegenerate,
        _hU0, hX0, hV0, hDX, hDV, _hunique, hstationary⟩
    exact ⟨hX0, hV0, hDX, hDV,
      fun hv => ⟨(hstationary hv).2.2.1, (hstationary hv).2.2.2⟩⟩
  have hzero : ∀ z ∈ Metric.ball (0 : ℂ) r,
      X ((q₀, 0), z) = x₀ ∧ V ((q₀, 0), z) = 0 := by
    intro z hz
    exact (hderived ((q₀, 0), z) (zero_launch_mem_ball q₀ z hz)).2.2.2.2 rfl
  have hjac := velocity_jacobian_of_actual_family g q₀ x₀ X V r hr hg hdet hX hV
    (fun z hz => (hzero z hz).1) (fun z hz => (hzero z hz).2)
    (fun y hy => (hderived y hy).1) (fun y hy => (hderived y hy).2.1)
    (fun y hy => (hderived y hy).2.2.1) (fun y hy => (hderived y hy).2.2.2.1)
  exact ⟨Y, U, X, V, r, rho, hr, hrho, hY, hU, hX, hV, hprop, hjac⟩

end ProjectiveTwistorEinsteinGerms.GenericGeodesicVelocityJacobian
