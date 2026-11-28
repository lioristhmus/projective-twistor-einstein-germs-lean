module

public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteWaveGeometry

/-!
# Actual Weyl curvature of the same finite metric family

The trace uses the same varying inverse as genuine coordinate curvature.
No nonlinear Einstein condition is imposed on a finite superposition.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FiniteWaveWeyl

open FixedTangent PlaneWaves CoordinateCurvature CoordinateFields FiniteWaveGeometry
open FiniteWaveFamily (Parameters Joint)
open WaveMetricGeometry (ricci scalarCurvature schouten weyl)
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι]
variable (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)

theorem metricField_zero (x : Point) :
    metricField amplitude τ k p 0 x = FixedTangent.metric :=
  FiniteWaveFamily.metric_zero amplitude τ k p x

theorem inverseField_zero (x : Point) :
    inverseField amplitude τ k p 0 x = metricInverse :=
  FiniteWaveFamily.inverse_zero amplitude τ k p x

theorem curvature_zero (x : Point) (a b d e : Index) :
    curvature (metricField amplitude τ k p 0) (inverseField amplitude τ k p 0) x a b d e = 0 := by
  rw [curvature_eq_connection_jet amplitude τ k p 0 x
    (FiniteWaveFamily.zero_mem_domain amplitude τ k p x)]
  simp [first, second, fromLoweredConnection, lowerConnection, derivativeLowerConnection]

theorem ricci_zero (x : Point) (b d : Index) :
    ricci (metricField amplitude τ k p 0) (inverseField amplitude τ k p 0) x b d = 0 := by
  simp [ricci, curvature_zero]

theorem scalarCurvature_zero (x : Point) :
    scalarCurvature (metricField amplitude τ k p 0) (inverseField amplitude τ k p 0) x = 0 := by
  simp [scalarCurvature, ricci_zero]

theorem schouten_zero (x : Point) (b d : Index) :
    schouten (metricField amplitude τ k p 0) (inverseField amplitude τ k p 0) x b d = 0 := by
  simp [schouten, ricci_zero, scalarCurvature_zero]

theorem analyticAt_ricci_joint (u : Joint ι)
    (hu : u ∈ FiniteWaveFamily.domain amplitude τ k p) (b d : Index) :
    AnalyticAt ℂ (fun v : Joint ι => ricci
      (metricField amplitude τ k p v.1) (inverseField amplitude τ k p v.1) v.2 b d) u := by
  unfold ricci
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro e _
  exact (FiniteWaveFamily.analyticAt_inverse_component amplitude τ k p u hu a e).fun_mul
    (analyticAt_curvature_joint amplitude τ k p u hu a b d e)

theorem analyticAt_scalarCurvature_joint (u : Joint ι)
    (hu : u ∈ FiniteWaveFamily.domain amplitude τ k p) :
    AnalyticAt ℂ (fun v : Joint ι => scalarCurvature
      (metricField amplitude τ k p v.1) (inverseField amplitude τ k p v.1) v.2) u := by
  unfold scalarCurvature
  apply Finset.analyticAt_fun_sum
  intro b _
  apply Finset.analyticAt_fun_sum
  intro d _
  exact (FiniteWaveFamily.analyticAt_inverse_component amplitude τ k p u hu b d).fun_mul
    (analyticAt_ricci_joint amplitude τ k p u hu b d)

theorem analyticAt_schouten_joint (u : Joint ι)
    (hu : u ∈ FiniteWaveFamily.domain amplitude τ k p) (b d : Index) :
    AnalyticAt ℂ (fun v : Joint ι => schouten
      (metricField amplitude τ k p v.1) (inverseField amplitude τ k p v.1) v.2 b d) u := by
  unfold schouten
  simp only [div_eq_mul_inv]
  exact ((analyticAt_ricci_joint amplitude τ k p u hu b d).fun_sub
    (((analyticAt_scalarCurvature_joint amplitude τ k p u hu).fun_mul analyticAt_const).fun_mul
      (FiniteWaveFamily.analyticAt_metric_component amplitude τ k p u b d))).fun_mul analyticAt_const

theorem analyticAt_weyl_joint (u : Joint ι)
    (hu : u ∈ FiniteWaveFamily.domain amplitude τ k p) (a b d e : Index) :
    AnalyticAt ℂ (fun v : Joint ι => weyl
      (metricField amplitude τ k p v.1) (inverseField amplitude τ k p v.1) v.2 a b d e) u := by
  unfold weyl
  exact ((((analyticAt_curvature_joint amplitude τ k p u hu a b d e).fun_sub
    ((FiniteWaveFamily.analyticAt_metric_component amplitude τ k p u a e).fun_mul
      (analyticAt_schouten_joint amplitude τ k p u hu b d))).fun_add
    ((FiniteWaveFamily.analyticAt_metric_component amplitude τ k p u b e).fun_mul
      (analyticAt_schouten_joint amplitude τ k p u hu a d))).fun_add
    ((FiniteWaveFamily.analyticAt_metric_component amplitude τ k p u a d).fun_mul
      (analyticAt_schouten_joint amplitude τ k p u hu b e))).fun_sub
    ((FiniteWaveFamily.analyticAt_metric_component amplitude τ k p u b d).fun_mul
      (analyticAt_schouten_joint amplitude τ k p u hu a e))

theorem analyticAt_weyl_parameter (x : Point) (a b d e : Index) :
    AnalyticAt ℂ (fun c : Parameters ι => weyl
      (metricField amplitude τ k p c) (inverseField amplitude τ k p c) x a b d e) 0 :=
  (analyticAt_weyl_joint amplitude τ k p (0, x)
    (FiniteWaveFamily.zero_mem_domain amplitude τ k p x) a b d e).comp
      (f := fun c : Parameters ι => (c, x)) (analyticAt_id.prod analyticAt_const)

theorem hasDerivAt_metric_direction (direction : Parameters ι) (x : Point) (b d : Index) :
    HasDerivAt (fun s : ℂ => metricField amplitude τ k p (parameterLine direction s) x b d)
      (∑ j, direction j * wave (amplitude j) (τ j) (k j) (p j) x b d) 0 := by
  unfold metricField FiniteWaveFamily.metric parameterLine
  have he := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    ((hasDerivAt_id (0 : ℂ)).mul_const (direction j)).mul_const
      (wave (amplitude j) (τ j) (k j) (p j) x b d))).const_add (FixedTangent.metric b d)
  simpa only [id_eq, one_mul] using! he

theorem hasDerivAt_ricci_direction (direction : Parameters ι) (x : Point) (b d : Index) :
    HasDerivAt (fun s : ℂ => ricci
      (metricField amplitude τ k p (parameterLine direction s))
      (inverseField amplitude τ k p (parameterLine direction s)) x b d)
      (OrderZeroCurvature.ricci (linear (second amplitude τ k p direction x)) b d) 0 := by
  have he := HasDerivAt.fun_sum (u := Finset.univ) (fun (a : Index) _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun e _ =>
      (hasDerivAt_inverse_parameter amplitude τ k p direction x a e).fun_mul
        (hasDerivAt_curvature_direction amplitude τ k p direction x a b d e)))
  simpa only [parameterLine_zero, curvature_zero, inverseField_zero, mul_zero, zero_add,
    ricci, OrderZeroCurvature.ricci] using he

omit [Fintype ι] in
def ricciLinear (b d : Index) : OrderZeroCurvature.Tensor →ₗ[ℂ] ℂ where
  toFun C := OrderZeroCurvature.ricci C b d
  map_add' C D := by
    simp [OrderZeroCurvature.ricci, mul_add, Finset.sum_add_distrib]
  map_smul' z C := by
    simp [OrderZeroCurvature.ricci, Finset.mul_sum, mul_left_comm]

theorem ricci_linear_second_sum (direction : Parameters ι) (x : Point) (b d : Index) :
    OrderZeroCurvature.ricci (linear (second amplitude τ k p direction x)) b d =
      ∑ j, direction j * OrderZeroCurvature.ricci
        (linear (hessian (amplitude j) (τ j) (k j) (p j) x)) b d := by
  have ht : linear (second amplitude τ k p direction x) =
      ∑ j, direction j • linear (hessian (amplitude j) (τ j) (k j) (p j) x) := by
    funext a b d e
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      linear_second_sum amplitude τ k p direction x a b d e
  change ricciLinear b d (linear (second amplitude τ k p direction x)) =
    ∑ j, direction j * ricciLinear b d (linear (hessian (amplitude j) (τ j) (k j) (p j) x))
  rw [ht, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (ricciLinear b d).map_smul (direction j) _

theorem ricci_linear_second_spin (κ lam μ : ι → SpinIndex → ℂ)
    (direction : Parameters ι) (x : Point) (b d : Index) :
    OrderZeroCurvature.ricci (linear (second amplitude τ
      (fun j => spinCovector (κ j) (lam j)) (fun j => spinCovector (κ j) (μ j)) direction x)) b d = 0 := by
  rw [ricci_linear_second_sum]
  simp only [WaveMetricGeometry.ricci_linear_spin_wave, mul_zero, Finset.sum_const_zero]

theorem spin_hasDerivAt_ricci (κ lam μ : ι → SpinIndex → ℂ)
    (direction : Parameters ι) (x : Point) (b d : Index) :
    HasDerivAt (fun s : ℂ => ricci
      (metricField amplitude τ (fun j => spinCovector (κ j) (lam j))
        (fun j => spinCovector (κ j) (μ j)) (parameterLine direction s))
      (inverseField amplitude τ (fun j => spinCovector (κ j) (lam j))
        (fun j => spinCovector (κ j) (μ j)) (parameterLine direction s)) x b d) 0 0 :=
  (hasDerivAt_ricci_direction amplitude τ (fun j => spinCovector (κ j) (lam j))
    (fun j => spinCovector (κ j) (μ j)) direction x b d).congr_deriv
      (ricci_linear_second_spin amplitude τ κ lam μ direction x b d)

theorem spin_hasDerivAt_scalarCurvature (κ lam μ : ι → SpinIndex → ℂ)
    (direction : Parameters ι) (x : Point) :
    HasDerivAt (fun s : ℂ => scalarCurvature
      (metricField amplitude τ (fun j => spinCovector (κ j) (lam j))
        (fun j => spinCovector (κ j) (μ j)) (parameterLine direction s))
      (inverseField amplitude τ (fun j => spinCovector (κ j) (lam j))
        (fun j => spinCovector (κ j) (μ j)) (parameterLine direction s)) x) 0 0 := by
  have he := HasDerivAt.fun_sum (u := Finset.univ) (fun (b : Index) _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun d _ =>
      (hasDerivAt_inverse_parameter amplitude τ (fun j => spinCovector (κ j) (lam j))
        (fun j => spinCovector (κ j) (μ j)) direction x b d).fun_mul
        (spin_hasDerivAt_ricci amplitude τ κ lam μ direction x b d)))
  simpa [scalarCurvature, parameterLine_zero, ricci_zero] using he

theorem spin_hasDerivAt_schouten (κ lam μ : ι → SpinIndex → ℂ)
    (direction : Parameters ι) (x : Point) (b d : Index) :
    HasDerivAt (fun s : ℂ => schouten
      (metricField amplitude τ (fun j => spinCovector (κ j) (lam j))
        (fun j => spinCovector (κ j) (μ j)) (parameterLine direction s))
      (inverseField amplitude τ (fun j => spinCovector (κ j) (lam j))
        (fun j => spinCovector (κ j) (μ j)) (parameterLine direction s)) x b d) 0 0 := by
  have he := ((spin_hasDerivAt_ricci amplitude τ κ lam μ direction x b d).fun_sub
    (((spin_hasDerivAt_scalarCurvature amplitude τ κ lam μ direction x).div_const 6).fun_mul
      (hasDerivAt_metric_direction amplitude τ (fun j => spinCovector (κ j) (lam j))
        (fun j => spinCovector (κ j) (μ j)) direction x b d))).div_const 2
  simpa [schouten, parameterLine_zero, scalarCurvature_zero] using he

theorem spin_hasDerivAt_weyl (κ lam μ : ι → SpinIndex → ℂ)
    (direction : Parameters ι) (x : Point) (a b d e : Index) :
    HasDerivAt (fun s : ℂ => weyl
      (metricField amplitude τ (fun j => spinCovector (κ j) (lam j))
        (fun j => spinCovector (κ j) (μ j)) (parameterLine direction s))
      (inverseField amplitude τ (fun j => spinCovector (κ j) (lam j))
        (fun j => spinCovector (κ j) (μ j)) (parameterLine direction s)) x a b d e)
      (linear (second amplitude τ (fun j => spinCovector (κ j) (lam j))
        (fun j => spinCovector (κ j) (μ j)) direction x) a b d e) 0 := by
  have hm := hasDerivAt_metric_direction amplitude τ (fun j => spinCovector (κ j) (lam j))
    (fun j => spinCovector (κ j) (μ j)) direction x
  have hp := spin_hasDerivAt_schouten amplitude τ κ lam μ direction x
  have he := ((((hasDerivAt_curvature_direction amplitude τ (fun j => spinCovector (κ j) (lam j))
    (fun j => spinCovector (κ j) (μ j)) direction x a b d e).fun_sub
      ((hm a e).fun_mul (hp b d))).fun_add ((hm b e).fun_mul (hp a d))).fun_add
      ((hm a d).fun_mul (hp b e))).fun_sub ((hm b d).fun_mul (hp a e))
  simpa [weyl, parameterLine_zero, schouten_zero] using he

theorem spin_fderiv_weyl (κ lam μ : ι → SpinIndex → ℂ)
    (direction : Parameters ι) (x : Point) (a b d e : Index) :
    fderiv ℂ (fun c : Parameters ι => weyl
      (metricField amplitude τ (fun j => spinCovector (κ j) (lam j)) (fun j => spinCovector (κ j) (μ j)) c)
      (inverseField amplitude τ (fun j => spinCovector (κ j) (lam j)) (fun j => spinCovector (κ j) (μ j)) c)
      x a b d e) 0 direction =
      linear (second amplitude τ (fun j => spinCovector (κ j) (lam j))
        (fun j => spinCovector (κ j) (μ j)) direction x) a b d e := by
  have hf := (analyticAt_weyl_parameter amplitude τ (fun j => spinCovector (κ j) (lam j))
    (fun j => spinCovector (κ j) (μ j)) x a b d e).differentiableAt.hasFDerivAt
  have hc := hf.comp_hasDerivAt_of_eq (0 : ℂ) (hasDerivAt_parameterLine direction)
    (parameterLine_zero direction).symm
  exact hc.unique (spin_hasDerivAt_weyl amplitude τ κ lam μ direction x a b d e)

theorem analyticAt_weyl_entries_joint (u : Joint ι)
    (hu : u ∈ FiniteWaveFamily.domain amplitude τ k p) :
    AnalyticAt ℂ (fun v : Joint ι => fun a b d e => weyl
      (metricField amplitude τ k p v.1) (inverseField amplitude τ k p v.1) v.2 a b d e) u :=
  AnalyticAt.pi (fun a => AnalyticAt.pi (fun b => AnalyticAt.pi (fun d =>
    AnalyticAt.pi (fun e => analyticAt_weyl_joint amplitude τ k p u hu a b d e))))

theorem analyticAt_weyl_entries_joint_real (u : Joint ι)
    (hu : u ∈ FiniteWaveFamily.domain amplitude τ k p) :
    AnalyticAt ℝ (fun v : Joint ι => fun a b d e => weyl
      (metricField amplitude τ k p v.1) (inverseField amplitude τ k p v.1) v.2 a b d e) u :=
  (analyticAt_weyl_entries_joint amplitude τ k p u hu).restrictScalars

end ProjectiveTwistorEinsteinGerms.FiniteWaveWeyl
