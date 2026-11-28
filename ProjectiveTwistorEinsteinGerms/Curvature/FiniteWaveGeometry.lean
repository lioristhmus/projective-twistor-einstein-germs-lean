module

public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteWaveFamily

/-!
# Actual coordinate derivatives of finite wave metrics

The inverse is the same local inverse of the whole finite sum. All coordinate
and parameter differentiability comes from actual finite functions and the
joint analytic inverse, rather than from assumed family data.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FiniteWaveGeometry

open FixedTangent PlaneWaves CoordinateCurvature CoordinateFields
open FiniteWaveFamily (Parameters Joint)
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι]
variable (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)

def metricField (c : Parameters ι) : MetricField := fun x =>
  FiniteWaveFamily.metric amplitude τ k p (c, x)

def inverseField (c : Parameters ι) : MetricField := fun x =>
  FiniteWaveFamily.inverse amplitude τ k p (c, x)

def first (c : Parameters ι) (x : Point) : First := fun i b d =>
  ∑ j, c j * WaveMetricGeometry.waveFirst (amplitude j) (τ j) (k j) (p j) x i b d

def second (c : Parameters ι) (x : Point) : Second := fun i j b d =>
  ∑ l, c l * hessian (amplitude l) (τ l) (k l) (p l) x i j b d

theorem hasDerivAt_metric_line (c : Parameters ι) (x : Point) (i b d : Index) :
    HasDerivAt (fun t : ℂ => metricField amplitude τ k p c (shift x i t) b d)
      (first amplitude τ k p c x i b d) 0 := by
  unfold metricField FiniteWaveFamily.metric first
  have he := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
    (hasDerivAt_wave_line (amplitude j) (τ j) (k j) (p j) x i b d).const_mul (c j))).const_add
      (FixedTangent.metric b d)
  simpa only [WaveMetricGeometry.waveFirst, partial_wave] using he

theorem metricFirst_eq (c : Parameters ι) (x : Point) (i b d : Index) :
    metricFirst (metricField amplitude τ k p c) x i b d = first amplitude τ k p c x i b d :=
  (hasDerivAt_metric_line amplitude τ k p c x i b d).deriv

theorem lineDifferentiable_waveFirst (a : ℂ) (frequency : ℝ) (q r : Covector)
    (x : Point) (i j b d : Index) :
    LineDifferentiable i (fun y => WaveMetricGeometry.waveFirst a frequency q r y j b d) x := by
  simpa only [WaveMetricGeometry.metricFirst_eq, one_mul] using
    WaveMetricGeometry.lineDifferentiable_metricFirst 1 a frequency q r x i j b d

theorem hasDerivAt_first_line (c : Parameters ι) (x : Point) (i j b d : Index) :
    HasDerivAt (fun t : ℂ => first amplitude τ k p c (shift x i t) j b d)
      (second amplitude τ k p c x i j b d) 0 := by
  unfold first second
  exact HasDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
    (lineDifferentiable_waveFirst (amplitude l) (τ l) (k l) (p l) x i j b d).hasDerivAt.const_mul (c l))

theorem metricSecond_eq (c : Parameters ι) (x : Point) (i j b d : Index) :
    metricSecond (metricField amplitude τ k p c) x i j b d = second amplitude τ k p c x i j b d := by
  unfold metricSecond
  simp only [metricFirst_eq]
  exact (hasDerivAt_first_line amplitude τ k p c x i j b d).deriv

theorem first_symmetric (c : Parameters ι) (x : Point) (i b d : Index) :
    first amplitude τ k p c x i b d = first amplitude τ k p c x i d b := by
  unfold first
  apply Finset.sum_congr rfl
  intro l _
  rw [WaveMetricGeometry.waveFirst_symmetric (amplitude l) (τ l) (k l) (p l) x i b d]

theorem second_comm (c : Parameters ι) (x : Point) (i j b d : Index) :
    second amplitude τ k p c x i j b d = second amplitude τ k p c x j i b d := by
  unfold second
  apply Finset.sum_congr rfl
  intro l _
  rw [WaveMetricGeometry.hessian_comm (amplitude l) (τ l) (k l) (p l) x i j b d]

theorem analyticAt_shift (x : Point) (i : Index) : AnalyticAt ℂ (shift x i) 0 := by
  apply AnalyticAt.pi
  intro j
  by_cases hj : j = i
  · simpa only [shift, hj, ite_true] using
      (analyticAt_const.fun_add analyticAt_id : AnalyticAt ℂ (fun t : ℂ => x j + t) 0)
  · simpa [shift, hj] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => x j) 0)

theorem analyticAt_spatial_inverse (c : Parameters ι) (x : Point)
    (hu : (c, x) ∈ FiniteWaveFamily.domain amplitude τ k p) (b d : Index) :
    AnalyticAt ℂ (fun y => inverseField amplitude τ k p c y b d) x :=
  (FiniteWaveFamily.analyticAt_inverse_component amplitude τ k p (c, x) hu b d).comp
    (analyticAt_const.prod analyticAt_id)

theorem lineDifferentiable_inverse (c : Parameters ι) (x : Point)
    (hu : (c, x) ∈ FiniteWaveFamily.domain amplitude τ k p) (i b d : Index) :
    LineDifferentiable i (fun y => inverseField amplitude τ k p c y b d) x := by
  have hs : AnalyticAt ℂ (fun y => inverseField amplitude τ k p c y b d) (shift x i 0) := by
    simpa only [shift_zero] using analyticAt_spatial_inverse amplitude τ k p c x hu b d
  exact (hs.comp (analyticAt_shift x i)).differentiableAt

omit [Fintype ι] in
def parameterLine (direction : Parameters ι) (s : ℂ) : Parameters ι := fun j => s * direction j

omit [Fintype ι] in
theorem parameterLine_zero (direction : Parameters ι) : parameterLine direction 0 = 0 := by
  funext j
  simp [parameterLine]

theorem analyticAt_parameterLine (direction : Parameters ι) (s : ℂ) :
    AnalyticAt ℂ (parameterLine direction) s := by
  unfold parameterLine
  apply AnalyticAt.pi
  intro j
  exact analyticAt_id.fun_mul analyticAt_const

theorem analyticAt_jointLine (direction : Parameters ι) (x : Point) :
    AnalyticAt ℂ (fun s : ℂ => (parameterLine direction s, x)) 0 :=
  (analyticAt_parameterLine direction 0).prod analyticAt_const

theorem first_parameterLine (direction : Parameters ι) (s : ℂ) (x : Point) (i b d : Index) :
    first amplitude τ k p (parameterLine direction s) x i b d =
      s * first amplitude τ k p direction x i b d := by
  unfold first parameterLine
  simp only [Finset.mul_sum, mul_assoc]

theorem second_parameterLine (direction : Parameters ι) (s : ℂ) (x : Point) (i j b d : Index) :
    second amplitude τ k p (parameterLine direction s) x i j b d =
      s * second amplitude τ k p direction x i j b d := by
  unfold second parameterLine
  simp only [Finset.mul_sum, mul_assoc]

theorem lineDifferentiable_metricFirst (c : Parameters ι) (x : Point) (i j b d : Index) :
    LineDifferentiable i (fun y => metricFirst (metricField amplitude τ k p c) y j b d) x := by
  unfold LineDifferentiable
  simp only [metricFirst_eq]
  exact (hasDerivAt_first_line amplitude τ k p c x i j b d).differentiableAt

theorem curvature_eq_connection_jet (c : Parameters ι) (x : Point)
    (hu : (c, x) ∈ FiniteWaveFamily.domain amplitude τ k p) (a b d e : Index) :
    curvature (metricField amplitude τ k p c) (inverseField amplitude τ k p c) x a b d e =
      fromLoweredConnection (inverseField amplitude τ k p c x)
        (first amplitude τ k p c x) (second amplitude τ k p c x) a b d e := by
  have hc : AnalyticAt ℂ (fun y : Point => (c, y)) x := analyticAt_const.prod analyticAt_id
  have hd : ∀ᶠ y in 𝓝 x, (c, y) ∈ FiniteWaveFamily.domain amplitude τ k p :=
    hc.continuousAt.tendsto.eventually ((FiniteWaveFamily.domain_open amplitude τ k p).mem_nhds hu)
  have hi : ∀ᶠ y in 𝓝 x,
      metricField amplitude τ k p c y * inverseField amplitude τ k p c y = 1 :=
    hd.mono (fun y hy => (FiniteWaveFamily.inverse_on_domain amplitude τ k p (c, y) hy).1)
  have hf : metricFirst (metricField amplitude τ k p c) x = first amplitude τ k p c x := by
    funext i j l
    exact metricFirst_eq amplitude τ k p c x i j l
  have hs : metricSecond (metricField amplitude τ k p c) x = second amplitude τ k p c x := by
    funext i j l m
    exact metricSecond_eq amplitude τ k p c x i j l m
  rw [curvature_eq_fromLoweredConnection _ _ x hi
    (fun i j l => (hasDerivAt_metric_line amplitude τ k p c x i j l).differentiableAt)
    (lineDifferentiable_metricFirst amplitude τ k p c x)
    (lineDifferentiable_inverse amplitude τ k p c x hu) a b d e, hf, hs]

theorem analyticAt_inverse_parameter (direction : Parameters ι) (x : Point) (b d : Index) :
    AnalyticAt ℂ (fun s : ℂ => inverseField amplitude τ k p (parameterLine direction s) x b d) 0 := by
  have hu : (parameterLine direction 0, x) ∈ FiniteWaveFamily.domain amplitude τ k p := by
    rw [parameterLine_zero]
    exact FiniteWaveFamily.zero_mem_domain amplitude τ k p x
  exact (FiniteWaveFamily.analyticAt_inverse_component amplitude τ k p
    (parameterLine direction 0, x) hu b d).comp
      (f := fun s : ℂ => (parameterLine direction s, x)) (analyticAt_jointLine direction x)

def inverseParameterDerivative (direction : Parameters ι) (x : Point) : Matrix Index Index ℂ :=
  fun b d => deriv (fun s : ℂ => inverseField amplitude τ k p (parameterLine direction s) x b d) 0

theorem hasDerivAt_inverse_parameter (direction : Parameters ι) (x : Point) (b d : Index) :
    HasDerivAt (fun s : ℂ => inverseField amplitude τ k p (parameterLine direction s) x b d)
      (inverseParameterDerivative amplitude τ k p direction x b d) 0 :=
  (analyticAt_inverse_parameter amplitude τ k p direction x b d).differentiableAt.hasDerivAt

theorem eventually_line_mem_domain (direction : Parameters ι) (x : Point) :
    ∀ᶠ s : ℂ in 𝓝 0, (parameterLine direction s, x) ∈ FiniteWaveFamily.domain amplitude τ k p := by
  have hu : (parameterLine direction 0, x) ∈ FiniteWaveFamily.domain amplitude τ k p := by
    rw [parameterLine_zero]
    exact FiniteWaveFamily.zero_mem_domain amplitude τ k p x
  exact (analyticAt_jointLine direction x).continuousAt.tendsto.eventually
    ((FiniteWaveFamily.domain_open amplitude τ k p).mem_nhds hu)

theorem hasDerivAt_curvature_direction (direction : Parameters ι) (x : Point) (a b d e : Index) :
    HasDerivAt (fun s : ℂ => curvature
      (metricField amplitude τ k p (parameterLine direction s))
      (inverseField amplitude τ k p (parameterLine direction s)) x a b d e)
      (linear (second amplitude τ k p direction x) a b d e) 0 := by
  have hm := hasDerivAt_flat_curvature
    (fun s => inverseField amplitude τ k p (parameterLine direction s) x)
    (inverseParameterDerivative amplitude τ k p direction x)
    (hasDerivAt_inverse_parameter amplitude τ k p direction x)
    (first amplitude τ k p direction x) (second amplitude τ k p direction x)
    (first_symmetric amplitude τ k p direction x) (second_comm amplitude τ k p direction x) a b d e
  apply hm.congr_of_eventuallyEq
  apply (eventually_line_mem_domain amplitude τ k p direction x).mono
  intro s hs
  have hf : first amplitude τ k p (parameterLine direction s) x =
      fun i j l => s * first amplitude τ k p direction x i j l := by
    funext i j l
    exact first_parameterLine amplitude τ k p direction s x i j l
  have hsecond : second amplitude τ k p (parameterLine direction s) x =
      fun i j l m => s * second amplitude τ k p direction x i j l m := by
    funext i j l m
    exact second_parameterLine amplitude τ k p direction s x i j l m
  dsimp only
  rw [curvature_eq_connection_jet amplitude τ k p (parameterLine direction s) x hs a b d e,
    hf, hsecond]

theorem analyticAt_first_joint (u : Joint ι) (i b d : Index) :
    AnalyticAt ℂ (fun v : Joint ι => first amplitude τ k p v.1 v.2 i b d) u := by
  unfold first WaveMetricGeometry.waveFirst
  simp only [partial_wave]
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (((ContinuousLinearMap.proj j : Parameters ι →L[ℂ] ℂ).analyticAt u.1).comp
    analyticAt_fst).fun_mul (analyticAt_const.fun_mul
      ((analyticAt_wave (amplitude j) (τ j) (k j) (p j) u.2 b d).comp analyticAt_snd))

theorem analyticAt_second_joint (u : Joint ι) (i j b d : Index) :
    AnalyticAt ℂ (fun v : Joint ι => second amplitude τ k p v.1 v.2 i j b d) u := by
  unfold second hessian
  simp only [second_partial_wave]
  apply Finset.analyticAt_fun_sum
  intro l _
  exact (((ContinuousLinearMap.proj l : Parameters ι →L[ℂ] ℂ).analyticAt u.1).comp
    analyticAt_fst).fun_mul (analyticAt_const.fun_mul
      ((analyticAt_wave (amplitude l) (τ l) (k l) (p l) u.2 b d).comp analyticAt_snd))

theorem analyticAt_lowerConnection_joint (u : Joint ι) (a b d : Index) :
    AnalyticAt ℂ (fun v : Joint ι => lowerConnection (first amplitude τ k p v.1 v.2) a b d) u := by
  unfold lowerConnection
  simp only [div_eq_mul_inv]
  exact (((analyticAt_first_joint amplitude τ k p u a b d).fun_add
    (analyticAt_first_joint amplitude τ k p u b a d)).fun_sub
    (analyticAt_first_joint amplitude τ k p u d a b)).fun_mul analyticAt_const

theorem analyticAt_derivativeLowerConnection_joint (u : Joint ι) (a b d e : Index) :
    AnalyticAt ℂ (fun v : Joint ι =>
      derivativeLowerConnection (second amplitude τ k p v.1 v.2) a b d e) u := by
  unfold derivativeLowerConnection
  simp only [div_eq_mul_inv]
  exact (((analyticAt_second_joint amplitude τ k p u a b d e).fun_add
    (analyticAt_second_joint amplitude τ k p u a d b e)).fun_sub
    (analyticAt_second_joint amplitude τ k p u a e b d)).fun_mul analyticAt_const

theorem analyticAt_connectionJet_joint (u : Joint ι)
    (hu : u ∈ FiniteWaveFamily.domain amplitude τ k p) (a b d e : Index) :
    AnalyticAt ℂ (fun v : Joint ι =>
      fromLoweredConnection (FiniteWaveFamily.inverse amplitude τ k p v)
        (first amplitude τ k p v.1 v.2) (second amplitude τ k p v.1 v.2) a b d e) u := by
  unfold fromLoweredConnection
  apply ((analyticAt_derivativeLowerConnection_joint amplitude τ k p u a b d e).fun_sub
    (analyticAt_derivativeLowerConnection_joint amplitude τ k p u b a d e)).fun_add
  apply Finset.analyticAt_fun_sum
  intro m _
  apply Finset.analyticAt_fun_sum
  intro n _
  apply (FiniteWaveFamily.analyticAt_inverse_component amplitude τ k p u hu m n).fun_mul
  exact (((analyticAt_lowerConnection_joint amplitude τ k p u a m e).fun_sub
    (analyticAt_first_joint amplitude τ k p u a e m)).fun_mul
    (analyticAt_lowerConnection_joint amplitude τ k p u b d n)).fun_sub
    (((analyticAt_lowerConnection_joint amplitude τ k p u b m e).fun_sub
      (analyticAt_first_joint amplitude τ k p u b e m)).fun_mul
      (analyticAt_lowerConnection_joint amplitude τ k p u a d n))

/-- Joint analyticity of the actual raised-connection curvature on the common
inverse domain, transferred using the already proved genuine coordinate jets. -/
theorem analyticAt_curvature_joint (u : Joint ι)
    (hu : u ∈ FiniteWaveFamily.domain amplitude τ k p) (a b d e : Index) :
    AnalyticAt ℂ (fun v : Joint ι => curvature
      (metricField amplitude τ k p v.1) (inverseField amplitude τ k p v.1) v.2 a b d e) u := by
  apply (analyticAt_connectionJet_joint amplitude τ k p u hu a b d e).congr
  have hd : ∀ᶠ v in 𝓝 u, v ∈ FiniteWaveFamily.domain amplitude τ k p :=
    (FiniteWaveFamily.domain_open amplitude τ k p).mem_nhds hu
  apply hd.mono
  intro v hv
  exact (curvature_eq_connection_jet amplitude τ k p v.1 v.2 hv a b d e).symm

theorem analyticAt_curvature_parameter (x : Point) (a b d e : Index) :
    AnalyticAt ℂ (fun c : Parameters ι => curvature
      (metricField amplitude τ k p c) (inverseField amplitude τ k p c) x a b d e) 0 :=
  (analyticAt_curvature_joint amplitude τ k p (0, x)
    (FiniteWaveFamily.zero_mem_domain amplitude τ k p x) a b d e).comp
      (f := fun c : Parameters ι => (c, x)) (analyticAt_id.prod analyticAt_const)

theorem analyticAt_curvature_joint_real (u : Joint ι)
    (hu : u ∈ FiniteWaveFamily.domain amplitude τ k p) (a b d e : Index) :
    AnalyticAt ℝ (fun v : Joint ι => curvature
      (metricField amplitude τ k p v.1) (inverseField amplitude τ k p v.1) v.2 a b d e) u :=
  (analyticAt_curvature_joint amplitude τ k p u hu a b d e).restrictScalars

theorem analyticAt_curvature_entries_joint (u : Joint ι)
    (hu : u ∈ FiniteWaveFamily.domain amplitude τ k p) :
    AnalyticAt ℂ (fun v : Joint ι => fun a b d e => curvature
      (metricField amplitude τ k p v.1) (inverseField amplitude τ k p v.1) v.2 a b d e) u :=
  AnalyticAt.pi (fun a => AnalyticAt.pi (fun b => AnalyticAt.pi (fun d =>
    AnalyticAt.pi (fun e => analyticAt_curvature_joint amplitude τ k p u hu a b d e))))

theorem hasDerivAt_parameterLine (direction : Parameters ι) :
    HasDerivAt (parameterLine direction) direction 0 := by
  change HasDerivAt (fun s : ℂ => s • direction) direction 0
  simpa only [id_eq, one_smul] using! (hasDerivAt_id (0 : ℂ)).smul_const direction

/-- The genuine Fréchet derivative of the actual curvature map, applied to an
arbitrary finite parameter vector. Joint analyticity was established first. -/
theorem fderiv_curvature_parameter (direction : Parameters ι) (x : Point) (a b d e : Index) :
    fderiv ℂ (fun c : Parameters ι => curvature
      (metricField amplitude τ k p c) (inverseField amplitude τ k p c) x a b d e) 0 direction =
      linear (second amplitude τ k p direction x) a b d e := by
  have hf := (analyticAt_curvature_parameter amplitude τ k p x a b d e).differentiableAt.hasFDerivAt
  have hc := hf.comp_hasDerivAt_of_eq (0 : ℂ) (hasDerivAt_parameterLine direction)
    (parameterLine_zero direction).symm
  exact hc.unique (hasDerivAt_curvature_direction amplitude τ k p direction x a b d e)

theorem linear_second_sum (c : Parameters ι) (x : Point) (a b d e : Index) :
    linear (second amplitude τ k p c x) a b d e =
      ∑ j, c j * linear (hessian (amplitude j) (τ j) (k j) (p j) x) a b d e := by
  simp only [linear, second, div_eq_mul_inv]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_mul, add_mul, sub_mul, mul_assoc]

theorem fderiv_curvature_parameter_sum (direction : Parameters ι) (x : Point) (a b d e : Index) :
    fderiv ℂ (fun c : Parameters ι => curvature
      (metricField amplitude τ k p c) (inverseField amplitude τ k p c) x a b d e) 0 direction =
      ∑ j, direction j * linear (hessian (amplitude j) (τ j) (k j) (p j) x) a b d e := by
  rw [fderiv_curvature_parameter, linear_second_sum]

end ProjectiveTwistorEinsteinGerms.FiniteWaveGeometry
