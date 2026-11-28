module

public import ProjectiveTwistorEinsteinGerms.Curvature.CoordinateFields
public import ProjectiveTwistorEinsteinGerms.Curvature.RankOneMetric

/-!
# Actual null-wave metric curvature and its original flat readouts

All coordinate differentiability and inverse conditions are discharged on the
constructed metric fields. Curvature is the actual derivative/GammaGamma
definition, with output lowered in the last slot.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.WaveMetricGeometry

open FixedTangent PlaneWaves CoordinateCurvature CoordinateFields RankOneMetric
open scoped BigOperators Topology

theorem coordPartial_const_mul (c : ℂ) (f : Point → ℂ) (x : Point) (i : Index) :
    coordPartial i (fun y => c * f y) x = c * coordPartial i f x := by
  unfold coordPartial
  exact deriv_const_mul_field c

def scalar (amplitude : ℂ) (τ : ℝ) (k : Covector) (x : Point) : ℂ :=
  amplitude * Complex.exp (Complex.I * (τ : ℂ) * phase k x)

theorem hasDerivAt_scalar_line (amplitude : ℂ) (τ : ℝ) (k : Covector)
    (x : Point) (i : Index) :
    HasDerivAt (fun t : ℂ => scalar amplitude τ k (shift x i t))
      (Complex.I * (τ : ℂ) * k i * scalar amplitude τ k x) 0 := by
  simpa only [scalar, wave, mul_one] using
    hasDerivAt_wave_line amplitude τ k (fun _ => 1) x i i i

def waveFirst (amplitude : ℂ) (τ : ℝ) (k p : Covector) (x : Point) : First :=
  fun i b c => coordPartial i (fun y => wave amplitude τ k p y b c) x

theorem hasDerivAt_metric_line (s amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i b c : Index) :
    HasDerivAt (fun t : ℂ => waveMetric s amplitude τ k p (shift x i t) b c)
      (s * (Complex.I * (τ : ℂ) * k i * wave amplitude τ k p x b c)) 0 := by
  simp only [waveMetric_eq]
  exact ((hasDerivAt_wave_line amplitude τ k p x i b c).const_mul s).const_add
    (FixedTangent.metric b c)

theorem metricFirst_eq (s amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i b c : Index) :
    metricFirst (waveMetric s amplitude τ k p) x i b c =
      s * waveFirst amplitude τ k p x i b c := by
  change coordPartial i (fun y => waveMetric s amplitude τ k p y b c) x = _
  rw [show coordPartial i (fun y => waveMetric s amplitude τ k p y b c) x =
      s * (Complex.I * (τ : ℂ) * k i * wave amplitude τ k p x b c) from
        (hasDerivAt_metric_line s amplitude τ k p x i b c).deriv]
  simp only [waveFirst, partial_wave]

theorem metricSecond_eq (s amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i j b c : Index) :
    metricSecond (waveMetric s amplitude τ k p) x i j b c =
      s * hessian amplitude τ k p x i j b c := by
  unfold metricSecond
  simp only [metricFirst_eq, waveFirst, coordPartial_const_mul, hessian]

theorem lineDifferentiable_metricFirst (s amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i j b c : Index) :
    LineDifferentiable i (fun y => metricFirst (waveMetric s amplitude τ k p) y j b c) x := by
  unfold LineDifferentiable
  simp only [metricFirst_eq, waveFirst, partial_wave]
  simpa only [mul_assoc] using ((hasDerivAt_wave_line amplitude τ k p x i b c).const_mul
    (s * (Complex.I * (τ : ℂ) * k j))).differentiableAt

theorem inverse_eq (t : ℂ) (p : Covector) :
    RankOneMetric.inverse t p = metricInverse - t • (nullEndomorphism p * metricInverse) := by
  simp only [RankOneMetric.inverse, sub_mul, one_mul, smul_mul_assoc]

theorem waveInverse_apply (s amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (b c : Index) :
    waveInverse s amplitude τ k p x b c = metricInverse b c -
      s * scalar amplitude τ k x * (nullEndomorphism p * metricInverse) b c := by
  simp only [waveInverse, inverse_eq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, scalar]
  ring

theorem lineDifferentiable_inverse (s amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i b c : Index) :
    LineDifferentiable i (fun y => waveInverse s amplitude τ k p y b c) x := by
  have hf : (fun t : ℂ => waveInverse s amplitude τ k p (shift x i t) b c) =
      (fun t => metricInverse b c + (-s * (nullEndomorphism p * metricInverse) b c) *
        scalar amplitude τ k (shift x i t)) := by
    funext t
    rw [waveInverse_apply]
    ring
  unfold LineDifferentiable
  rw [hf]
  exact (((hasDerivAt_scalar_line amplitude τ k x i).const_mul
    (-s * (nullEndomorphism p * metricInverse) b c)).const_add (metricInverse b c)).differentiableAt

theorem hasDerivAt_inverse_parameter (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (b c : Index) :
    HasDerivAt (fun s : ℂ => waveInverse s amplitude τ k p x b c)
      (-scalar amplitude τ k x * (nullEndomorphism p * metricInverse) b c) 0 := by
  have hf : (fun s : ℂ => waveInverse s amplitude τ k p x b c) =
      (fun s => metricInverse b c + s *
        (-scalar amplitude τ k x * (nullEndomorphism p * metricInverse) b c)) := by
    funext s
    rw [waveInverse_apply]
    ring
  rw [hf]
  simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℂ)).mul_const
    (-scalar amplitude τ k x * (nullEndomorphism p * metricInverse) b c)).const_add
      (metricInverse b c)

theorem waveFirst_symmetric (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i b c : Index) :
    waveFirst amplitude τ k p x i b c = waveFirst amplitude τ k p x i c b := by
  unfold waveFirst
  simp only [partial_wave]
  simp only [wave]
  ring

theorem hessian_comm (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i j b c : Index) :
    hessian amplitude τ k p x i j b c = hessian amplitude τ k p x j i b c := by
  simp only [hessian, second_partial_wave]
  ring

theorem curvature_eq_scaled_connection (s amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (hp : pairing p p = 0) (x : Point) (a b c d : Index) :
    curvature (waveMetric s amplitude τ k p) (waveInverse s amplitude τ k p) x a b c d =
      fromLoweredConnection (waveInverse s amplitude τ k p x)
        (fun i j l => s * waveFirst amplitude τ k p x i j l)
        (fun i j l m => s * hessian amplitude τ k p x i j l m) a b c d := by
  have hi : ∀ᶠ y in 𝓝 x, waveMetric s amplitude τ k p y * waveInverse s amplitude τ k p y = 1 :=
    Filter.Eventually.of_forall (fun y =>
      (deformed_inverse (s * amplitude * Complex.exp (Complex.I * (τ : ℂ) * phase k y)) p hp).1)
  have hf : metricFirst (waveMetric s amplitude τ k p) x =
      fun i j l => s * waveFirst amplitude τ k p x i j l := by
    funext i j l
    exact metricFirst_eq s amplitude τ k p x i j l
  have hs : metricSecond (waveMetric s amplitude τ k p) x =
      fun i j l m => s * hessian amplitude τ k p x i j l m := by
    funext i j l m
    exact metricSecond_eq s amplitude τ k p x i j l m
  rw [curvature_eq_fromLoweredConnection _ _ x hi
    (fun i j l => (hasDerivAt_metric_line s amplitude τ k p x i j l).differentiableAt)
    (fun i j l m => lineDifferentiable_metricFirst s amplitude τ k p x i j l m)
    (fun i j l => lineDifferentiable_inverse s amplitude τ k p x i j l) a b c d,
    hf, hs]

/-- The derivative is of the constructed metric's actual connection curvature;
all inverse and coordinate differentiability hypotheses have been discharged. -/
theorem hasDerivAt_curvature (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (hp : pairing p p = 0) (x : Point) (a b c d : Index) :
    HasDerivAt (fun s : ℂ =>
      curvature (waveMetric s amplitude τ k p) (waveInverse s amplitude τ k p) x a b c d)
      (linear (hessian amplitude τ k p x) a b c d) 0 := by
  have hc : (fun s : ℂ =>
      curvature (waveMetric s amplitude τ k p) (waveInverse s amplitude τ k p) x a b c d) =
      (fun s => fromLoweredConnection (waveInverse s amplitude τ k p x)
        (fun i j l => s * waveFirst amplitude τ k p x i j l)
        (fun i j l m => s * hessian amplitude τ k p x i j l m) a b c d) :=
    funext (fun s => curvature_eq_scaled_connection s amplitude τ k p hp x a b c d)
  rw [hc]
  exact hasDerivAt_flat_curvature (fun s => waveInverse s amplitude τ k p x)
    (fun i j => -scalar amplitude τ k x * (nullEndomorphism p * metricInverse) i j)
    (fun i j => hasDerivAt_inverse_parameter amplitude τ k p x i j)
    (waveFirst amplitude τ k p x) (hessian amplitude τ k p x)
    (waveFirst_symmetric amplitude τ k p x) (hessian_comm amplitude τ k p x) a b c d

theorem hasDerivAt_curvature_wedge (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (hp : pairing p p = 0) (x : Point) (a b c d : Index) :
    HasDerivAt (fun s : ℂ =>
      curvature (waveMetric s amplitude τ k p) (waveInverse s amplitude τ k p) x a b c d)
      (-(1 / 2 : ℂ) * amplitude * (τ : ℂ) ^ 2 * wedge k p a b * wedge k p c d *
        Complex.exp (Complex.I * (τ : ℂ) * phase k x)) 0 :=
  (hasDerivAt_curvature amplitude τ k p hp x a b c d).congr_deriv
    (linear_wave amplitude τ k p x a b c d)

theorem spin_hasDerivAt_curvature (amplitude : ℂ) (τ : ℝ) (k : Covector)
    (κ μ : SpinIndex → ℂ) (x : Point) (a b c d : Index) :
    HasDerivAt (fun s : ℂ => curvature
      (waveMetric s amplitude τ k (spinCovector κ μ))
      (waveInverse s amplitude τ k (spinCovector κ μ)) x a b c d)
      (linear (hessian amplitude τ k (spinCovector κ μ) x) a b c d) 0 :=
  hasDerivAt_curvature amplitude τ k (spinCovector κ μ) (spin_null κ μ) x a b c d

theorem hasDerivAt_readPlus (T : ℂ → OrderZeroCurvature.Tensor) (T' : OrderZeroCurvature.Tensor)
    (h : ∀ i j k l, HasDerivAt (fun s => T s i j k l) (T' i j k l) 0)
    (a b c d : SpinIndex) :
    HasDerivAt (fun s : ℂ => OrderZeroCurvature.readPlus (T s) a b c d)
      (OrderZeroCurvature.readPlus T' a b c d) 0 := by
  unfold OrderZeroCurvature.readPlus
  exact (HasDerivAt.fun_sum (fun (a' : SpinIndex) _ =>
    HasDerivAt.fun_sum (fun b' _ => HasDerivAt.fun_sum (fun c' _ =>
      HasDerivAt.fun_sum (fun d' _ => (h (a, a') (b, b') (c, c') (d, d')).const_mul
        (epsilonUpper a' b' * epsilonUpper c' d')))))).const_mul (-(1 / 4 : ℂ))

theorem hasDerivAt_readMinus (T : ℂ → OrderZeroCurvature.Tensor) (T' : OrderZeroCurvature.Tensor)
    (h : ∀ i j k l, HasDerivAt (fun s => T s i j k l) (T' i j k l) 0)
    (a b c d : SpinIndex) :
    HasDerivAt (fun s : ℂ => OrderZeroCurvature.readMinus (T s) a b c d)
      (OrderZeroCurvature.readMinus T' a b c d) 0 := by
  unfold OrderZeroCurvature.readMinus
  exact (HasDerivAt.fun_sum (fun (a' : SpinIndex) _ =>
    HasDerivAt.fun_sum (fun b' _ => HasDerivAt.fun_sum (fun c' _ =>
      HasDerivAt.fun_sum (fun d' _ => (h (a', a) (b', b) (c', c) (d', d)).const_mul
        (epsilonUpper a' b' * epsilonUpper c' d')))))).const_mul (-(1 / 4 : ℂ))

theorem spin_hasDerivAt_readPlus (amplitude : ℂ) (τ : ℝ)
    (κ lam μ : SpinIndex → ℂ) (x : Point) (a b c d : SpinIndex) :
    HasDerivAt (fun s : ℂ => OrderZeroCurvature.readPlus
      (curvature (waveMetric s amplitude τ (spinCovector κ lam) (spinCovector κ μ))
        (waveInverse s amplitude τ (spinCovector κ lam) (spinCovector κ μ)) x) a b c d)
      ((1 / 2 : ℂ) * amplitude * (τ : ℂ) ^ 2 * (determinant lam μ) ^ 2 *
        (κ a * κ b * κ c * κ d) *
          Complex.exp (Complex.I * (τ : ℂ) * phase (spinCovector κ lam) x)) 0 := by
  have h := hasDerivAt_readPlus
    (fun s => curvature (waveMetric s amplitude τ (spinCovector κ lam) (spinCovector κ μ))
      (waveInverse s amplitude τ (spinCovector κ lam) (spinCovector κ μ)) x)
    (linear (hessian amplitude τ (spinCovector κ lam) (spinCovector κ μ) x))
    (fun i j k l => spin_hasDerivAt_curvature amplitude τ (spinCovector κ lam) κ μ x i j k l)
    a b c d
  exact h.congr_deriv (readPlus_linear_wave amplitude τ κ lam μ x a b c d)

theorem spin_hasDerivAt_readMinus (amplitude : ℂ) (τ : ℝ)
    (κ lam μ : SpinIndex → ℂ) (x : Point) (a b c d : SpinIndex) :
    HasDerivAt (fun s : ℂ => OrderZeroCurvature.readMinus
      (curvature (waveMetric s amplitude τ (spinCovector κ lam) (spinCovector κ μ))
        (waveInverse s amplitude τ (spinCovector κ lam) (spinCovector κ μ)) x) a b c d) 0 0 := by
  have h := hasDerivAt_readMinus
    (fun s => curvature (waveMetric s amplitude τ (spinCovector κ lam) (spinCovector κ μ))
      (waveInverse s amplitude τ (spinCovector κ lam) (spinCovector κ μ)) x)
    (linear (hessian amplitude τ (spinCovector κ lam) (spinCovector κ μ) x))
    (fun i j k l => spin_hasDerivAt_curvature amplitude τ (spinCovector κ lam) κ μ x i j k l)
    a b c d
  exact h.congr_deriv (readMinus_linear_wave amplitude τ κ lam μ x a b c d)

theorem waveInverse_zero (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (b c : Index) :
    waveInverse 0 amplitude τ k p x b c = metricInverse b c := by
  simp [waveInverse_apply]

theorem curvature_zero (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (hp : pairing p p = 0) (x : Point) (a b c d : Index) :
    curvature (waveMetric 0 amplitude τ k p) (waveInverse 0 amplitude τ k p) x a b c d = 0 := by
  rw [curvature_eq_scaled_connection 0 amplitude τ k p hp x a b c d]
  simp [fromLoweredConnection, lowerConnection, derivativeLowerConnection]

theorem ricci_linear_spin_wave (amplitude : ℂ) (τ : ℝ)
    (κ lam μ : SpinIndex → ℂ) (x : Point) (b c : Index) :
    OrderZeroCurvature.ricci
      (linear (hessian amplitude τ (spinCovector κ lam) (spinCovector κ μ) x)) b c = 0 := by
  unfold OrderZeroCurvature.ricci
  simp only [linear_wave, spin_wedge, Fintype.sum_prod_type, Fin.sum_univ_two]
  generalize epsilonLower 0 b.2 = u0
  generalize epsilonLower 1 b.2 = u1
  generalize epsilonLower c.2 0 = v0
  generalize epsilonLower c.2 1 = v1
  norm_num [metricInverse, epsilonUpper, epsilonLower]
  ring

/-- Actual Ricci trace using the same varying inverse as the metric curvature. -/
def ricci (g inverse : MetricField) (x : Point) (b c : Index) : ℂ :=
  ∑ a, ∑ d, inverse x a d * curvature g inverse x a b c d

theorem spin_hasDerivAt_ricci (amplitude : ℂ) (τ : ℝ)
    (κ lam μ : SpinIndex → ℂ) (x : Point) (b c : Index) :
    HasDerivAt (fun s : ℂ =>
      ricci (waveMetric s amplitude τ (spinCovector κ lam) (spinCovector κ μ))
        (waveInverse s amplitude τ (spinCovector κ lam) (spinCovector κ μ)) x b c) 0 0 := by
  have he := HasDerivAt.fun_sum (u := Finset.univ) (fun (a : Index) _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun d _ =>
      (hasDerivAt_inverse_parameter amplitude τ (spinCovector κ lam) (spinCovector κ μ) x a d).fun_mul
        (spin_hasDerivAt_curvature amplitude τ (spinCovector κ lam) κ μ x a b c d)))
  simp only [curvature_zero amplitude τ (spinCovector κ lam) (spinCovector κ μ)
    (spin_null κ μ) x, waveInverse_zero, mul_zero, zero_add] at he
  exact he.congr_deriv (ricci_linear_spin_wave amplitude τ κ lam μ x b c)

theorem hasDerivAt_metric_parameter (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (b c : Index) :
    HasDerivAt (fun s : ℂ => waveMetric s amplitude τ k p x b c)
      (wave amplitude τ k p x b c) 0 := by
  simp only [waveMetric_eq]
  simpa only [id_eq, one_mul] using
    ((hasDerivAt_id (0 : ℂ)).mul_const (wave amplitude τ k p x b c)).const_add
      (FixedTangent.metric b c)

theorem ricci_zero (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (hp : pairing p p = 0) (x : Point) (b c : Index) :
    ricci (waveMetric 0 amplitude τ k p) (waveInverse 0 amplitude τ k p) x b c = 0 := by
  simp [ricci, curvature_zero amplitude τ k p hp x]

def scalarCurvature (g inverse : MetricField) (x : Point) : ℂ :=
  ∑ b, ∑ c, inverse x b c * ricci g inverse x b c

def schouten (g inverse : MetricField) (x : Point) (b c : Index) : ℂ :=
  (ricci g inverse x b c - scalarCurvature g inverse x / 6 * g x b c) / 2

def weyl (g inverse : MetricField) (x : Point) (a b c d : Index) : ℂ :=
  curvature g inverse x a b c d - g x a d * schouten g inverse x b c +
    g x b d * schouten g inverse x a c + g x a c * schouten g inverse x b d -
      g x b c * schouten g inverse x a d

theorem scalarCurvature_zero (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (hp : pairing p p = 0) (x : Point) :
    scalarCurvature (waveMetric 0 amplitude τ k p) (waveInverse 0 amplitude τ k p) x = 0 := by
  simp [scalarCurvature, ricci_zero amplitude τ k p hp x]

theorem schouten_zero (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (hp : pairing p p = 0) (x : Point) (b c : Index) :
    schouten (waveMetric 0 amplitude τ k p) (waveInverse 0 amplitude τ k p) x b c = 0 := by
  simp [schouten, ricci_zero amplitude τ k p hp x, scalarCurvature_zero amplitude τ k p hp x]

theorem spin_hasDerivAt_scalarCurvature (amplitude : ℂ) (τ : ℝ)
    (κ lam μ : SpinIndex → ℂ) (x : Point) :
    HasDerivAt (fun s : ℂ =>
      scalarCurvature (waveMetric s amplitude τ (spinCovector κ lam) (spinCovector κ μ))
        (waveInverse s amplitude τ (spinCovector κ lam) (spinCovector κ μ)) x) 0 0 := by
  have he := HasDerivAt.fun_sum (u := Finset.univ) (fun (b : Index) _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun c _ =>
      (hasDerivAt_inverse_parameter amplitude τ (spinCovector κ lam) (spinCovector κ μ) x b c).fun_mul
        (spin_hasDerivAt_ricci amplitude τ κ lam μ x b c)))
  simpa [scalarCurvature, ricci_zero amplitude τ (spinCovector κ lam) (spinCovector κ μ)
    (spin_null κ μ) x] using he

theorem spin_hasDerivAt_schouten (amplitude : ℂ) (τ : ℝ)
    (κ lam μ : SpinIndex → ℂ) (x : Point) (b c : Index) :
    HasDerivAt (fun s : ℂ =>
      schouten (waveMetric s amplitude τ (spinCovector κ lam) (spinCovector κ μ))
        (waveInverse s amplitude τ (spinCovector κ lam) (spinCovector κ μ)) x b c) 0 0 := by
  have he := ((spin_hasDerivAt_ricci amplitude τ κ lam μ x b c).fun_sub
    (((spin_hasDerivAt_scalarCurvature amplitude τ κ lam μ x).div_const 6).fun_mul
      (hasDerivAt_metric_parameter amplitude τ (spinCovector κ lam) (spinCovector κ μ) x b c))).div_const 2
  simpa [schouten, scalarCurvature_zero amplitude τ (spinCovector κ lam) (spinCovector κ μ)
    (spin_null κ μ) x] using he

theorem spin_hasDerivAt_weyl (amplitude : ℂ) (τ : ℝ)
    (κ lam μ : SpinIndex → ℂ) (x : Point) (a b c d : Index) :
    HasDerivAt (fun s : ℂ =>
      weyl (waveMetric s amplitude τ (spinCovector κ lam) (spinCovector κ μ))
        (waveInverse s amplitude τ (spinCovector κ lam) (spinCovector κ μ)) x a b c d)
      (linear (hessian amplitude τ (spinCovector κ lam) (spinCovector κ μ) x) a b c d) 0 := by
  have hm := hasDerivAt_metric_parameter amplitude τ (spinCovector κ lam) (spinCovector κ μ) x
  have hs := spin_hasDerivAt_schouten amplitude τ κ lam μ x
  have he := ((((spin_hasDerivAt_curvature amplitude τ (spinCovector κ lam) κ μ x a b c d).fun_sub
    ((hm a d).fun_mul (hs b c))).fun_add ((hm b d).fun_mul (hs a c))).fun_add
      ((hm a c).fun_mul (hs b d))).fun_sub ((hm b c).fun_mul (hs a d))
  simpa [weyl, schouten_zero amplitude τ (spinCovector κ lam) (spinCovector κ μ)
    (spin_null κ μ) x] using he

/-- Both source readouts now start at the metric's actual Weyl tensor. -/
theorem spin_hasDerivAt_weyl_readPlus (amplitude : ℂ) (τ : ℝ)
    (κ lam μ : SpinIndex → ℂ) (x : Point) (a b c d : SpinIndex) :
    HasDerivAt (fun s : ℂ => OrderZeroCurvature.readPlus
      (weyl (waveMetric s amplitude τ (spinCovector κ lam) (spinCovector κ μ))
        (waveInverse s amplitude τ (spinCovector κ lam) (spinCovector κ μ)) x) a b c d)
      ((1 / 2 : ℂ) * amplitude * (τ : ℂ) ^ 2 * (determinant lam μ) ^ 2 *
        (κ a * κ b * κ c * κ d) *
          Complex.exp (Complex.I * (τ : ℂ) * phase (spinCovector κ lam) x)) 0 := by
  have h := hasDerivAt_readPlus
    (fun s => weyl (waveMetric s amplitude τ (spinCovector κ lam) (spinCovector κ μ))
      (waveInverse s amplitude τ (spinCovector κ lam) (spinCovector κ μ)) x)
    (linear (hessian amplitude τ (spinCovector κ lam) (spinCovector κ μ) x))
    (spin_hasDerivAt_weyl amplitude τ κ lam μ x) a b c d
  exact h.congr_deriv (readPlus_linear_wave amplitude τ κ lam μ x a b c d)

theorem spin_hasDerivAt_weyl_readMinus (amplitude : ℂ) (τ : ℝ)
    (κ lam μ : SpinIndex → ℂ) (x : Point) (a b c d : SpinIndex) :
    HasDerivAt (fun s : ℂ => OrderZeroCurvature.readMinus
      (weyl (waveMetric s amplitude τ (spinCovector κ lam) (spinCovector κ μ))
        (waveInverse s amplitude τ (spinCovector κ lam) (spinCovector κ μ)) x) a b c d) 0 0 := by
  have h := hasDerivAt_readMinus
    (fun s => weyl (waveMetric s amplitude τ (spinCovector κ lam) (spinCovector κ μ))
      (waveInverse s amplitude τ (spinCovector κ lam) (spinCovector κ μ)) x)
    (linear (hessian amplitude τ (spinCovector κ lam) (spinCovector κ μ) x))
    (spin_hasDerivAt_weyl amplitude τ κ lam μ x) a b c d
  exact h.congr_deriv (readMinus_linear_wave amplitude τ κ lam μ x a b c d)

theorem waveMetric_symmetric (s amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (b c : Index) :
    waveMetric s amplitude τ k p x b c = waveMetric s amplitude τ k p x c b := by
  simp only [waveMetric_eq, wave]
  rw [FixedTangent.metric_symmetric b c]
  ring

theorem metricFirst_symmetric (s amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i b c : Index) :
    metricFirst (waveMetric s amplitude τ k p) x i b c =
      metricFirst (waveMetric s amplitude τ k p) x i c b := by
  rw [metricFirst_eq, metricFirst_eq, waveFirst_symmetric amplitude τ k p x i b c]

theorem connection_torsion_free (s amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (b c m : Index) :
    connection (waveMetric s amplitude τ k p) (waveInverse s amplitude τ k p) x b c m =
      connection (waveMetric s amplitude τ k p) (waveInverse s amplitude τ k p) x c b m := by
  simp only [connection, Matrix.mulVec, dotProduct]
  apply Finset.sum_congr rfl
  intro n _
  congr 1
  unfold lowerConnection
  rw [metricFirst_symmetric s amplitude τ k p x n b c]
  ring

theorem connection_metric_compatible (s amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (hp : pairing p p = 0) (x : Point) (a b c : Index) :
    metricFirst (waveMetric s amplitude τ k p) x a b c =
      (∑ m, waveMetric s amplitude τ k p x c m *
        connection (waveMetric s amplitude τ k p) (waveInverse s amplitude τ k p) x a b m) +
      ∑ m, waveMetric s amplitude τ k p x b m *
        connection (waveMetric s amplitude τ k p) (waveInverse s amplitude τ k p) x a c m := by
  have hi : waveMetric s amplitude τ k p x * waveInverse s amplitude τ k p x = 1 :=
    (deformed_inverse (s * amplitude * Complex.exp (Complex.I * (τ : ℂ) * phase k x)) p hp).1
  rw [lower_connection _ _ x hi a b c, lower_connection _ _ x hi a c b]
  exact (lowerConnection_metric_compatibility _
    (metricFirst_symmetric s amplitude τ k p x) a b c).symm

end ProjectiveTwistorEinsteinGerms.WaveMetricGeometry
