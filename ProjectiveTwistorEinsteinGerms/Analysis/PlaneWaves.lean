module

public import ProjectiveTwistorEinsteinGerms.Analysis.FiniteProfiles
public import ProjectiveTwistorEinsteinGerms.Curvature.CoordinateLinearization

/-!
# Actual four-variable waves and the original signed readouts

Coordinate partials are ordinary complex derivatives along actual coordinate
lines. The Hessian is computed from the exponential metric variation itself.
This does not yet construct an analytic Einstein family or its physical gauge.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.PlaneWaves

open FixedTangent CoordinateCurvature OrderZeroCurvature
open scoped BigOperators

abbrev Covector := Index → ℂ
abbrev Point := Index → ℂ

def shift (x : Point) (i : Index) (t : ℂ) : Point :=
  fun j => x j + if j = i then t else 0

def coordPartial (i : Index) (f : Point → ℂ) (x : Point) : ℂ :=
  deriv (fun t : ℂ => f (shift x i t)) 0

def phase (k : Covector) (x : Point) : ℂ := ∑ i, k i * x i

theorem phase_shift (k : Covector) (x : Point) (i : Index) (t : ℂ) :
    phase k (shift x i t) = phase k x + k i * t := by
  simp [phase, shift, mul_add, Finset.sum_add_distrib, mul_ite]

theorem analyticAt_phase (k : Covector) (x : Point) : AnalyticAt ℂ (phase k) x := by
  unfold phase
  apply Finset.analyticAt_fun_sum
  intro i _
  exact analyticAt_const.mul ((ContinuousLinearMap.proj i : Point →L[ℂ] ℂ).analyticAt x)

def wave (amplitude : ℂ) (τ : ℝ) (k p : Covector) (x : Point)
    (b c : Index) : ℂ :=
  amplitude * p b * p c * Complex.exp (Complex.I * (τ : ℂ) * phase k x)

theorem analyticAt_wave (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (b c : Index) : AnalyticAt ℂ (fun y => wave amplitude τ k p y b c) x := by
  unfold wave
  exact analyticAt_const.mul ((analyticAt_const.mul (analyticAt_phase k x)).cexp')

/-- The flat first variation of the connection-jet formula. The inverse path
is arbitrary but differentiable: no Einstein or inverse existence is assumed. -/
theorem hasDerivAt_flat_curvature (inverse : ℂ → Matrix Index Index ℂ)
    (inverse' : Matrix Index Index ℂ)
    (hi : ∀ m n, HasDerivAt (fun s => inverse s m n) (inverse' m n) 0)
    (first : First) (second : Second)
    (hsym : ∀ a b c, first a b c = first a c b)
    (hcomm : ∀ a b c d, second a b c d = second b a c d)
    (a b c d : Index) :
    HasDerivAt (fun s : ℂ => fromLoweredConnection (inverse s)
      (fun i j k => s * first i j k) (fun i j k l => s * second i j k l) a b c d)
      (linear second a b c d) 0 := by
  have hq : HasDerivAt (fun s => quadratic (inverse s) first a b c d)
      (quadratic inverse' first a b c d) 0 := by
    unfold quadratic
    exact HasDerivAt.fun_sum (fun m _ => HasDerivAt.fun_sum
      (fun n _ => (hi m n).mul_const _))
  have hfun : (fun s : ℂ => fromLoweredConnection (inverse s)
      (fun i j k => s * first i j k) (fun i j k l => s * second i j k l) a b c d) =
      (fun s => s * linear second a b c d + s ^ 2 * quadratic (inverse s) first a b c d) :=
    funext (fun s => flat_scaled_curvature s (inverse s) first second hsym hcomm a b c d)
  rw [hfun]
  have he := ((hasDerivAt_id (0 : ℂ)).mul_const (linear second a b c d)).fun_add
    (((hasDerivAt_id (0 : ℂ)).fun_mul (hasDerivAt_id (0 : ℂ))).fun_mul hq)
  simpa only [id_eq, mul_zero, zero_mul, one_mul, add_zero, zero_add, pow_two] using he

theorem hasDerivAt_wave_line (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i b c : Index) :
    HasDerivAt (fun t : ℂ => wave amplitude τ k p (shift x i t) b c)
      (Complex.I * (τ : ℂ) * k i * wave amplitude τ k p x b c) 0 := by
  simp only [wave, phase_shift]
  have he := ((((hasDerivAt_id (0 : ℂ)).const_mul (k i)).const_add (phase k x)).const_mul
    (Complex.I * (τ : ℂ))).cexp.const_mul (amplitude * p b * p c)
  convert he using 1
  · rfl
  · simp only [id_eq, mul_zero, add_zero, mul_one]
    ring

theorem partial_wave (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i b c : Index) :
    coordPartial i (fun y => wave amplitude τ k p y b c) x =
      Complex.I * (τ : ℂ) * k i * wave amplitude τ k p x b c :=
  (hasDerivAt_wave_line amplitude τ k p x i b c).deriv

theorem second_partial_wave (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i j b c : Index) :
    coordPartial i (fun y => coordPartial j (fun z => wave amplitude τ k p z b c) y) x =
      -(τ : ℂ) ^ 2 * k i * k j * wave amplitude τ k p x b c := by
  simp only [partial_wave]
  unfold coordPartial
  have he := (hasDerivAt_wave_line amplitude τ k p x i b c).const_mul
    (Complex.I * (τ : ℂ) * k j)
  rw [he.deriv]
  linear_combination (τ : ℂ) ^ 2 * k i * k j * wave amplitude τ k p x b c * Complex.I_sq

def hessian (amplitude : ℂ) (τ : ℝ) (k p : Covector) (x : Point) : Second :=
  fun i j b c => coordPartial i (fun y => coordPartial j (fun z => wave amplitude τ k p z b c) y) x

def wedge (k p : Covector) (a b : Index) : ℂ := k a * p b - k b * p a

theorem linear_wave (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (a b c d : Index) :
    linear (hessian amplitude τ k p x) a b c d =
      -(1 / 2 : ℂ) * amplitude * (τ : ℂ) ^ 2 *
        wedge k p a b * wedge k p c d *
          Complex.exp (Complex.I * (τ : ℂ) * phase k x) := by
  unfold linear hessian
  simp only [second_partial_wave]
  simp only [wave, wedge]
  ring

def spinCovector (κ lam : SpinIndex → ℂ) : Covector := fun a => κ a.1 * lam a.2

def determinant (lam μ : SpinIndex → ℂ) : ℂ := lam 0 * μ 1 - lam 1 * μ 0

theorem spin_wedge (κ lam μ : SpinIndex → ℂ) (a b : Index) :
    wedge (spinCovector κ lam) (spinCovector κ μ) a b =
      κ a.1 * κ b.1 * determinant lam μ * epsilonLower a.2 b.2 := by
  rcases a with ⟨a, a'⟩
  rcases b with ⟨b, b'⟩
  fin_cases a' <;> fin_cases b' <;> norm_num [wedge, spinCovector, determinant, epsilonLower] <;>
    ring

theorem readPlus_linear_wave (amplitude : ℂ) (τ : ℝ)
    (κ lam μ : SpinIndex → ℂ) (x : Point) (a b c d : SpinIndex) :
    readPlus (linear (hessian amplitude τ (spinCovector κ lam) (spinCovector κ μ) x)) a b c d =
      (1 / 2 : ℂ) * amplitude * (τ : ℂ) ^ 2 * (determinant lam μ) ^ 2 *
        (κ a * κ b * κ c * κ d) *
          Complex.exp (Complex.I * (τ : ℂ) * phase (spinCovector κ lam) x) := by
  simp only [readPlus, linear_wave, spin_wedge, Fin.sum_univ_two]
  norm_num [epsilonUpper, epsilonLower]
  ring

theorem readMinus_linear_wave (amplitude : ℂ) (τ : ℝ)
    (κ lam μ : SpinIndex → ℂ) (x : Point) (a b c d : SpinIndex) :
    readMinus (linear (hessian amplitude τ (spinCovector κ lam) (spinCovector κ μ) x)) a b c d =
      0 := by
  simp only [readMinus, linear_wave, spin_wedge, Fin.sum_univ_two]
  generalize epsilonLower a b = eab
  generalize epsilonLower c d = ecd
  norm_num [epsilonUpper, epsilonLower]
  ring

def pairing (k p : Covector) : ℂ := ∑ a, ∑ b, metricInverse a b * k a * p b

theorem spin_pairing_zero (κ lam μ : SpinIndex → ℂ) :
    pairing (spinCovector κ lam) (spinCovector κ μ) = 0 := by
  norm_num [pairing, spinCovector, Fintype.sum_prod_type, Fin.sum_univ_two,
    metricInverse, epsilonUpper, epsilonLower]
  ring

theorem spin_null (κ lam : SpinIndex → ℂ) :
    pairing (spinCovector κ lam) (spinCovector κ lam) = 0 := spin_pairing_zero κ lam lam

end ProjectiveTwistorEinsteinGerms.PlaneWaves
