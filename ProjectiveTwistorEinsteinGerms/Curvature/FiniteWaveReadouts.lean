module

public import ProjectiveTwistorEinsteinGerms.Curvature.FiniteWaveWeyl

/-!
# Original signed readouts of the actual finite wave metric's Weyl curvature

Both original minus-one-quarter epsilon contractions are retained. This is the
positive spin-wave family; independent negative waves and Lorentz pairing are
separate subsequent constructions.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FiniteWaveReadouts

open FixedTangent PlaneWaves CoordinateCurvature CoordinateFields FiniteWaveGeometry
open FiniteWaveFamily (Parameters Joint)
open WaveMetricGeometry (weyl)
open OrderZeroCurvature (readPlus readMinus)
open scoped BigOperators Topology

def readPlusLinear (a b d e : SpinIndex) : OrderZeroCurvature.Tensor →ₗ[ℂ] ℂ where
  toFun C := readPlus C a b d e
  map_add' C D := by
    simp [readPlus, mul_add, Finset.sum_add_distrib]
  map_smul' z C := by
    norm_num [readPlus, epsilonUpper, epsilonLower, Fin.sum_univ_two]
    ring

def readMinusLinear (a b d e : SpinIndex) : OrderZeroCurvature.Tensor →ₗ[ℂ] ℂ where
  toFun C := readMinus C a b d e
  map_add' C D := by
    simp [readMinus, mul_add, Finset.sum_add_distrib]
  map_smul' z C := by
    norm_num [readMinus, epsilonUpper, epsilonLower, Fin.sum_univ_two]
    ring

variable {ι : Type*} [Fintype ι]
variable (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)

theorem readPlus_linear_second_sum (direction : Parameters ι) (x : Point) (a b d e : SpinIndex) :
    readPlus (linear (second amplitude τ k p direction x)) a b d e =
      ∑ j, direction j * readPlus (linear (hessian (amplitude j) (τ j) (k j) (p j) x)) a b d e := by
  have ht : linear (second amplitude τ k p direction x) =
      ∑ j, direction j • linear (hessian (amplitude j) (τ j) (k j) (p j) x) := by
    funext a b d e
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      linear_second_sum amplitude τ k p direction x a b d e
  change readPlusLinear a b d e (linear (second amplitude τ k p direction x)) =
    ∑ j, direction j * readPlusLinear a b d e (linear (hessian (amplitude j) (τ j) (k j) (p j) x))
  rw [ht, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (readPlusLinear a b d e).map_smul (direction j) _

theorem readMinus_linear_second_sum (direction : Parameters ι) (x : Point) (a b d e : SpinIndex) :
    readMinus (linear (second amplitude τ k p direction x)) a b d e =
      ∑ j, direction j * readMinus (linear (hessian (amplitude j) (τ j) (k j) (p j) x)) a b d e := by
  have ht : linear (second amplitude τ k p direction x) =
      ∑ j, direction j • linear (hessian (amplitude j) (τ j) (k j) (p j) x) := by
    funext a b d e
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      linear_second_sum amplitude τ k p direction x a b d e
  change readMinusLinear a b d e (linear (second amplitude τ k p direction x)) =
    ∑ j, direction j * readMinusLinear a b d e (linear (hessian (amplitude j) (τ j) (k j) (p j) x))
  rw [ht, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (readMinusLinear a b d e).map_smul (direction j) _

theorem readPlus_linear_second_spin (κ lam μ : ι → SpinIndex → ℂ)
    (direction : Parameters ι) (x : Point) (a b d e : SpinIndex) :
    readPlus (linear (second amplitude τ (fun j => spinCovector (κ j) (lam j))
      (fun j => spinCovector (κ j) (μ j)) direction x)) a b d e =
      ∑ j, direction j * ((1 / 2 : ℂ) * amplitude j * (τ j : ℂ) ^ 2 * (determinant (lam j) (μ j)) ^ 2 *
        (κ j a * κ j b * κ j d * κ j e) *
          Complex.exp (Complex.I * (τ j : ℂ) * phase (spinCovector (κ j) (lam j)) x)) := by
  rw [readPlus_linear_second_sum]
  simp only [readPlus_linear_wave]

theorem readMinus_linear_second_spin (κ lam μ : ι → SpinIndex → ℂ)
    (direction : Parameters ι) (x : Point) (a b d e : SpinIndex) :
    readMinus (linear (second amplitude τ (fun j => spinCovector (κ j) (lam j))
      (fun j => spinCovector (κ j) (μ j)) direction x)) a b d e = 0 := by
  rw [readMinus_linear_second_sum]
  simp only [readMinus_linear_wave, mul_zero, Finset.sum_const_zero]

theorem analyticAt_readPlus_joint (u : Joint ι)
    (hu : u ∈ FiniteWaveFamily.domain amplitude τ k p) (a b d e : SpinIndex) :
    AnalyticAt ℂ (fun v : Joint ι => readPlus (weyl
      (metricField amplitude τ k p v.1) (inverseField amplitude τ k p v.1) v.2) a b d e) u := by
  unfold readPlus
  apply analyticAt_const.fun_mul
  apply Finset.analyticAt_fun_sum
  intro a' _
  apply Finset.analyticAt_fun_sum
  intro b' _
  apply Finset.analyticAt_fun_sum
  intro d' _
  apply Finset.analyticAt_fun_sum
  intro e' _
  exact analyticAt_const.fun_mul (FiniteWaveWeyl.analyticAt_weyl_joint amplitude τ k p u hu
    (a, a') (b, b') (d, d') (e, e'))

theorem analyticAt_readMinus_joint (u : Joint ι)
    (hu : u ∈ FiniteWaveFamily.domain amplitude τ k p) (a b d e : SpinIndex) :
    AnalyticAt ℂ (fun v : Joint ι => readMinus (weyl
      (metricField amplitude τ k p v.1) (inverseField amplitude τ k p v.1) v.2) a b d e) u := by
  unfold readMinus
  apply analyticAt_const.fun_mul
  apply Finset.analyticAt_fun_sum
  intro a' _
  apply Finset.analyticAt_fun_sum
  intro b' _
  apply Finset.analyticAt_fun_sum
  intro d' _
  apply Finset.analyticAt_fun_sum
  intro e' _
  exact analyticAt_const.fun_mul (FiniteWaveWeyl.analyticAt_weyl_joint amplitude τ k p u hu
    (a', a) (b', b) (d', d) (e', e))

theorem spin_hasDerivAt_readPlus (κ lam μ : ι → SpinIndex → ℂ)
    (direction : Parameters ι) (x : Point) (a b d e : SpinIndex) :
    HasDerivAt (fun s : ℂ => readPlus (weyl
      (metricField amplitude τ (fun j => spinCovector (κ j) (lam j))
        (fun j => spinCovector (κ j) (μ j)) (parameterLine direction s))
      (inverseField amplitude τ (fun j => spinCovector (κ j) (lam j))
        (fun j => spinCovector (κ j) (μ j)) (parameterLine direction s)) x) a b d e)
      (∑ j, direction j * ((1 / 2 : ℂ) * amplitude j * (τ j : ℂ) ^ 2 * (determinant (lam j) (μ j)) ^ 2 *
        (κ j a * κ j b * κ j d * κ j e) *
          Complex.exp (Complex.I * (τ j : ℂ) * phase (spinCovector (κ j) (lam j)) x))) 0 := by
  have h := WaveMetricGeometry.hasDerivAt_readPlus _ _
    (fun i j l m => FiniteWaveWeyl.spin_hasDerivAt_weyl amplitude τ κ lam μ direction x i j l m) a b d e
  exact h.congr_deriv (readPlus_linear_second_spin amplitude τ κ lam μ direction x a b d e)

theorem spin_hasDerivAt_readMinus (κ lam μ : ι → SpinIndex → ℂ)
    (direction : Parameters ι) (x : Point) (a b d e : SpinIndex) :
    HasDerivAt (fun s : ℂ => readMinus (weyl
      (metricField amplitude τ (fun j => spinCovector (κ j) (lam j))
        (fun j => spinCovector (κ j) (μ j)) (parameterLine direction s))
      (inverseField amplitude τ (fun j => spinCovector (κ j) (lam j))
        (fun j => spinCovector (κ j) (μ j)) (parameterLine direction s)) x) a b d e) 0 0 := by
  have h := WaveMetricGeometry.hasDerivAt_readMinus _ _
    (fun i j l m => FiniteWaveWeyl.spin_hasDerivAt_weyl amplitude τ κ lam μ direction x i j l m) a b d e
  exact h.congr_deriv (readMinus_linear_second_spin amplitude τ κ lam μ direction x a b d e)

theorem spin_fderiv_readPlus (κ lam μ : ι → SpinIndex → ℂ)
    (direction : Parameters ι) (x : Point) (a b d e : SpinIndex) :
    fderiv ℂ (fun c : Parameters ι => readPlus (weyl
      (metricField amplitude τ (fun j => spinCovector (κ j) (lam j)) (fun j => spinCovector (κ j) (μ j)) c)
      (inverseField amplitude τ (fun j => spinCovector (κ j) (lam j)) (fun j => spinCovector (κ j) (μ j)) c)
      x) a b d e) 0 direction =
      ∑ j, direction j * ((1 / 2 : ℂ) * amplitude j * (τ j : ℂ) ^ 2 * (determinant (lam j) (μ j)) ^ 2 *
        (κ j a * κ j b * κ j d * κ j e) *
          Complex.exp (Complex.I * (τ j : ℂ) * phase (spinCovector (κ j) (lam j)) x)) := by
  have hj := (analyticAt_readPlus_joint amplitude τ (fun j => spinCovector (κ j) (lam j))
    (fun j => spinCovector (κ j) (μ j)) (0, x)
    (FiniteWaveFamily.zero_mem_domain amplitude τ _ _ x) a b d e).comp
      (f := fun c : Parameters ι => (c, x)) (analyticAt_id.prod analyticAt_const)
  have hc := hj.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
    (hasDerivAt_parameterLine direction) (parameterLine_zero direction).symm
  exact hc.unique (spin_hasDerivAt_readPlus amplitude τ κ lam μ direction x a b d e)

theorem spin_fderiv_readMinus (κ lam μ : ι → SpinIndex → ℂ)
    (direction : Parameters ι) (x : Point) (a b d e : SpinIndex) :
    fderiv ℂ (fun c : Parameters ι => readMinus (weyl
      (metricField amplitude τ (fun j => spinCovector (κ j) (lam j)) (fun j => spinCovector (κ j) (μ j)) c)
      (inverseField amplitude τ (fun j => spinCovector (κ j) (lam j)) (fun j => spinCovector (κ j) (μ j)) c)
      x) a b d e) 0 direction = 0 := by
  have hj := (analyticAt_readMinus_joint amplitude τ (fun j => spinCovector (κ j) (lam j))
    (fun j => spinCovector (κ j) (μ j)) (0, x)
    (FiniteWaveFamily.zero_mem_domain amplitude τ _ _ x) a b d e).comp
      (f := fun c : Parameters ι => (c, x)) (analyticAt_id.prod analyticAt_const)
  have hc := hj.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℂ)
    (hasDerivAt_parameterLine direction) (parameterLine_zero direction).symm
  exact hc.unique (spin_hasDerivAt_readMinus amplitude τ κ lam μ direction x a b d e)

end ProjectiveTwistorEinsteinGerms.FiniteWaveReadouts
