module

public import ProjectiveTwistorEinsteinGerms.Curvature.WaveMetricGeometry

/-!
# Actual null-transverse plane-wave trace and independent negative waves

The original inverse metric and signed contractions are used. The primed
polarization shares its primed factor, rather than the positive family's
unprimed factor. Reality and Lorentz pairing are not assumed here.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.PlaneWaveTrace

open FixedTangent PlaneWaves CoordinateCurvature
open OrderZeroCurvature (readPlus readMinus)
open scoped BigOperators

theorem pairing_comm (k p : Covector) : pairing k p = pairing p k := by
  norm_num [pairing, Fintype.sum_prod_type, Fin.sum_univ_two,
    metricInverse, epsilonUpper, epsilonLower]
  ring

theorem ricci_linear_wave_formula (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (b c : Index) :
    OrderZeroCurvature.ricci (linear (hessian amplitude τ k p x)) b c =
      -(1 / 2 : ℂ) * amplitude * (τ : ℂ) ^ 2 * Complex.exp (Complex.I * (τ : ℂ) * phase k x) *
        (pairing k p * p b * k c - pairing k k * p b * p c -
          pairing p p * k b * k c + pairing p k * k b * p c) := by
  norm_num [OrderZeroCurvature.ricci, linear_wave, pairing, wedge,
    Fintype.sum_prod_type, Fin.sum_univ_two, metricInverse, epsilonUpper, epsilonLower]
  ring

theorem ricci_linear_wave_of_null_transverse (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (hkk : pairing k k = 0) (hpp : pairing p p = 0) (hkp : pairing k p = 0)
    (x : Point) (b c : Index) :
    OrderZeroCurvature.ricci (linear (hessian amplitude τ k p x)) b c = 0 := by
  rw [ricci_linear_wave_formula, pairing_comm p k, hkp, hkk, hpp]
  ring

theorem primed_spin_pairing_zero (κ lam μ : SpinIndex → ℂ) :
    pairing (spinCovector lam κ) (spinCovector μ κ) = 0 := by
  norm_num [pairing, spinCovector, Fintype.sum_prod_type, Fin.sum_univ_two,
    metricInverse, epsilonUpper, epsilonLower]
  ring

theorem ricci_linear_primed_spin_wave (amplitude : ℂ) (τ : ℝ)
    (κ lam μ : SpinIndex → ℂ) (x : Point) (b c : Index) :
    OrderZeroCurvature.ricci
      (linear (hessian amplitude τ (spinCovector lam κ) (spinCovector μ κ) x)) b c = 0 :=
  ricci_linear_wave_of_null_transverse amplitude τ _ _
    (primed_spin_pairing_zero κ lam lam) (primed_spin_pairing_zero κ μ μ)
    (primed_spin_pairing_zero κ lam μ) x b c

theorem primed_spin_wedge (κ lam μ : SpinIndex → ℂ) (a b : Index) :
    wedge (spinCovector lam κ) (spinCovector μ κ) a b =
      determinant lam μ * epsilonLower a.1 b.1 * κ a.2 * κ b.2 := by
  rcases a with ⟨a, a'⟩
  rcases b with ⟨b, b'⟩
  fin_cases a <;> fin_cases b <;> norm_num [wedge, spinCovector, determinant, epsilonLower] <;>
    ring

theorem readPlus_linear_primed_wave (amplitude : ℂ) (τ : ℝ)
    (κ lam μ : SpinIndex → ℂ) (x : Point) (a b c d : SpinIndex) :
    readPlus (linear (hessian amplitude τ (spinCovector lam κ) (spinCovector μ κ) x)) a b c d = 0 := by
  simp only [readPlus, linear_wave, primed_spin_wedge, Fin.sum_univ_two]
  generalize epsilonLower a b = eab
  generalize epsilonLower c d = ecd
  norm_num [epsilonUpper, epsilonLower]
  ring

theorem readMinus_linear_primed_wave (amplitude : ℂ) (τ : ℝ)
    (κ lam μ : SpinIndex → ℂ) (x : Point) (a b c d : SpinIndex) :
    readMinus (linear (hessian amplitude τ (spinCovector lam κ) (spinCovector μ κ) x)) a b c d =
      (1 / 2 : ℂ) * amplitude * (τ : ℂ) ^ 2 * (determinant lam μ) ^ 2 *
        (κ a * κ b * κ c * κ d) *
          Complex.exp (Complex.I * (τ : ℂ) * phase (spinCovector lam κ) x) := by
  simp only [readMinus, linear_wave, primed_spin_wedge, Fin.sum_univ_two]
  norm_num [epsilonUpper, epsilonLower]
  ring

end ProjectiveTwistorEinsteinGerms.PlaneWaveTrace
