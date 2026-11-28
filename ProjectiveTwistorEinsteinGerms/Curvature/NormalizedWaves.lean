module

public import ProjectiveTwistorEinsteinGerms.Analysis.NormalizedProfiles
public import ProjectiveTwistorEinsteinGerms.Curvature.RealTT

/-!
# Original normalized finite waves in the same actual metric family

Amplitude division uses the actual nonzero signed curvature factor. The
metric and inverse are the already constructed finite family, not new fields
whose curvature is assigned by definition.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.NormalizedWaves

open FixedTangent PlaneWaves FiniteMoments FiniteProfiles NormalizedProfiles TimeGauge
open FiniteWaveGeometry CoordinateCurvature OrderZeroCurvature
open scoped BigOperators

def sumWave (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (k p : Covector)
    (x : Point) (a b : Index) : ℂ :=
  ∑ l, wave (sourceAmplitude N r c d l) (sourceFrequency N l) k p x a b

theorem sumWave_profile (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (k p : Covector)
    (x : Point) (a b : Index) :
    sumWave N r c d k p x a b = p a * p b * complexMetricNth N r c d 0 (phase k x) := by
  simp only [sumWave, wave, complexMetricNth, pow_zero, one_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem analyticAt_sumWave (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (k p : Covector)
    (x : Point) (a b : Index) : AnalyticAt ℂ (fun y => sumWave N r c d k p y a b) x := by
  apply Finset.analyticAt_fun_sum
  intro l _
  exact analyticAt_wave _ _ k p x a b

def metricFamily (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (k p : Covector) (s : ℂ) :
    CoordinateFields.MetricField :=
  metricField (sourceAmplitude N r c d) (sourceFrequency N) (fun _ => k) (fun _ => p)
    (parameterLine (fun _ => 1) s)

def inverseFamily (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (k p : Covector) (s : ℂ) :
    CoordinateFields.MetricField :=
  inverseField (sourceAmplitude N r c d) (sourceFrequency N) (fun _ => k) (fun _ => p)
    (parameterLine (fun _ => 1) s)

theorem metricFamily_eq (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (k p : Covector)
    (s : ℂ) (x : Point) (a b : Index) :
    metricFamily N r c d k p s x a b = FixedTangent.metric a b + s * sumWave N r c d k p x a b := by
  simp only [metricFamily, metricField, FiniteWaveFamily.metric, parameterLine, mul_one,
    sumWave, Finset.mul_sum]

theorem sum_normalized_factor (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (hd : d ≠ 0)
    (B z : ℂ) :
    (∑ l, ((1 / 2 : ℂ) * sourceAmplitude N r c d l * (sourceFrequency N l : ℂ) ^ 2 * d ^ 2) *
      B * Complex.exp (Complex.I * (sourceFrequency N l : ℂ) * z)) =
        c * B * sourceComplexProfile N r z := by
  simp_rw [sourceAmplitude_factor N r c d hd]
  simp only [sourceComplexProfile, complexProfile, complexNth, pow_zero, one_mul,
    Finset.mul_sum, sourceCoefficients]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem readPlus_linear_normalized (N : ℕ) (r : Fin (N + 1)) (c : ℂ)
    (κ lam μ : SpinIndex → ℂ) (hd : determinant lam μ ≠ 0)
    (x : Point) (a b d e : SpinIndex) :
    readPlus (linear (second (sourceAmplitude N r c (determinant lam μ)) (sourceFrequency N)
      (fun _ => spinCovector κ lam) (fun _ => spinCovector κ μ) (fun _ => 1) x)) a b d e =
      c * (κ a * κ b * κ d * κ e) * sourceComplexProfile N r (phase (spinCovector κ lam) x) := by
  rw [FiniteWaveReadouts.readPlus_linear_second_spin]
  simp only [one_mul]
  exact sum_normalized_factor N r c (determinant lam μ) hd _ _

theorem readMinus_linear_normalized (N : ℕ) (r : Fin (N + 1)) (c : ℂ)
    (κ lam μ : SpinIndex → ℂ) (x : Point) (a b d e : SpinIndex) :
    readMinus (linear (second (sourceAmplitude N r c (determinant lam μ)) (sourceFrequency N)
      (fun _ => spinCovector κ lam) (fun _ => spinCovector κ μ) (fun _ => 1) x)) a b d e = 0 :=
  FiniteWaveReadouts.readMinus_linear_second_spin _ _ _ _ _ _ x a b d e

theorem hasDerivAt_readPlus_normalized (N : ℕ) (r : Fin (N + 1)) (c : ℂ)
    (κ lam μ : SpinIndex → ℂ) (hd : determinant lam μ ≠ 0)
    (x : Point) (a b d e : SpinIndex) :
    HasDerivAt (fun s : ℂ => readPlus (WaveMetricGeometry.weyl
      (metricFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s)
      (inverseFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s) x) a b d e)
      (c * (κ a * κ b * κ d * κ e) * sourceComplexProfile N r (phase (spinCovector κ lam) x)) 0 := by
  have h := FiniteWaveReadouts.spin_hasDerivAt_readPlus (sourceAmplitude N r c (determinant lam μ))
    (sourceFrequency N) (fun _ => κ) (fun _ => lam) (fun _ => μ) (fun _ => 1) x a b d e
  apply h.congr_deriv
  simp only [one_mul]
  exact sum_normalized_factor N r c (determinant lam μ) hd _ _

theorem hasDerivAt_readMinus_normalized (N : ℕ) (r : Fin (N + 1)) (c : ℂ)
    (κ lam μ : SpinIndex → ℂ) (x : Point) (a b d e : SpinIndex) :
    HasDerivAt (fun s : ℂ => readMinus (WaveMetricGeometry.weyl
      (metricFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s)
      (inverseFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s) x) a b d e) 0 0 :=
  FiniteWaveReadouts.spin_hasDerivAt_readMinus _ _ _ _ _ _ x a b d e

theorem gauged_hasDerivAt_readPlus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ)
    (x : Point) (a b d e : SpinIndex) :
    HasDerivAt (fun s : ℂ => readPlus (WaveMetricGeometry.weyl
      (metricFamily N r c 1 (nullCovector z) (gaugedPolarization z) s)
      (inverseFamily N r c 1 (nullCovector z) (gaugedPolarization z) s) x) a b d e)
      (c * (kappa z a * kappa z b * kappa z d * kappa z e) *
        sourceComplexProfile N r (phase (nullCovector z) x)) 0 := by
  have h := hasDerivAt_readPlus_normalized N r c (kappa z) (lambda z) (gaugedMu z)
    (by rw [determinant_gaugedMu]; exact one_ne_zero) x a b d e
  simpa only [determinant_gaugedMu, ← gaugedPolarization_spin, nullCovector] using h

theorem gauged_hasDerivAt_readMinus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ)
    (x : Point) (a b d e : SpinIndex) :
    HasDerivAt (fun s : ℂ => readMinus (WaveMetricGeometry.weyl
      (metricFamily N r c 1 (nullCovector z) (gaugedPolarization z) s)
      (inverseFamily N r c 1 (nullCovector z) (gaugedPolarization z) s) x) a b d e) 0 0 := by
  have h := hasDerivAt_readMinus_normalized N r c (kappa z) (lambda z) (gaugedMu z) x a b d e
  simpa only [determinant_gaugedMu, ← gaugedPolarization_spin, nullCovector] using h

end ProjectiveTwistorEinsteinGerms.NormalizedWaves
