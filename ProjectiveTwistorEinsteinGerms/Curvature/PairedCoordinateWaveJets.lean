module

public import ProjectiveTwistorEinsteinGerms.Analysis.NegativeProfiles
public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedRealWaves

/-!
# Both ordered coordinate jets of the actual Lorentz-paired Weyl variation

The real parameter derivative is taken in the same paired metric and inverse.
Its coordinate argument remains complex and independent. The negative profile
uses explicit negative frequencies and conjugate moment coefficients.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.PairedCoordinateWaveJets

open FixedTangent PlaneWaves FiniteMoments FiniteProfiles NormalizedProfiles
open OrderedWaveJets NegativeProfiles NormalizedRealWaves LorentzWavePair TimeGauge
open OrderZeroCurvature ComplexConjugate
open scoped BigOperators

theorem sum_negative_normalized (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (hd : d ≠ 0)
    (B q : ℂ) :
    (∑ l, ((1 / 2 : ℂ) * conj (sourceAmplitude N r c d l) *
      ((-sourceFrequency N l : ℝ) : ℂ) ^ 2 * (conj d) ^ 2) * B *
        Complex.exp (Complex.I * ((-sourceFrequency N l : ℝ) : ℂ) * q)) =
      conj c * B * negativeSourceProfile N r q := by
  simp_rw [conjugate_sourceAmplitude_factor N r c d hd]
  simp only [negativeSourceProfile, negativeNth, pow_zero, one_mul,
    sourceCoefficients, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem hasDerivAt_minus_holomorphic (N : ℕ) (r : Fin (N + 1)) (c : ℂ)
    (κ lam μ : SpinIndex → ℂ) (hd : determinant lam μ ≠ 0)
    (x : Point) (a b d e : SpinIndex) :
    HasDerivAt (fun s : ℝ => readMinus (WaveMetricGeometry.weyl
      (metricFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s)
      (inverseFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s) x) a b d e)
      (conj c * (conj (κ a) * conj (κ b) * conj (κ d) * conj (κ e)) *
        negativeSourceProfile N r
          (phase (spinCovector (fun a => conj (lam a)) (fun a => conj (κ a))) x)) 0 := by
  have h := paired_hasDerivAt_readMinus (sourceAmplitude N r c (determinant lam μ)) (sourceFrequency N)
    (fun _ => κ) (fun _ => lam) (fun _ => μ) x a b d e
  apply h.congr_deriv
  simp only [determinant_conj]
  exact sum_negative_normalized N r c (determinant lam μ) hd _ _

theorem ordered_paired_plus_zero (N : ℕ) (r : Fin (N + 1)) (c : ℂ)
    (κ lam μ : SpinIndex → ℂ) (hd : determinant lam μ ≠ 0)
    (w : List Index) (hw : w.length ≤ N) (a b d e : SpinIndex) :
    orderedPartial w (fun x => deriv (fun s : ℝ => readPlus (WaveMetricGeometry.weyl
      (metricFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s)
      (inverseFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s) x) a b d e) 0) 0 =
      (c * (κ a * κ b * κ d * κ e)) * (w.map (spinCovector κ lam)).prod *
        (if w.length = r.val then 1 else 0) := by
  have hf : (fun x => deriv (fun s : ℝ => readPlus (WaveMetricGeometry.weyl
      (metricFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s)
      (inverseFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s) x) a b d e) 0) =
      (fun x => (c * (κ a * κ b * κ d * κ e)) * sourceComplexProfile N r (phase (spinCovector κ lam) x)) :=
    funext (fun x => (NormalizedRealWaves.hasDerivAt_readPlus N r c κ lam μ hd x a b d e).deriv)
  rw [hf]
  exact ordered_sourceProfile_zero N r w hw _ _

theorem ordered_paired_minus_zero (N : ℕ) (r : Fin (N + 1)) (c : ℂ)
    (κ lam μ : SpinIndex → ℂ) (hd : determinant lam μ ≠ 0)
    (w : List Index) (hw : w.length ≤ N) (a b d e : SpinIndex) :
    orderedPartial w (fun x => deriv (fun s : ℝ => readMinus (WaveMetricGeometry.weyl
      (metricFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s)
      (inverseFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s) x) a b d e) 0) 0 =
      (conj c * (conj (κ a) * conj (κ b) * conj (κ d) * conj (κ e))) *
        (w.map (spinCovector (fun a => conj (lam a)) (fun a => conj (κ a)))).prod *
          (if w.length = r.val then 1 else 0) := by
  have hf : (fun x => deriv (fun s : ℝ => readMinus (WaveMetricGeometry.weyl
      (metricFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s)
      (inverseFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s) x) a b d e) 0) =
      (fun x => (conj c * (conj (κ a) * conj (κ b) * conj (κ d) * conj (κ e))) *
        negativeSourceProfile N r
          (phase (spinCovector (fun a => conj (lam a)) (fun a => conj (κ a))) x)) :=
    funext (fun x => (hasDerivAt_minus_holomorphic N r c κ lam μ hd x a b d e).deriv)
  rw [hf]
  exact ordered_negativeSource_zero N r w hw _ _

theorem sigma_nullCovector (z : ℂ) : sigma (nullCovector z) = nullCovector z :=
  sigma_realNull_spinCovector (kappa z)

theorem ordered_paired_gauged_plus_zero (N : ℕ) (r : Fin (N + 1)) (c z : ℂ)
    (w : List Index) (hw : w.length ≤ N) (a b d e : SpinIndex) :
    orderedPartial w (fun x => deriv (fun s : ℝ => readPlus (WaveMetricGeometry.weyl
      (metricFamily N r c 1 (nullCovector z) (gaugedPolarization z) s)
      (inverseFamily N r c 1 (nullCovector z) (gaugedPolarization z) s) x) a b d e) 0) 0 =
      (c * (kappa z a * kappa z b * kappa z d * kappa z e)) *
        (w.map (nullCovector z)).prod * (if w.length = r.val then 1 else 0) := by
  have h := ordered_paired_plus_zero N r c (kappa z) (lambda z) (gaugedMu z)
    (by rw [determinant_gaugedMu]; exact one_ne_zero) w hw a b d e
  simpa only [determinant_gaugedMu, ← gaugedPolarization_spin, nullCovector] using h

theorem ordered_paired_gauged_minus_zero (N : ℕ) (r : Fin (N + 1)) (c z : ℂ)
    (w : List Index) (hw : w.length ≤ N) (a b d e : SpinIndex) :
    orderedPartial w (fun x => deriv (fun s : ℝ => readMinus (WaveMetricGeometry.weyl
      (metricFamily N r c 1 (nullCovector z) (gaugedPolarization z) s)
      (inverseFamily N r c 1 (nullCovector z) (gaugedPolarization z) s) x) a b d e) 0) 0 =
      (conj c * (lambda z a * lambda z b * lambda z d * lambda z e)) *
        (w.map (nullCovector z)).prod * (if w.length = r.val then 1 else 0) := by
  have h := ordered_paired_minus_zero N r c (kappa z) (lambda z) (gaugedMu z)
    (by rw [determinant_gaugedMu]; exact one_ne_zero) w hw a b d e
  have hk : spinCovector (fun a => conj (lambda z a)) (fun a => conj (kappa z a)) = nullCovector z := by
    rw [← sigma_spinCovector]
    exact sigma_nullCovector z
  rw [hk] at h
  simpa only [determinant_gaugedMu, ← gaugedPolarization_spin, nullCovector, lambda] using h

end ProjectiveTwistorEinsteinGerms.PairedCoordinateWaveJets
