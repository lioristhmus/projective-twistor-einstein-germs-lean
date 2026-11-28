module

public import ProjectiveTwistorEinsteinGerms.Curvature.NormalizedWaves

/-!
# Actual normalized Lorentz-paired finite family and spatial TT data

The same finite metric and its actual inverse are used. Real amplitude lines
retain conjugation of both the amplitudes and their parameters.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.NormalizedRealWaves

open FixedTangent PlaneWaves PhysicalFrame PhysicalTT RealTT TimeGauge
open FiniteMoments FiniteProfiles NormalizedProfiles NormalizedWaves LorentzWavePair
open FiniteWaveGeometry OrderZeroCurvature ComplexConjugate
open scoped BigOperators

theorem pairedParameters_const_real {ι : Type*} (s : ℝ) :
    pairedParameters (fun _ : ι => (s : ℂ)) = fun _ : ι ⊕ ι => (s : ℂ) := by
  funext j
  cases j <;> simp only [pairedParameters, Sum.elim_inl, Sum.elim_inr, Complex.conj_ofReal]

def pairedMetricField {ι : Type*} [Fintype ι] (amplitude : ι → ℂ) (τ : ι → ℝ)
    (k p : ι → Covector) (s : ℝ) : CoordinateFields.MetricField :=
  fun x => pairedMetric amplitude τ k p (fun _ => (s : ℂ)) x

def pairedInverseField {ι : Type*} [Fintype ι] (amplitude : ι → ℂ) (τ : ι → ℝ)
    (k p : ι → Covector) (s : ℝ) : CoordinateFields.MetricField :=
  fun x => pairedInverse amplitude τ k p (fun _ => (s : ℂ)) x

theorem pairedMetricField_spin {ι : Type*} [Fintype ι] (amplitude : ι → ℂ) (τ : ι → ℝ)
    (κ lam μ : ι → SpinIndex → ℂ) (s : ℝ) :
    pairedMetricField amplitude τ (fun j => spinCovector (κ j) (lam j))
      (fun j => spinCovector (κ j) (μ j)) s =
    metricField (pairedParameters amplitude) (pairedFrequency τ)
      (MixedWaveWeyl.mixedK κ lam (fun j a => conj (κ j a)) (fun j a => conj (lam j a)))
      (MixedWaveWeyl.mixedP κ μ (fun j a => conj (κ j a)) (fun j a => conj (μ j a)))
      (parameterLine (fun _ => 1) (s : ℂ)) := by
  funext x
  unfold pairedMetricField
  rw [pairedMetric_spin_eq_mixed]
  simp only [metricField, pairedParameters_const_real]
  have he : parameterLine (fun _ : ι ⊕ ι => (1 : ℂ)) (s : ℂ) = fun _ => (s : ℂ) := by
    funext j
    exact mul_one (s : ℂ)
  rw [he]

theorem pairedInverseField_spin {ι : Type*} [Fintype ι] (amplitude : ι → ℂ) (τ : ι → ℝ)
    (κ lam μ : ι → SpinIndex → ℂ) (s : ℝ) :
    pairedInverseField amplitude τ (fun j => spinCovector (κ j) (lam j))
      (fun j => spinCovector (κ j) (μ j)) s =
    inverseField (pairedParameters amplitude) (pairedFrequency τ)
      (MixedWaveWeyl.mixedK κ lam (fun j a => conj (κ j a)) (fun j a => conj (lam j a)))
      (MixedWaveWeyl.mixedP κ μ (fun j a => conj (κ j a)) (fun j a => conj (μ j a)))
      (parameterLine (fun _ => 1) (s : ℂ)) := by
  funext x
  exact congrArg (fun M : Matrix Index Index ℂ => M⁻¹)
    (congrFun (pairedMetricField_spin amplitude τ κ lam μ s) x)

theorem paired_hasDerivAt_readPlus {ι : Type*} [Fintype ι]
    (amplitude : ι → ℂ) (τ : ι → ℝ) (κ lam μ : ι → SpinIndex → ℂ)
    (x : Point) (a b d e : SpinIndex) :
    HasDerivAt (fun s : ℝ => readPlus (WaveMetricGeometry.weyl
      (pairedMetricField amplitude τ (fun j => spinCovector (κ j) (lam j))
        (fun j => spinCovector (κ j) (μ j)) s)
      (pairedInverseField amplitude τ (fun j => spinCovector (κ j) (lam j))
        (fun j => spinCovector (κ j) (μ j)) s) x) a b d e)
      (∑ j, (1 / 2 : ℂ) * amplitude j * (τ j : ℂ) ^ 2 * (determinant (lam j) (μ j)) ^ 2 *
        (κ j a * κ j b * κ j d * κ j e) *
          Complex.exp (Complex.I * (τ j : ℂ) * phase (spinCovector (κ j) (lam j)) x)) 0 := by
  simp_rw [pairedMetricField_spin, pairedInverseField_spin]
  have h := MixedWaveWeyl.mixed_hasDerivAt_readPlus (pairedParameters amplitude) (pairedFrequency τ)
    κ lam μ (fun j a => conj (κ j a)) (fun j a => conj (lam j a)) (fun j a => conj (μ j a))
    (fun _ => 1) x a b d e
  simpa only [pairedParameters, pairedFrequency, Sum.elim_inl, one_mul] using h.comp_ofReal

theorem paired_hasDerivAt_readMinus {ι : Type*} [Fintype ι]
    (amplitude : ι → ℂ) (τ : ι → ℝ) (κ lam μ : ι → SpinIndex → ℂ)
    (x : Point) (a b d e : SpinIndex) :
    HasDerivAt (fun s : ℝ => readMinus (WaveMetricGeometry.weyl
      (pairedMetricField amplitude τ (fun j => spinCovector (κ j) (lam j))
        (fun j => spinCovector (κ j) (μ j)) s)
      (pairedInverseField amplitude τ (fun j => spinCovector (κ j) (lam j))
        (fun j => spinCovector (κ j) (μ j)) s) x) a b d e)
      (∑ j, (1 / 2 : ℂ) * conj (amplitude j) * ((-τ j : ℝ) : ℂ) ^ 2 *
        (determinant (fun a => conj (lam j a)) (fun a => conj (μ j a))) ^ 2 *
        (conj (κ j a) * conj (κ j b) * conj (κ j d) * conj (κ j e)) *
          Complex.exp (Complex.I * ((-τ j : ℝ) : ℂ) *
            phase (spinCovector (fun a => conj (lam j a)) (fun a => conj (κ j a))) x)) 0 := by
  simp_rw [pairedMetricField_spin, pairedInverseField_spin]
  have h := MixedWaveWeyl.mixed_hasDerivAt_readMinus (pairedParameters amplitude) (pairedFrequency τ)
    κ lam μ (fun j a => conj (κ j a)) (fun j a => conj (lam j a)) (fun j a => conj (μ j a))
    (fun _ => 1) x a b d e
  simpa only [pairedParameters, pairedFrequency, Sum.elim_inr, one_mul] using h.comp_ofReal

def metricFamily (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (k p : Covector) (s : ℝ) :
    CoordinateFields.MetricField :=
  pairedMetricField (sourceAmplitude N r c d) (sourceFrequency N) (fun _ => k) (fun _ => p) s

def inverseFamily (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (k p : Covector) (s : ℝ) :
    CoordinateFields.MetricField :=
  pairedInverseField (sourceAmplitude N r c d) (sourceFrequency N) (fun _ => k) (fun _ => p) s

theorem metricFamily_expansion (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (k p : Covector)
    (s : ℝ) (x : Point) (a b : Index) :
    metricFamily N r c d k p s x a b = FixedTangent.metric a b + (s : ℂ) *
      ∑ l, (wave (sourceAmplitude N r c d l) (sourceFrequency N l) k p x a b +
        wave (conj (sourceAmplitude N r c d l)) (-sourceFrequency N l) (sigma k) (sigma p) x a b) := by
  unfold metricFamily pairedMetricField pairedMetric FiniteWaveFamily.metric
  rw [Fintype.sum_sum_type]
  change FixedTangent.metric a b +
    ((∑ l, (s : ℂ) * wave (sourceAmplitude N r c d l) (sourceFrequency N l) k p x a b) +
      ∑ l, conj (s : ℂ) * wave (conj (sourceAmplitude N r c d l)) (-sourceFrequency N l)
        (sigma k) (sigma p) x a b) = _
  rw [Complex.conj_ofReal, ← Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem hasDerivAt_readPlus (N : ℕ) (r : Fin (N + 1)) (c : ℂ)
    (κ lam μ : SpinIndex → ℂ) (hd : determinant lam μ ≠ 0)
    (x : Point) (a b d e : SpinIndex) :
    HasDerivAt (fun s : ℝ => readPlus (WaveMetricGeometry.weyl
      (metricFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s)
      (inverseFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s) x) a b d e)
      (c * (κ a * κ b * κ d * κ e) * sourceComplexProfile N r (phase (spinCovector κ lam) x)) 0 := by
  have h := paired_hasDerivAt_readPlus (sourceAmplitude N r c (determinant lam μ)) (sourceFrequency N)
    (fun _ => κ) (fun _ => lam) (fun _ => μ) x a b d e
  exact h.congr_deriv (sum_normalized_factor N r c (determinant lam μ) hd _ _)

theorem determinant_conj (lam μ : SpinIndex → ℂ) :
    determinant (fun a => conj (lam a)) (fun a => conj (μ a)) = conj (determinant lam μ) := by
  simp only [determinant, map_sub, map_mul]

theorem conjugate_signed_mode (A d B q : ℂ) (τ : ℝ) :
    (1 / 2 : ℂ) * conj A * ((-τ : ℝ) : ℂ) ^ 2 * (conj d) ^ 2 * conj B *
      Complex.exp (Complex.I * ((-τ : ℝ) : ℂ) * conj q) =
        conj ((1 / 2 : ℂ) * A * (τ : ℂ) ^ 2 * d ^ 2 * B *
          Complex.exp (Complex.I * (τ : ℂ) * q)) := by
  have hc : conj (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp [map_ofNat]
  have he : Complex.I * ((-τ : ℝ) : ℂ) * conj q =
      conj (Complex.I * (τ : ℂ) * q) := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring
  rw [he, Complex.exp_conj]
  simp only [map_mul, map_pow, hc, Complex.conj_ofReal, Complex.ofReal_neg, neg_sq]

theorem hasDerivAt_readMinus (N : ℕ) (r : Fin (N + 1)) (c : ℂ)
    (κ lam μ : SpinIndex → ℂ) (hd : determinant lam μ ≠ 0)
    (x : Point) (hx : sigma x = x) (a b d e : SpinIndex) :
    HasDerivAt (fun s : ℝ => readMinus (WaveMetricGeometry.weyl
      (metricFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s)
      (inverseFamily N r c (determinant lam μ) (spinCovector κ lam) (spinCovector κ μ) s) x) a b d e)
      (conj (c * (κ a * κ b * κ d * κ e) * sourceComplexProfile N r (phase (spinCovector κ lam) x))) 0 := by
  have h := paired_hasDerivAt_readMinus (sourceAmplitude N r c (determinant lam μ)) (sourceFrequency N)
    (fun _ => κ) (fun _ => lam) (fun _ => μ) x a b d e
  have hk : phase (spinCovector (fun a => conj (lam a)) (fun a => conj (κ a))) x =
      conj (phase (spinCovector κ lam) x) := by
    rw [← sigma_spinCovector]
    simpa only [hx] using phase_sigma_sigma (spinCovector κ lam) x
  have he : (∑ l : Fin (N + 1), (1 / 2 : ℂ) * conj (sourceAmplitude N r c (determinant lam μ) l) *
      ((-sourceFrequency N l : ℝ) : ℂ) ^ 2 *
      (determinant (fun a => conj (lam a)) (fun a => conj (μ a))) ^ 2 *
      (conj (κ a) * conj (κ b) * conj (κ d) * conj (κ e)) * Complex.exp
        (Complex.I * ((-sourceFrequency N l : ℝ) : ℂ) *
          phase (spinCovector (fun a => conj (lam a)) (fun a => conj (κ a))) x)) =
      conj (c * (κ a * κ b * κ d * κ e) * sourceComplexProfile N r (phase (spinCovector κ lam) x)) := by
    simp only [determinant_conj, hk]
    rw [← sum_normalized_factor N r c (determinant lam μ) hd,
      map_sum]
    apply Finset.sum_congr rfl
    intro l _
    simpa only [map_mul] using conjugate_signed_mode (sourceAmplitude N r c (determinant lam μ) l)
      (determinant lam μ) (κ a * κ b * κ d * κ e) (phase (spinCovector κ lam) x)
      (sourceFrequency N l)
  exact h.congr_deriv he

theorem phase_null_hermitian (z : ℂ) (x : Point) (hx : sigma x = x) :
    ((phase (nullCovector z) x).re : ℂ) = phase (nullCovector z) x := by
  have h : conj (phase (nullCovector z) x) = phase (nullCovector z) x :=
    phase_realNull_hermitian (kappa z) x hx
  have hi := congrArg Complex.im h
  simp only [Complex.conj_im] at hi
  apply Complex.ext
  · rfl
  · change 0 = (phase (nullCovector z) x).im
    linarith

theorem gauged_profile_real_argument (N : ℕ) (r : Fin (N + 1)) (z : ℂ)
    (x : Point) (hx : sigma x = x) :
    sourceComplexProfile N r (phase (nullCovector z) x) =
      sourceProfile N r (phase (nullCovector z) x).re := by
  rw [← phase_null_hermitian z x hx]
  exact sourceComplexProfile_restrict N r _

theorem gauged_hasDerivAt_readPlus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ)
    (x : Point) (hx : sigma x = x) (a b d e : SpinIndex) :
    HasDerivAt (fun s : ℝ => readPlus (WaveMetricGeometry.weyl
      (metricFamily N r c 1 (nullCovector z) (gaugedPolarization z) s)
      (inverseFamily N r c 1 (nullCovector z) (gaugedPolarization z) s) x) a b d e)
      (c * (kappa z a * kappa z b * kappa z d * kappa z e) *
        sourceProfile N r (phase (nullCovector z) x).re) 0 := by
  have h := hasDerivAt_readPlus N r c (kappa z) (lambda z) (gaugedMu z)
    (by rw [determinant_gaugedMu]; exact one_ne_zero) x a b d e
  rw [show sourceComplexProfile N r (phase (spinCovector (kappa z) (lambda z)) x) =
    sourceProfile N r (phase (nullCovector z) x).re from gauged_profile_real_argument N r z x hx] at h
  simpa only [determinant_gaugedMu, ← gaugedPolarization_spin, nullCovector] using h

theorem gauged_hasDerivAt_readMinus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ)
    (x : Point) (hx : sigma x = x) (a b d e : SpinIndex) :
    HasDerivAt (fun s : ℝ => readMinus (WaveMetricGeometry.weyl
      (metricFamily N r c 1 (nullCovector z) (gaugedPolarization z) s)
      (inverseFamily N r c 1 (nullCovector z) (gaugedPolarization z) s) x) a b d e)
      (conj (c * (kappa z a * kappa z b * kappa z d * kappa z e) *
        sourceProfile N r (phase (nullCovector z) x).re)) 0 := by
  have h := hasDerivAt_readMinus N r c (kappa z) (lambda z) (gaugedMu z)
    (by rw [determinant_gaugedMu]; exact one_ne_zero) x hx a b d e
  rw [show sourceComplexProfile N r (phase (spinCovector (kappa z) (lambda z)) x) =
    sourceProfile N r (phase (nullCovector z) x).re from gauged_profile_real_argument N r z x hx] at h
  simpa only [determinant_gaugedMu, ← gaugedPolarization_spin, nullCovector] using h

section FiniteTT

variable {ι : Type*} [Fintype ι]

def frameSum (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : Covector)
    (x : Point) (i j : Fin 4) : ℂ := ∑ l, pairedFrameWave (amplitude l) (τ l) k p x i j

theorem frameSum_actual (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : Covector)
    (x : Point) (i j : Fin 4) :
    frameSum amplitude τ k p x i j =
      ∑ a, ∑ b, (∑ l, (wave (amplitude l) (τ l) k p x a b +
        wave (conj (amplitude l)) (-τ l) (sigma k) (sigma p) x a b)) * frame i a * frame j b := by
  unfold frameSum
  simp_rw [pairedFrameWave_actual]
  symm
  simp only [Finset.sum_mul]
  calc
    _ = ∑ a, ∑ l, ∑ b, (wave (amplitude l) (τ l) k p x a b +
        wave (conj (amplitude l)) (-τ l) (sigma k) (sigma p) x a b) * frame i a * frame j b := by
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

theorem frameSum_reality (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : Covector)
    (x : Point) (hx : sigma x = x) (i j : Fin 4) :
    conj (frameSum amplitude τ k p x i j) = frameSum amplitude τ k p x i j := by
  simp only [frameSum, map_sum]
  apply Finset.sum_congr rfl
  intro l _
  exact pairedFrameWave_reality (amplitude l) (τ l) k p x hx i j

theorem analyticAt_frameSum (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : Covector)
    (x : Point) (i j : Fin 4) : AnalyticAt ℝ (fun y => frameSum amplitude τ k p y i j) x := by
  apply Finset.analyticAt_fun_sum
  intro l _
  exact analyticAt_pairedFrameWave (amplitude l) (τ l) k p x i j

theorem metricFamily_variation_frame (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (k p : Covector)
    (x : Point) (i j : Fin 4) :
    (∑ a, ∑ b, (metricFamily N r c d k p 1 x a b - FixedTangent.metric a b) * frame i a * frame j b) =
      frameSum (sourceAmplitude N r c d) (sourceFrequency N) k p x i j := by
  simp only [metricFamily_expansion, Complex.ofReal_one, one_mul, add_sub_cancel_left]
  exact (frameSum_actual _ _ k p x i j).symm

theorem partial_frameSum (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : Covector)
    (x : Point) (i j n : Fin 4) :
    framePartial i (fun y => frameSum amplitude τ k p y j n) x =
      ∑ l, framePartial i (fun y => pairedFrameWave (amplitude l) (τ l) k p y j n) x := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ =>
    (hasDerivAt_frameWave_line (amplitude l) (τ l) k p x i j n).add
      (hasDerivAt_frameWave_line (conj (amplitude l)) (-τ l) (sigma k) (sigma p) x i j n))
  simp_rw [partial_pairedFrameWave, partial_frameWave]
  exact h.deriv

theorem frameSum_TT (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : Covector)
    (hp : pairing p p = 0) (hkp : pairing k p = 0) (ht : physicalCovector p 0 = 0) (x : Point) :
    (∀ j, frameSum amplitude τ k p x 0 j = 0) ∧
    (∑ i : Fin 3, frameSum amplitude τ k p x i.succ i.succ) = 0 ∧
    (∀ j : Fin 3, (∑ i : Fin 3, framePartial i.succ
      (fun y => frameSum amplitude τ k p y i.succ j.succ) x) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro j
    unfold frameSum
    simp only [(pairedFrameWave_TT _ _ k p hp hkp ht x).1 j, Finset.sum_const_zero]
  · unfold frameSum
    rw [Finset.sum_comm]
    simp only [(pairedFrameWave_TT _ _ k p hp hkp ht x).2.1, Finset.sum_const_zero]
  · intro j
    simp_rw [partial_frameSum]
    rw [Finset.sum_comm]
    simp only [(pairedFrameWave_TT _ _ k p hp hkp ht x).2.2 j, Finset.sum_const_zero]

theorem frameSum_time_data (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : Covector)
    (x : Point) (i j : Fin 4) :
    (1 / 2 : ℂ) * framePartial 0 (fun y => frameSum amplitude τ k p y i j) x =
      frameSum (fun l => timeAmplitude (amplitude l) (τ l) k) τ k p x i j := by
  rw [partial_frameSum]
  simp only [Finset.mul_sum, frameSum]
  apply Finset.sum_congr rfl
  intro l _
  exact paired_time_data (amplitude l) (τ l) k p x i j

theorem normalized_gauged_TT (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (x : Point) :
    (∑ i : Fin 3, frameSum (sourceAmplitude N r c 1) (sourceFrequency N)
      (nullCovector z) (gaugedPolarization z) x i.succ i.succ) = 0 ∧
    (∀ j : Fin 3, (∑ i : Fin 3, framePartial i.succ
      (fun y => frameSum (sourceAmplitude N r c 1) (sourceFrequency N)
        (nullCovector z) (gaugedPolarization z) y i.succ j.succ) x) = 0) :=
  (frameSum_TT _ _ _ _ (gaugedPolarization_null z)
    (gaugedPolarization_transverse z) (phase_gauged_time z) x).2

theorem normalized_gauged_time_TT (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (x : Point) :
    (∑ i : Fin 3, (1 / 2 : ℂ) * framePartial 0
      (fun y => frameSum (sourceAmplitude N r c 1) (sourceFrequency N)
        (nullCovector z) (gaugedPolarization z) y i.succ i.succ) x) = 0 ∧
    (∀ j : Fin 3, (∑ i : Fin 3, framePartial i.succ
      (fun y => (1 / 2 : ℂ) * framePartial 0
        (fun u => frameSum (sourceAmplitude N r c 1) (sourceFrequency N)
          (nullCovector z) (gaugedPolarization z) u i.succ j.succ) y) x) = 0) := by
  simp_rw [frameSum_time_data]
  exact (frameSum_TT _ _ _ _ (gaugedPolarization_null z)
    (gaugedPolarization_transverse z) (phase_gauged_time z) x).2

end FiniteTT

end ProjectiveTwistorEinsteinGerms.NormalizedRealWaves
