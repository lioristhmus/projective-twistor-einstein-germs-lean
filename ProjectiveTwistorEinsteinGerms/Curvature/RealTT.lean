module

public import ProjectiveTwistorEinsteinGerms.Curvature.PhysicalTT

/-!
# Actual Lorentz-paired real analytic TT waves and their time data

Pairing means h + sigma(h), not Re(h). Real derivatives are taken along
the fixed actual Hermitian frame. The nonlinear Einstein and perturbed-frame
constructions remain separate obligations.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.RealTT

open FixedTangent PlaneWaves PhysicalFrame TimeGauge PhysicalTT LorentzWavePair ComplexConjugate
open scoped BigOperators

theorem physicalCovector_sigma (q : Covector) (j : Fin 4) :
    physicalCovector (sigma q) j = conj (physicalCovector q j) := by
  simpa only [physicalCovector, frame_sigma] using phase_sigma_sigma q (frame j)

theorem pairing_sigma (q r : Covector) : pairing (sigma q) (sigma r) = conj (pairing q r) := by
  norm_num [pairing, sigma, metricInverse, epsilonUpper, epsilonLower,
    Fintype.sum_prod_type, Fin.sum_univ_two, map_add, map_sub, map_mul]
  ring

theorem frameWave_sigma (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (hx : sigma x = x) (i j : Fin 4) :
    frameWave (conj amplitude) (-τ) (sigma k) (sigma p) x i j =
      conj (frameWave amplitude τ k p x i j) := by
  have hk : phase (sigma k) x = conj (phase k x) := by
    simpa only [hx] using phase_sigma_sigma k x
  have he : Complex.I * ((-τ : ℝ) : ℂ) * conj (phase k x) =
      conj (Complex.I * (τ : ℂ) * phase k x) := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
    ring
  simp only [frameWave_eq, physicalCovector_sigma, hk]
  rw [he, Complex.exp_conj]
  simp only [map_mul]

def pairedFrameWave (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i j : Fin 4) : ℂ :=
  frameWave amplitude τ k p x i j + frameWave (conj amplitude) (-τ) (sigma k) (sigma p) x i j

theorem pairedFrameWave_actual (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i j : Fin 4) :
    pairedFrameWave amplitude τ k p x i j =
      ∑ a, ∑ b, (wave amplitude τ k p x a b +
        wave (conj amplitude) (-τ) (sigma k) (sigma p) x a b) * frame i a * frame j b := by
  simp only [pairedFrameWave, frameWave, add_mul, Finset.sum_add_distrib]

theorem pairedFrameWave_reality (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (hx : sigma x = x) (i j : Fin 4) :
    conj (pairedFrameWave amplitude τ k p x i j) = pairedFrameWave amplitude τ k p x i j := by
  simp only [pairedFrameWave, frameWave_sigma amplitude τ k p x hx, map_add, starRingEnd_self_apply]
  exact add_comm _ _

theorem analyticAt_frameWave (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i j : Fin 4) : AnalyticAt ℂ (fun y => frameWave amplitude τ k p y i j) x := by
  unfold frameWave
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  exact ((analyticAt_wave amplitude τ k p x a b).mul analyticAt_const).mul analyticAt_const

theorem analyticAt_pairedFrameWave (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i j : Fin 4) : AnalyticAt ℝ (fun y => pairedFrameWave amplitude τ k p y i j) x :=
  ((analyticAt_frameWave amplitude τ k p x i j).restrictScalars).add
    ((analyticAt_frameWave (conj amplitude) (-τ) (sigma k) (sigma p) x i j).restrictScalars)

theorem analyticAt_pairedFrameWave_hermitian (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : ↥hermitianSubspace) (i j : Fin 4) :
    AnalyticAt ℝ (fun y : ↥hermitianSubspace => pairedFrameWave amplitude τ k p (y : Point) i j) x :=
  (analyticAt_pairedFrameWave amplitude τ k p (x : Point) i j).comp
    (hermitianSubspace.subtypeL.analyticAt x)

theorem partial_pairedFrameWave (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i j l : Fin 4) :
    framePartial i (fun y => pairedFrameWave amplitude τ k p y j l) x =
      framePartial i (fun y => frameWave amplitude τ k p y j l) x +
        framePartial i (fun y => frameWave (conj amplitude) (-τ) (sigma k) (sigma p) y j l) x := by
  unfold framePartial pairedFrameWave
  exact ((hasDerivAt_frameWave_line amplitude τ k p x i j l).add
    (hasDerivAt_frameWave_line (conj amplitude) (-τ) (sigma k) (sigma p) x i j l)).deriv.trans
      (congrArg₂ (· + ·) (hasDerivAt_frameWave_line amplitude τ k p x i j l).deriv.symm
        (hasDerivAt_frameWave_line (conj amplitude) (-τ) (sigma k) (sigma p) x i j l).deriv.symm)

theorem pairedFrameWave_TT (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (hp : pairing p p = 0) (hkp : pairing k p = 0) (ht : physicalCovector p 0 = 0) (x : Point) :
    (∀ j, pairedFrameWave amplitude τ k p x 0 j = 0) ∧
    (∑ i : Fin 3, pairedFrameWave amplitude τ k p x i.succ i.succ) = 0 ∧
    (∀ j : Fin 3, (∑ i : Fin 3, framePartial i.succ
      (fun y => pairedFrameWave amplitude τ k p y i.succ j.succ) x) = 0) := by
  have hp' : pairing (sigma p) (sigma p) = 0 := by rw [pairing_sigma, hp, map_zero]
  have hkp' : pairing (sigma k) (sigma p) = 0 := by rw [pairing_sigma, hkp, map_zero]
  have ht' : physicalCovector (sigma p) 0 = 0 := by rw [physicalCovector_sigma, ht, map_zero]
  refine ⟨?_, ?_, ?_⟩
  · intro j
    rw [pairedFrameWave, frameWave_time_left amplitude τ k p ht x j,
      frameWave_time_left (conj amplitude) (-τ) (sigma k) (sigma p) ht' x j, zero_add]
  · simp only [pairedFrameWave, Finset.sum_add_distrib,
      trace_frameWave amplitude τ k p hp ht x,
      trace_frameWave (conj amplitude) (-τ) (sigma k) (sigma p) hp' ht' x, zero_add]
  · intro j
    simp_rw [partial_pairedFrameWave]
    rw [Finset.sum_add_distrib, divergence_frameWave amplitude τ k p hkp ht x j,
      divergence_frameWave (conj amplitude) (-τ) (sigma k) (sigma p) hkp' ht' x j, zero_add]

def timeAmplitude (amplitude : ℂ) (τ : ℝ) (k : Covector) : ℂ :=
  (1 / 2 : ℂ) * Complex.I * (τ : ℂ) * physicalCovector k 0 * amplitude

theorem paired_time_data (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i j : Fin 4) :
    (1 / 2 : ℂ) * framePartial 0 (fun y => pairedFrameWave amplitude τ k p y i j) x =
      pairedFrameWave (timeAmplitude amplitude τ k) τ k p x i j := by
  rw [partial_pairedFrameWave]
  simp_rw [partial_frameWave]
  have hc : conj (1 / 2 : ℂ) = (1 / 2 : ℂ) := by simp [map_ofNat]
  simp only [pairedFrameWave, frameWave_eq, timeAmplitude, physicalCovector_sigma,
    map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, hc]
  ring

theorem gauged_real_wave_TT (amplitude : ℂ) (τ : ℝ) (z : ℂ) (x : Point) :
    (∀ j, pairedFrameWave amplitude τ (nullCovector z) (gaugedPolarization z) x 0 j = 0) ∧
    (∑ i : Fin 3, pairedFrameWave amplitude τ (nullCovector z) (gaugedPolarization z) x i.succ i.succ) = 0 ∧
    (∀ j : Fin 3, (∑ i : Fin 3, framePartial i.succ
      (fun y => pairedFrameWave amplitude τ (nullCovector z) (gaugedPolarization z) y i.succ j.succ) x) = 0) :=
  pairedFrameWave_TT amplitude τ _ _ (gaugedPolarization_null z)
    (gaugedPolarization_transverse z) (phase_gauged_time z) x

theorem gauged_real_time_data_TT (amplitude : ℂ) (τ : ℝ) (z : ℂ) (x : Point) :
    (∑ i : Fin 3, (1 / 2 : ℂ) * framePartial 0
      (fun y => pairedFrameWave amplitude τ (nullCovector z) (gaugedPolarization z) y i.succ i.succ) x) = 0 ∧
    (∀ j : Fin 3, (∑ i : Fin 3, framePartial i.succ
      (fun y => (1 / 2 : ℂ) * framePartial 0
        (fun u => pairedFrameWave amplitude τ (nullCovector z) (gaugedPolarization z) u i.succ j.succ) y) x) = 0) := by
  simp_rw [paired_time_data]
  exact (gauged_real_wave_TT (timeAmplitude amplitude τ (nullCovector z)) τ z x).2

end ProjectiveTwistorEinsteinGerms.RealTT
