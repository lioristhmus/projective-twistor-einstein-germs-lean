module

public import ProjectiveTwistorEinsteinGerms.Curvature.SelectedWaveFamily
public import ProjectiveTwistorEinsteinGerms.Curvature.MovingPairedFreeJets

/-!
# Actual coordinate axes of the selected normalized wave family

These are identities of metric fields at every complex coordinate, before
taking any coordinate derivative. The same total matrix inverse and all native
covariant slots therefore agree with the original one-parameter wave family.
No nonlinear Einstein family or Einstein-family Jacobian is supplied here.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.SelectedWaveAxes

open FixedTangent PlaneWaves LorentzWavePair NormalizedProfiles FiniteMoments TimeGauge
open SelectedCoherentBasis SelectedLorentzPrefix SelectedWaveFamily CoordinateCovariantJets
open ComplexConjugate
open scoped BigOperators

def unitAmplitude (a : Fin 2) : ℂ := if a = 0 then 1 else Complex.I

def axis (N : ℕ) (j : RealIndex N) (t : ℝ) : Parameters N := by
  classical
  exact Pi.single j t

theorem coefficient_axis (N : ℕ) (j : RealIndex N) (t : ℝ) (m : Modes N) :
    coefficientCLM N (axis N j t) m =
      if m.1 = j.1 then (t : ℂ) * unitAmplitude j.2 else 0 := by
  classical
  rcases j with ⟨q, a⟩
  rcases m with ⟨k, l⟩
  change (axis N (q, a) t (k, 0) : ℂ) +
    Complex.I * (axis N (q, a) t (k, 1) : ℂ) = _
  by_cases h : k = q
  · subst k
    fin_cases a <;> simp [axis, unitAmplitude, mul_comm]
  · simp [axis, Prod.mk.injEq, h]

theorem pairedMetric_expansion {ι : Type*} [Fintype ι] (A : ι → ℂ) (τ : ι → ℝ)
    (k p : ι → Covector) (c : ι → ℂ) (x : Point) (a b : Index) :
    pairedMetric A τ k p c x a b = FixedTangent.metric a b +
      ∑ i, (c i * wave (A i) (τ i) (k i) (p i) x a b +
        conj (c i) * wave (conj (A i)) (-τ i) (sigma (k i)) (sigma (p i)) x a b) := by
  unfold pairedMetric FiniteWaveFamily.metric
  rw [Fintype.sum_sum_type]
  change FixedTangent.metric a b +
    ((∑ i, c i * wave (A i) (τ i) (k i) (p i) x a b) +
      ∑ i, conj (c i) * wave (conj (A i)) (-τ i) (sigma (k i)) (sigma (p i)) x a b) = _
  rw [Finset.sum_add_distrib]

theorem sourceAmplitude_mul (N : ℕ) (r : Fin (N + 1)) (c d : ℂ) (l : Fin (N + 1)) :
    sourceAmplitude N r c d l = c * sourceAmplitude N r 1 d l := by
  unfold sourceAmplitude modeAmplitude
  ring

theorem wave_mul_amplitude (c A : ℂ) (τ : ℝ) (k p : Covector) (x : Point) (a b : Index) :
    wave (c * A) τ k p x a b = c * wave A τ k p x a b := by
  unfold wave
  ring

theorem mode_axis (N : ℕ) (j : RealIndex N) (t : ℝ) (k : ComplexIndex N)
    (l : Fin (N + 1)) (x : Point) (a b : Index) :
    coefficientCLM N (axis N j t) (k, l) *
        wave (amplitude N (k, l)) (frequency N (k, l)) (null N (k, l))
          (polarization N (k, l)) x a b +
      conj (coefficientCLM N (axis N j t) (k, l)) *
        wave (conj (amplitude N (k, l))) (-frequency N (k, l)) (sigma (null N (k, l)))
          (sigma (polarization N (k, l))) x a b =
    if k = j.1 then (t : ℂ) *
      (wave (sourceAmplitude N j.1.1 (unitAmplitude j.2) 1 l) (sourceFrequency N l)
        (nullCovector (point N j.1.1 j.1.2)) (gaugedPolarization (point N j.1.1 j.1.2)) x a b +
      wave (conj (sourceAmplitude N j.1.1 (unitAmplitude j.2) 1 l)) (-sourceFrequency N l)
        (sigma (nullCovector (point N j.1.1 j.1.2)))
        (sigma (gaugedPolarization (point N j.1.1 j.1.2))) x a b) else 0 := by
  classical
  rw [coefficient_axis]
  by_cases h : k = j.1
  · subst k
    simp only [ite_true, amplitude, frequency, null, SelectedWaveFamily.polarization,
      map_mul, Complex.conj_ofReal]
    rw [sourceAmplitude_mul N j.1.1 (unitAmplitude j.2) 1 l]
    simp only [wave_mul_amplitude, map_mul]
    ring
  · simp [h]

theorem metric_axis (N : ℕ) (j : RealIndex N) (t : ℝ) :
    (fun x => SelectedWaveFamily.metric N (axis N j t, x)) =
      NormalizedRealWaves.metricFamily N j.1.1 (unitAmplitude j.2) 1
        (nullCovector (point N j.1.1 j.1.2)) (gaugedPolarization (point N j.1.1 j.1.2)) t := by
  classical
  funext x a b
  unfold SelectedWaveFamily.metric
  rw [pairedMetric_expansion, NormalizedRealWaves.metricFamily_expansion,
    Fintype.sum_prod_type]
  simp_rw [mode_axis]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]

theorem inverse_axis (N : ℕ) (j : RealIndex N) (t : ℝ) :
    (fun x => SelectedWaveFamily.inverse N (axis N j t, x)) =
      NormalizedRealWaves.inverseFamily N j.1.1 (unitAmplitude j.2) 1
        (nullCovector (point N j.1.1 j.1.2)) (gaugedPolarization (point N j.1.1 j.1.2)) t := by
  funext x
  exact congrArg (fun M : Matrix Index Index ℂ => M⁻¹) (congrFun (metric_axis N j t) x)

theorem metric_axis_spin (N : ℕ) (j : RealIndex N) (t : ℝ) :
    (fun x => SelectedWaveFamily.metric N (axis N j t, x)) =
      PairedNativeReadouts.realMetricField (sourceAmplitude N j.1.1 (unitAmplitude j.2) 1)
        (sourceFrequency N) (fun _ => kappa (point N j.1.1 j.1.2))
        (fun _ => lambda (point N j.1.1 j.1.2)) (fun _ => gaugedMu (point N j.1.1 j.1.2)) t := by
  simpa only [PairedNativeReadouts.realMetricField, NormalizedRealWaves.metricFamily,
    nullCovector, ← gaugedPolarization_spin] using metric_axis N j t

theorem inverse_axis_spin (N : ℕ) (j : RealIndex N) (t : ℝ) :
    (fun x => SelectedWaveFamily.inverse N (axis N j t, x)) =
      PairedNativeReadouts.realInverseField (sourceAmplitude N j.1.1 (unitAmplitude j.2) 1)
        (sourceFrequency N) (fun _ => kappa (point N j.1.1 j.1.2))
        (fun _ => lambda (point N j.1.1 j.1.2)) (fun _ => gaugedMu (point N j.1.1 j.1.2)) t := by
  simpa only [PairedNativeReadouts.realInverseField, NormalizedRealWaves.inverseFamily,
    nullCovector, ← gaugedPolarization_spin] using inverse_axis N j t

theorem movingJet_axis (N : ℕ) (j : RealIndex N) (t : ℝ) (x : Point)
    (r : ℕ) (v : Slots r → Index) :
    movingJet N (axis N j t, x) r v = MovingPairedFrameJets.realJet
      (sourceAmplitude N j.1.1 (unitAmplitude j.2) 1) (sourceFrequency N)
      (fun _ => kappa (point N j.1.1 j.1.2)) (fun _ => lambda (point N j.1.1 j.1.2))
      (fun _ => gaugedMu (point N j.1.1 j.1.2)) t x r v := by
  unfold movingJet MovingPairedFrameJets.realJet
  rw [metric_axis_spin N j t, inverse_axis_spin N j t, congrFun (metric_axis_spin N j t) x]

end ProjectiveTwistorEinsteinGerms.SelectedWaveAxes
