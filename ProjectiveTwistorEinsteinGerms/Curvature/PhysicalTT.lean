module

public import ProjectiveTwistorEinsteinGerms.Curvature.TimeGauge

/-!
# Actual spatial TT data in the Hermitian frame

The pulled-back field is the original four-variable metric wave. Partials
are real derivatives along the actual frame vectors, with the original Pi
norm. These are linearized data, not a nonlinear Einstein witness.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.PhysicalTT

open FixedTangent PlaneWaves PhysicalFrame TimeGauge LorentzWavePair ComplexConjugate
open scoped BigOperators

def physicalCovector (q : Covector) (j : Fin 4) : ℂ := phase q (frame j)

theorem pairing_physical (q r : Covector) :
    pairing q r = physicalCovector q 0 * physicalCovector r 0 -
      ∑ i : Fin 3, physicalCovector q i.succ * physicalCovector r i.succ := by
  norm_num [pairing, physicalCovector, phase, frame, rawFrame,
    metricInverse, epsilonUpper, epsilonLower, Fintype.sum_prod_type,
    Fin.sum_univ_two, Fin.sum_univ_succ]
  ring_nf
  norm_num [halfRoot_sq, Complex.I_sq]
  ring

theorem spatial_null (p : Covector) (hn : pairing p p = 0)
    (ht : physicalCovector p 0 = 0) :
    (∑ i : Fin 3, physicalCovector p i.succ * physicalCovector p i.succ) = 0 := by
  rw [pairing_physical, ht, zero_mul, zero_sub] at hn
  exact neg_eq_zero.mp hn

theorem spatial_transverse (k p : Covector) (hn : pairing k p = 0)
    (ht : physicalCovector p 0 = 0) :
    (∑ i : Fin 3, physicalCovector k i.succ * physicalCovector p i.succ) = 0 := by
  rw [pairing_physical, ht, mul_zero, zero_sub] at hn
  exact neg_eq_zero.mp hn

def frameWave (amplitude : ℂ) (τ : ℝ) (k p : Covector) (x : Point) (i j : Fin 4) : ℂ :=
  ∑ a, ∑ b, wave amplitude τ k p x a b * frame i a * frame j b

theorem frameWave_eq (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i j : Fin 4) :
    frameWave amplitude τ k p x i j = amplitude * physicalCovector p i * physicalCovector p j *
      Complex.exp (Complex.I * (τ : ℂ) * phase k x) := by
  unfold frameWave wave physicalCovector phase
  simp only [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

theorem frameWave_time_left (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (ht : physicalCovector p 0 = 0) (x : Point) (j : Fin 4) :
    frameWave amplitude τ k p x 0 j = 0 := by simp only [frameWave_eq, ht, mul_zero, zero_mul]

theorem frameWave_time_right (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (ht : physicalCovector p 0 = 0) (x : Point) (j : Fin 4) :
    frameWave amplitude τ k p x j 0 = 0 := by simp only [frameWave_eq, ht, mul_zero, zero_mul]

def frameShift (x : Point) (i : Fin 4) (t : ℂ) : Point := fun a => x a + t * frame i a

theorem phase_frameShift (k : Covector) (x : Point) (i : Fin 4) (t : ℂ) :
    phase k (frameShift x i t) = phase k x + t * physicalCovector k i := by
  simp only [phase, frameShift, physicalCovector, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  ring

def framePartial (i : Fin 4) (f : Point → ℂ) (x : Point) : ℂ :=
  deriv (fun t : ℝ => f (frameShift x i (t : ℂ))) 0

theorem hasDerivAt_frameWave_line (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i j l : Fin 4) :
    HasDerivAt (fun t : ℝ => frameWave amplitude τ k p (frameShift x i (t : ℂ)) j l)
      (Complex.I * (τ : ℂ) * physicalCovector k i * frameWave amplitude τ k p x j l) 0 := by
  simp only [frameWave_eq, phase_frameShift]
  have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have he := (((ht.mul_const (physicalCovector k i)).const_add (phase k x)).const_mul
    (Complex.I * (τ : ℂ))).cexp.const_mul
      (amplitude * physicalCovector p j * physicalCovector p l)
  convert he using 1
  simp only [Complex.ofReal_zero, zero_mul, add_zero, one_mul]
  ring

theorem partial_frameWave (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i j l : Fin 4) :
    framePartial i (fun y => frameWave amplitude τ k p y j l) x =
      Complex.I * (τ : ℂ) * physicalCovector k i * frameWave amplitude τ k p x j l :=
  (hasDerivAt_frameWave_line amplitude τ k p x i j l).deriv

theorem second_partial_frameWave (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (x : Point) (i n j l : Fin 4) :
    framePartial i (fun y => framePartial n (fun z => frameWave amplitude τ k p z j l) y) x =
      (Complex.I * (τ : ℂ) * physicalCovector k n) *
        (Complex.I * (τ : ℂ) * physicalCovector k i) * frameWave amplitude τ k p x j l := by
  simp only [partial_frameWave]
  unfold framePartial
  rw [((hasDerivAt_frameWave_line amplitude τ k p x i j l).const_mul
    (Complex.I * (τ : ℂ) * physicalCovector k n)).deriv]
  ring

theorem trace_frameWave (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (hn : pairing p p = 0) (ht : physicalCovector p 0 = 0) (x : Point) :
    (∑ i : Fin 3, frameWave amplitude τ k p x i.succ i.succ) = 0 := by
  have he : (∑ i : Fin 3, frameWave amplitude τ k p x i.succ i.succ) =
      amplitude * Complex.exp (Complex.I * (τ : ℂ) * phase k x) *
        ∑ i : Fin 3, physicalCovector p i.succ * physicalCovector p i.succ := by
    simp only [frameWave_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, spatial_null p hn ht, mul_zero]

theorem divergence_frameWave (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (hn : pairing k p = 0) (ht : physicalCovector p 0 = 0) (x : Point) (j : Fin 3) :
    (∑ i : Fin 3, framePartial i.succ
      (fun y => frameWave amplitude τ k p y i.succ j.succ) x) = 0 := by
  have he : (∑ i : Fin 3, framePartial i.succ
      (fun y => frameWave amplitude τ k p y i.succ j.succ) x) =
      (Complex.I * (τ : ℂ) * amplitude * physicalCovector p j.succ *
        Complex.exp (Complex.I * (τ : ℂ) * phase k x)) *
          ∑ i : Fin 3, physicalCovector k i.succ * physicalCovector p i.succ := by
    simp_rw [partial_frameWave]
    simp only [frameWave_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, spatial_transverse k p hn ht, mul_zero]

theorem trace_time_data (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (hn : pairing p p = 0) (ht : physicalCovector p 0 = 0) (x : Point) :
    (∑ i : Fin 3, (1 / 2 : ℂ) * framePartial 0
      (fun y => frameWave amplitude τ k p y i.succ i.succ) x) = 0 := by
  simp only [partial_frameWave]
  have he : (∑ i : Fin 3, (1 / 2 : ℂ) *
      (Complex.I * (τ : ℂ) * physicalCovector k 0 * frameWave amplitude τ k p x i.succ i.succ)) =
      ((1 / 2 : ℂ) * Complex.I * (τ : ℂ) * physicalCovector k 0) *
        ∑ i : Fin 3, frameWave amplitude τ k p x i.succ i.succ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, trace_frameWave amplitude τ k p hn ht x, mul_zero]

theorem divergence_time_data (amplitude : ℂ) (τ : ℝ) (k p : Covector)
    (hn : pairing k p = 0) (ht : physicalCovector p 0 = 0) (x : Point) (j : Fin 3) :
    (∑ i : Fin 3, framePartial i.succ
      (fun y => (1 / 2 : ℂ) * framePartial 0
        (fun z => frameWave amplitude τ k p z i.succ j.succ) y) x) = 0 := by
  have hd (i : Fin 3) : framePartial i.succ
      (fun y => (1 / 2 : ℂ) * framePartial 0
        (fun z => frameWave amplitude τ k p z i.succ j.succ) y) x =
      ((1 / 2 : ℂ) * Complex.I * (τ : ℂ) * physicalCovector k 0) *
        framePartial i.succ (fun y => frameWave amplitude τ k p y i.succ j.succ) x := by
    simp only [partial_frameWave]
    unfold framePartial
    have he := (hasDerivAt_frameWave_line amplitude τ k p x i.succ i.succ j.succ).const_mul
      ((1 / 2 : ℂ) * (Complex.I * (τ : ℂ) * physicalCovector k 0))
    have hf : (fun t : ℝ => (1 / 2 : ℂ) *
        (Complex.I * (τ : ℂ) * physicalCovector k 0 *
          frameWave amplitude τ k p (frameShift x i.succ (t : ℂ)) i.succ j.succ)) =
        (fun t : ℝ => ((1 / 2 : ℂ) * (Complex.I * (τ : ℂ) * physicalCovector k 0)) *
          frameWave amplitude τ k p (frameShift x i.succ (t : ℂ)) i.succ j.succ) := by
      funext t
      ring
    rw [hf, he.deriv]
    ring
  simp only [hd, ← Finset.mul_sum, divergence_frameWave amplitude τ k p hn ht x j, mul_zero]

theorem gauged_wave_TT (amplitude : ℂ) (τ : ℝ) (z : ℂ) (x : Point) :
    (∀ j, frameWave amplitude τ (nullCovector z) (gaugedPolarization z) x 0 j = 0) ∧
    (∑ i : Fin 3, frameWave amplitude τ (nullCovector z) (gaugedPolarization z) x i.succ i.succ) = 0 ∧
    (∀ j : Fin 3, (∑ i : Fin 3, framePartial i.succ
      (fun y => frameWave amplitude τ (nullCovector z) (gaugedPolarization z) y i.succ j.succ) x) = 0) := by
  have ht : physicalCovector (gaugedPolarization z) 0 = 0 := phase_gauged_time z
  exact ⟨frameWave_time_left amplitude τ _ _ ht x,
    trace_frameWave amplitude τ _ _ (gaugedPolarization_null z) ht x,
    divergence_frameWave amplitude τ _ _ (gaugedPolarization_transverse z) ht x⟩

theorem gauged_time_data_TT (amplitude : ℂ) (τ : ℝ) (z : ℂ) (x : Point) :
    (∑ i : Fin 3, (1 / 2 : ℂ) * framePartial 0
      (fun y => frameWave amplitude τ (nullCovector z) (gaugedPolarization z) y i.succ i.succ) x) = 0 ∧
    (∀ j : Fin 3, (∑ i : Fin 3, framePartial i.succ
      (fun y => (1 / 2 : ℂ) * framePartial 0
        (fun u => frameWave amplitude τ (nullCovector z) (gaugedPolarization z) u i.succ j.succ) y) x) = 0) := by
  have ht : physicalCovector (gaugedPolarization z) 0 = 0 := phase_gauged_time z
  exact ⟨trace_time_data amplitude τ _ _ (gaugedPolarization_null z) ht x,
    divergence_time_data amplitude τ _ _ (gaugedPolarization_transverse z) ht x⟩

end ProjectiveTwistorEinsteinGerms.PhysicalTT
