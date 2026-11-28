module

public import ProjectiveTwistorEinsteinGerms.Curvature.MovingPairedFrameJets
public import ProjectiveTwistorEinsteinGerms.Curvature.PairedNativeFreeJets

/-!
# Original averaged inputs in the actual moving metric solder

The solder acts in every derivative and curvature slot before the original
two epsilon contractions. Its first variations retain the original separate
factorial averages, negative factor order and literal records. No spin-cover
lift or nonlinear Einstein free-list Jacobian is asserted.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.MovingPairedFreeJets

open FixedTangent PlaneWaves NormalizedRealWaves NormalizedProfiles FiniteMoments
open OrderZeroCurvature TimeGauge Spinor HighestSpinor ComplexConjugate
open PairedCoordinateFreeJets PairedNativeReadouts PairedNativeFreeJets
open scoped TensorProduct

def movingPlus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) : Array s := fun u p =>
  deriv (fun t : ℝ => readPlus (MovingPairedFrameJets.realTensor
    (sourceAmplitude N r c 1) (sourceFrequency N)
    (fun _ => kappa z) (fun _ => lambda z) (fun _ => gaugedMu z)
      t 0 s (fun i => (u (.inl i), p i)))
        (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))) 0

def movingMinus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) : Array s := fun u p =>
  deriv (fun t : ℝ => readMinus (MovingPairedFrameJets.realTensor
    (sourceAmplitude N r c 1) (sourceFrequency N)
    (fun _ => kappa z) (fun _ => lambda z) (fun _ => gaugedMu z)
      t 0 s (fun i => (p i, u (.inl i))))
        (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))) 0

theorem movingPlus_eq_native (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) :
    movingPlus N r c z s = nativePlus N r c z s := by
  funext u p
  unfold movingPlus nativePlus
  have h := MovingPairedFrameJets.deriv_readPlus (sourceAmplitude N r c 1) (sourceFrequency N)
    (fun _ => kappa z) (fun _ => lambda z) (fun _ => gaugedMu z)
    s (fun i => (u (.inl i), p i)) 0 (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))
  simpa only [realMetricField, realInverseField, metricFamily, inverseFamily,
    nullCovector, ← gaugedPolarization_spin] using h

theorem movingMinus_eq_native (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) :
    movingMinus N r c z s = nativeMinus N r c z s := by
  funext u p
  unfold movingMinus nativeMinus
  have h := MovingPairedFrameJets.deriv_readMinus (sourceAmplitude N r c 1) (sourceFrequency N)
    (fun _ => kappa z) (fun _ => lambda z) (fun _ => gaugedMu z)
    s (fun i => (p i, u (.inl i))) 0 (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))
  simpa only [realMetricField, realInverseField, metricFamily, inverseFamily,
    nullCovector, ← gaugedPolarization_spin] using h

theorem movingPlus_eq (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) (hs : s ≤ N) :
    movingPlus N r c z s = ofInput ((if s = r.val then c else 0) • coherentPlus s z) := by
  rw [movingPlus_eq_native, nativePlus_eq N r c z s hs]

theorem movingMinus_eq (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) (hs : s ≤ N) :
    movingMinus N r c z s = ofNegative ((if s = r.val then conj c else 0) • coherentMinus s z) := by
  rw [movingMinus_eq_native, nativeMinus_eq N r c z s hs]

theorem original_plusProjection_movingPlus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ)
    (s : ℕ) (hs : s ≤ N) :
    plusProjection (movingPlus N r c z s) = (if s = r.val then c else 0) • coherentPlus s z := by
  rw [movingPlus_eq_native, original_plusProjection_nativePlus N r c z s hs]

theorem original_minusProjection_movingMinus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ)
    (s : ℕ) (hs : s ≤ N) :
    minusProjection (movingMinus N r c z s) = (if s = r.val then conj c else 0) • coherentMinus s z := by
  rw [movingMinus_eq_native, original_minusProjection_nativeMinus N r c z s hs]

theorem original_record_movingPlus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) (hs : s ≤ N) :
    record (movingPlus N r c z s) = fun q =>
      (if s = r.val then c else 0) * (z ^ q.1.val * (conj z) ^ q.2.val) := by
  rw [movingPlus_eq_native, original_record_nativePlus N r c z s hs]

theorem original_record_movingMinus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) (hs : s ≤ N) :
    record (movingMinus N r c z s) = fun q =>
      (if s = r.val then conj c else 0) * ((conj z) ^ q.1.val * z ^ q.2.val) := by
  rw [movingMinus_eq_native, original_record_nativeMinus N r c z s hs]

theorem original_negative_moving_input_record (N : ℕ) (r : Fin (N + 1)) (c z : ℂ)
    (s : ℕ) (hs : s ≤ N) :
    mixedRecordLinearEquiv ℂ s (s + 4) (minusProjection (movingMinus N r c z s)) = fun q =>
      (if s = r.val then conj c else 0) * (z ^ q.1.val * (conj z) ^ q.2.val) := by
  rw [movingMinus_eq_native, original_negative_native_input_record N r c z s hs]

end ProjectiveTwistorEinsteinGerms.MovingPairedFreeJets
