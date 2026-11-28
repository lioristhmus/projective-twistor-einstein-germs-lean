module

public import ProjectiveTwistorEinsteinGerms.Curvature.PairedNativeReadouts

/-!
# Original averaged free inputs of actual paired native first variations

These are the all-slot native jets of the same real metric/inverse, expressed
in the original fixed coordinate trivialization. The original separate
factorial averages and negative factor order are kept. A moving orthonormal
full-spin frame and the Einstein free-list Jacobian remain separate.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.PairedNativeFreeJets

open FixedTangent PlaneWaves NormalizedRealWaves NormalizedProfiles FiniteMoments
open OrderZeroCurvature TimeGauge Spinor HighestSpinor ComplexConjugate
open PairedCoordinateFreeJets PairedNativeReadouts
open scoped TensorProduct

def nativePlus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) : Array s := fun u p =>
  deriv (fun t : ℝ => readPlus (nativeTensor
    (metricFamily N r c 1 (nullCovector z) (gaugedPolarization z) t)
    (inverseFamily N r c 1 (nullCovector z) (gaugedPolarization z) t)
      s (fun i => (u (.inl i), p i)) 0)
        (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))) 0

def nativeMinus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) : Array s := fun u p =>
  deriv (fun t : ℝ => readMinus (nativeTensor
    (metricFamily N r c 1 (nullCovector z) (gaugedPolarization z) t)
    (inverseFamily N r c 1 (nullCovector z) (gaugedPolarization z) t)
      s (fun i => (p i, u (.inl i))) 0)
        (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))) 0

theorem nativePlus_eq_coordinate (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) :
    nativePlus N r c z s = pairedPlus N r c z s := by
  funext u p
  unfold nativePlus pairedPlus
  have h := deriv_native_readPlus_ordered (sourceAmplitude N r c 1) (sourceFrequency N)
    (fun _ => kappa z) (fun _ => lambda z) (fun _ => gaugedMu z)
    s (fun i => (u (.inl i), p i)) 0 (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))
  simpa only [realMetricField, realInverseField, metricFamily, inverseFamily,
    nullCovector, ← gaugedPolarization_spin] using h

theorem nativeMinus_eq_coordinate (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) :
    nativeMinus N r c z s = pairedMinus N r c z s := by
  funext u p
  unfold nativeMinus pairedMinus
  have h := deriv_native_readMinus_ordered (sourceAmplitude N r c 1) (sourceFrequency N)
    (fun _ => kappa z) (fun _ => lambda z) (fun _ => gaugedMu z)
    s (fun i => (p i, u (.inl i))) 0 (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))
  simpa only [realMetricField, realInverseField, metricFamily, inverseFamily,
    nullCovector, ← gaugedPolarization_spin] using h

theorem nativePlus_eq (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) (hs : s ≤ N) :
    nativePlus N r c z s = ofInput ((if s = r.val then c else 0) • coherentPlus s z) := by
  rw [nativePlus_eq_coordinate, pairedPlus_eq N r c z s hs]

theorem nativeMinus_eq (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) (hs : s ≤ N) :
    nativeMinus N r c z s = ofNegative ((if s = r.val then conj c else 0) • coherentMinus s z) := by
  rw [nativeMinus_eq_coordinate, pairedMinus_eq N r c z s hs]

theorem original_plusProjection_nativePlus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ)
    (s : ℕ) (hs : s ≤ N) :
    plusProjection (nativePlus N r c z s) = (if s = r.val then c else 0) • coherentPlus s z := by
  rw [nativePlus_eq_coordinate, original_plusProjection_pairedPlus N r c z s hs]

theorem original_minusProjection_nativeMinus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ)
    (s : ℕ) (hs : s ≤ N) :
    minusProjection (nativeMinus N r c z s) = (if s = r.val then conj c else 0) • coherentMinus s z := by
  rw [nativeMinus_eq_coordinate, original_minusProjection_pairedMinus N r c z s hs]

theorem original_record_nativePlus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) (hs : s ≤ N) :
    record (nativePlus N r c z s) = fun q =>
      (if s = r.val then c else 0) * (z ^ q.1.val * (conj z) ^ q.2.val) := by
  rw [nativePlus_eq_coordinate, original_record_pairedPlus N r c z s hs]

theorem original_record_nativeMinus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) (hs : s ≤ N) :
    record (nativeMinus N r c z s) = fun q =>
      (if s = r.val then conj c else 0) * ((conj z) ^ q.1.val * z ^ q.2.val) := by
  rw [nativeMinus_eq_coordinate, original_record_pairedMinus N r c z s hs]

theorem original_negative_native_input_record (N : ℕ) (r : Fin (N + 1)) (c z : ℂ)
    (s : ℕ) (hs : s ≤ N) :
    mixedRecordLinearEquiv ℂ s (s + 4) (minusProjection (nativeMinus N r c z s)) = fun q =>
      (if s = r.val then conj c else 0) * (z ^ q.1.val * (conj z) ^ q.2.val) := by
  rw [nativeMinus_eq_coordinate, original_negative_input_record N r c z s hs]

end ProjectiveTwistorEinsteinGerms.PairedNativeFreeJets
