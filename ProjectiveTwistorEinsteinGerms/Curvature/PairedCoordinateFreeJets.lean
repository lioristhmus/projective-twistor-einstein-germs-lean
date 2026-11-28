module

public import ProjectiveTwistorEinsteinGerms.Curvature.PairedCoordinateWaveJets
public import ProjectiveTwistorEinsteinGerms.Curvature.CoordinateFreeWaveJets

/-!
# Original positive and negative free inputs of actual paired coordinate jets

Both arrays are read from the same real-parameter metric/inverse/Weyl family.
The original separately averaged projections and the negative tensor-factor
order are used literally. Native variation and moving-frame bridges remain
separate obligations.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.PairedCoordinateFreeJets

open FixedTangent PlaneWaves OrderedWaveJets PairedCoordinateWaveJets
open NormalizedRealWaves OrderZeroCurvature TimeGauge Spinor HighestSpinor ComplexConjugate
open scoped BigOperators TensorProduct

def coherentMinus (s : ℕ) (z : ℂ) : FreeMinus ℂ s :=
  coherentMixed s (s + 4) z (conj z)

theorem comm_coherentMinus (s : ℕ) (z : ℂ) :
    (TensorProduct.comm ℂ (symmetricForms ℂ s) (symmetricForms ℂ (s + 4)))
      (coherentMinus s z) = coherentPlus s (conj z) := by
  unfold coherentMinus coherentPlus coherentRealMixed coherentMixed
  rw [TensorProduct.comm_tmul]
  simp only [starRingEnd_self_apply]

theorem ofNegative_smul {s : ℕ} (c : ℂ) (U : FreeMinus ℂ s) (u : Slots s → SpinIndex)
    (p : Fin s → SpinIndex) : ofNegative (c • U) u p = c * ofNegative U u p := by
  unfold ofNegative
  rw [map_smul]
  exact CoordinateFreeWaveJets.ofInput_smul c _ u p

theorem ofNegative_coherentMinus (s : ℕ) (z : ℂ) (u : Slots s → SpinIndex) (p : Fin s → SpinIndex) :
    ofNegative (coherentMinus s z) u p =
      (lambda z (u (.inr 0)) * lambda z (u (.inr 1)) * lambda z (u (.inr 2)) * lambda z (u (.inr 3))) *
        ∏ i, nullCovector z (p i, u (.inl i)) := by
  unfold ofNegative
  rw [comm_coherentMinus, CoordinateFreeWaveJets.ofInput_coherentPlus]
  simp only [lambda, kappa, nullCovector, spinCovector, map_pow, starRingEnd_self_apply,
    Finset.prod_mul_distrib]
  ring

def pairedPlus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) : Array s := fun u p =>
  orderedPartial (List.ofFn (fun i : Fin s => (u (.inl i), p i)))
    (fun x => deriv (fun t : ℝ => readPlus (WaveMetricGeometry.weyl
      (metricFamily N r c 1 (nullCovector z) (gaugedPolarization z) t)
      (inverseFamily N r c 1 (nullCovector z) (gaugedPolarization z) t) x)
        (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))) 0) 0

def pairedMinus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) : Array s := fun u p =>
  orderedPartial (List.ofFn (fun i : Fin s => (p i, u (.inl i))))
    (fun x => deriv (fun t : ℝ => readMinus (WaveMetricGeometry.weyl
      (metricFamily N r c 1 (nullCovector z) (gaugedPolarization z) t)
      (inverseFamily N r c 1 (nullCovector z) (gaugedPolarization z) t) x)
        (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))) 0) 0

theorem pairedPlus_eq (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) (hs : s ≤ N) :
    pairedPlus N r c z s = ofInput ((if s = r.val then c else 0) • coherentPlus s z) := by
  funext u p
  unfold pairedPlus
  rw [ordered_paired_gauged_plus_zero N r c z _ (by simpa only [List.length_ofFn] using hs)]
  simp only [List.length_ofFn, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  rw [CoordinateFreeWaveJets.ofInput_smul, CoordinateFreeWaveJets.ofInput_coherentPlus]
  by_cases h : s = r.val
  · simp only [h, ite_true, mul_one]
    ring
  · simp only [h, ite_false, mul_zero, zero_mul]

theorem pairedMinus_eq (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) (hs : s ≤ N) :
    pairedMinus N r c z s = ofNegative ((if s = r.val then conj c else 0) • coherentMinus s z) := by
  funext u p
  unfold pairedMinus
  rw [ordered_paired_gauged_minus_zero N r c z _ (by simpa only [List.length_ofFn] using hs)]
  simp only [List.length_ofFn, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  rw [ofNegative_smul, ofNegative_coherentMinus]
  by_cases h : s = r.val
  · simp only [h, ite_true, mul_one]
    ring
  · simp only [h, ite_false, mul_zero, zero_mul]

theorem original_plusProjection_pairedPlus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ)
    (s : ℕ) (hs : s ≤ N) :
    plusProjection (pairedPlus N r c z s) = (if s = r.val then c else 0) • coherentPlus s z := by
  rw [pairedPlus_eq N r c z s hs, plusProjection_ofInput]

theorem original_minusProjection_pairedMinus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ)
    (s : ℕ) (hs : s ≤ N) :
    minusProjection (pairedMinus N r c z s) = (if s = r.val then conj c else 0) • coherentMinus s z := by
  rw [pairedMinus_eq N r c z s hs, minusProjection_ofNegative]

theorem original_record_pairedPlus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ)
    (s : ℕ) (hs : s ≤ N) :
    record (pairedPlus N r c z s) = fun q =>
      (if s = r.val then c else 0) * (z ^ q.1.val * (conj z) ^ q.2.val) := by
  rw [pairedPlus_eq N r c z s hs, record_ofInput, map_smul]
  change (if s = r.val then c else 0) •
    mixedRecordLinearEquiv ℂ (s + 4) s (coherentRealMixed (s + 4) s z) = _
  rw [mixedRecord_coherentRealMixed]
  rfl

theorem original_record_pairedMinus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ)
    (s : ℕ) (hs : s ≤ N) :
    record (pairedMinus N r c z s) = fun q =>
      (if s = r.val then conj c else 0) * ((conj z) ^ q.1.val * z ^ q.2.val) := by
  rw [pairedMinus_eq N r c z s hs, ofNegative, map_smul, comm_coherentMinus, record_ofInput, map_smul]
  change (if s = r.val then conj c else 0) •
    mixedRecordLinearEquiv ℂ (s + 4) s (coherentRealMixed (s + 4) s (conj z)) = _
  rw [mixedRecord_coherentRealMixed]
  simp only [starRingEnd_self_apply]
  rfl

theorem original_negative_input_record (N : ℕ) (r : Fin (N + 1)) (c z : ℂ)
    (s : ℕ) (hs : s ≤ N) :
    mixedRecordLinearEquiv ℂ s (s + 4) (minusProjection (pairedMinus N r c z s)) = fun q =>
      (if s = r.val then conj c else 0) * (z ^ q.1.val * (conj z) ^ q.2.val) := by
  rw [original_minusProjection_pairedMinus N r c z s hs, map_smul]
  change (if s = r.val then conj c else 0) •
    mixedRecordLinearEquiv ℂ s (s + 4) (coherentRealMixed s (s + 4) z) = _
  rw [mixedRecord_coherentRealMixed]
  rfl

end ProjectiveTwistorEinsteinGerms.PairedCoordinateFreeJets
