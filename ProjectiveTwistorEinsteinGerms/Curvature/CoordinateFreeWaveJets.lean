module

public import ProjectiveTwistorEinsteinGerms.Analysis.OrderedWaveJets
public import ProjectiveTwistorEinsteinGerms.Spinor.HighestProjection

/-!
# Actual coordinate first-variation jets and the original averaged free input

The array is evaluated from actual ordered coordinate derivatives of the
same metric's Weyl first variation. The original separately factorial-averaged
projection is retained. The native covariant-jet and moving-frame bridges
have not been inferred from this coordinate calculation.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.CoordinateFreeWaveJets

open FixedTangent PlaneWaves OrderedWaveJets NormalizedWaves OrderZeroCurvature TimeGauge
open Spinor HighestSpinor ComplexConjugate
open scoped BigOperators TensorProduct

theorem ofInput_smul {s : ℕ} (c : ℂ) (U : FreePlus ℂ s) (u : Slots s → SpinIndex)
    (p : Fin s → SpinIndex) : ofInput (c • U) u p = c * ofInput U u p := by
  unfold ofInput
  exact (mixedComponent ℂ (s + 4) s (count u) (onesCount p)).map_smul c U

theorem ofInput_coherentPlus (s : ℕ) (z : ℂ) (u : Slots s → SpinIndex) (p : Fin s → SpinIndex) :
    ofInput (coherentPlus s z) u p =
      (kappa z (u (.inr 0)) * kappa z (u (.inr 1)) * kappa z (u (.inr 2)) * kappa z (u (.inr 3))) *
        ∏ i, nullCovector z (u (.inl i), p i) := by
  change ofInput (coherentForm (s + 4) z ⊗ₜ[ℂ] coherentForm s (conj z)) u p = _
  rw [ofInput_tmul, coherentForm_apply, coherentForm_apply]
  simp_rw [kappaCovector_basis]
  have he : (∏ i : Fin (s + 4), z ^ (u ((numbering s).symm i)).val) =
      ∏ a : Slots s, z ^ (u a).val :=
    (numbering s).symm.prod_comp (fun a => z ^ (u a).val)
  rw [he, Fintype.prod_sum_type]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  simp only [nullCovector, spinCovector, kappa, lambda, map_pow, Finset.prod_mul_distrib]
  norm_num
  ring

def coordinatePlus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) : Array s := fun u p =>
  orderedPartial (List.ofFn (fun i : Fin s => (u (.inl i), p i)))
    (fun x => deriv (fun t : ℂ => readPlus (WaveMetricGeometry.weyl
      (metricFamily N r c 1 (nullCovector z) (gaugedPolarization z) t)
      (inverseFamily N r c 1 (nullCovector z) (gaugedPolarization z) t) x)
        (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))) 0) 0

theorem coordinatePlus_eq (N : ℕ) (r : Fin (N + 1)) (c z : ℂ) (s : ℕ) (hs : s ≤ N) :
    coordinatePlus N r c z s = ofInput ((if s = r.val then c else 0) • coherentPlus s z) := by
  funext u p
  unfold coordinatePlus
  rw [ordered_gauged_firstVariation_zero N r c z _ (by simpa only [List.length_ofFn] using hs)]
  simp only [List.length_ofFn, List.map_ofFn, List.prod_ofFn, Function.comp_apply]
  rw [ofInput_smul, ofInput_coherentPlus]
  by_cases h : s = r.val
  · simp only [h, ite_true, mul_one]
    ring
  · simp only [h, ite_false, mul_zero, zero_mul]

theorem original_plusProjection_coordinatePlus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ)
    (s : ℕ) (hs : s ≤ N) :
    plusProjection (coordinatePlus N r c z s) = (if s = r.val then c else 0) • coherentPlus s z := by
  rw [coordinatePlus_eq N r c z s hs, plusProjection_ofInput]

theorem original_record_coordinatePlus (N : ℕ) (r : Fin (N + 1)) (c z : ℂ)
    (s : ℕ) (hs : s ≤ N) :
    record (coordinatePlus N r c z s) = fun q =>
      (if s = r.val then c else 0) * (z ^ q.1.val * (conj z) ^ q.2.val) := by
  rw [coordinatePlus_eq N r c z s hs, record_ofInput]
  rw [map_smul]
  change (if s = r.val then c else 0) •
    mixedRecordLinearEquiv ℂ (s + 4) s (coherentRealMixed (s + 4) s z) = _
  rw [mixedRecord_coherentRealMixed]
  rfl

end ProjectiveTwistorEinsteinGerms.CoordinateFreeWaveJets
