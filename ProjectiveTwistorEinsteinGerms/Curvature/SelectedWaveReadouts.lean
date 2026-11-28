module

public import ProjectiveTwistorEinsteinGerms.Curvature.SelectedWaveAxes

/-!
# Original averaged readouts of the actual selected wave family

The readouts use the actual moving native tensor, both original -1/4 epsilon
contractions and the separate factorial averages. All analyticity statements
use the existing finite real parameter norm and literal finite record norm.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.SelectedWaveReadouts

open Module FixedTangent PlaneWaves OrderZeroCurvature
open HighestSpinor SelectedCoherentBasis SelectedLorentzPrefix SelectedWaveFamily
open SelectedWaveAxes ComplexConjugate
open scoped BigOperators

def tensor (N : ℕ) (c : Parameters N) (r : ℕ) (D : Fin r → Index) : Tensor :=
  fun a b e f => movingJet N (c, 0) r (Sum.elim D ![a, b, e, f])

def plusArray (N : ℕ) (c : Parameters N) (r : ℕ) : Array r := fun u p =>
  readPlus (tensor N c r (fun i => (u (.inl i), p i)))
    (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))

def minusArray (N : ℕ) (c : Parameters N) (r : ℕ) : Array r := fun u p =>
  readMinus (tensor N c r (fun i => (p i, u (.inl i))))
    (u (.inr 0)) (u (.inr 1)) (u (.inr 2)) (u (.inr 3))

abbrev Records (N : ℕ) := (r : Fin (N + 1)) → Record r.val

def plusRecords (N : ℕ) (c : Parameters N) : Records N :=
  fun r => record (average (plusArray N c r.val))

def minusRecords (N : ℕ) (c : Parameters N) : Records N :=
  fun r => record (average (minusArray N c r.val))

theorem movingJet_zero (N : ℕ) (x : Point) (r : ℕ) (v : Slots r → Index) :
    movingJet N (0, x) r v = 0 := by
  have h : CoordinateCovariantJets.nativeJet (fun y => SelectedWaveFamily.metric N (0, y))
      (fun y => SelectedWaveFamily.inverse N (0, y)) r = 0 := by
    simpa only [SelectedWaveFamily.metric, SelectedWaveFamily.inverse, map_zero,
      LorentzWavePair.pairedMetric, LorentzWavePair.pairedInverse,
      LorentzWavePair.pairedParameters_zero, FiniteWaveGeometry.metricField,
      FiniteWaveGeometry.inverseField] using! CoordinateCovariantJets.finite_background_nativeJet_zero
        (LorentzWavePair.pairedParameters (amplitude N)) (LorentzWavePair.pairedFrequency (frequency N))
        (LorentzWavePair.pairedCovectors (null N)) (LorentzWavePair.pairedCovectors (polarization N)) r
  unfold movingJet FrameContraction.transform
  rw [h]
  simp

theorem plusRecords_zero (N : ℕ) : plusRecords N 0 = 0 := by
  funext r q
  simp only [plusRecords, record, average, plusArray, tensor, readPlus, movingJet_zero,
    mul_zero, Finset.sum_const_zero, Pi.zero_apply]

theorem minusRecords_zero (N : ℕ) : minusRecords N 0 = 0 := by
  funext r q
  simp only [minusRecords, record, average, minusArray, tensor, readMinus, movingJet_zero,
    mul_zero, Finset.sum_const_zero, Pi.zero_apply]

theorem plusRecords_original (N : ℕ) (c : Parameters N) (r : Fin (N + 1)) :
    Spinor.mixedRecordLinearEquiv ℂ (r.val + 4) r.val (plusProjection (plusArray N c r.val)) =
      plusRecords N c r := by
  rw [← record_ofInput, ofInput_plusProjection]
  rfl

theorem minusRecords_original (N : ℕ) (c : Parameters N) (r : Fin (N + 1))
    (q : Fin (r.val + 1) × Fin (r.val + 5)) :
    Spinor.mixedComponent ℂ r.val (r.val + 4) q.1 q.2 (minusProjection (minusArray N c r.val)) =
      minusRecords N c r (q.2, q.1) := by
  rw [← Spinor.mixedComponent_comm ℂ r.val (r.val + 4)]
  change Spinor.mixedComponent ℂ (r.val + 4) r.val q.2 q.1
    ((TensorProduct.comm ℂ (Spinor.symmetricForms ℂ r.val) (Spinor.symmetricForms ℂ (r.val + 4)))
      ((TensorProduct.comm ℂ (Spinor.symmetricForms ℂ r.val) (Spinor.symmetricForms ℂ (r.val + 4))).symm
        (plusProjection (minusArray N c r.val)))) = _
  rw [LinearEquiv.apply_symm_apply]
  change Spinor.mixedComponent ℂ (r.val + 4) r.val q.2 q.1
    ((Spinor.mixedRecordLinearEquiv ℂ (r.val + 4) r.val).symm
      (record (average (minusArray N c r.val)))) = _
  rw [Spinor.mixedComponent_inverse]
  rfl

theorem analyticAt_tensor (N : ℕ) (c : Parameters N) (hc : (c, 0) ∈ domain N)
    (r : ℕ) (D : Fin r → Index) (a b e f : Index) :
    AnalyticAt ℝ (fun d => tensor N d r D a b e f) c :=
  (analyticAt_movingJet N (c, 0) hc r (Sum.elim D ![a, b, e, f])).comp
    (f := fun d : Parameters N => (d, 0)) (analyticAt_id.prod analyticAt_const)

theorem analyticAt_plusArray (N : ℕ) (c : Parameters N) (hc : (c, 0) ∈ domain N)
    (r : ℕ) (u : Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    AnalyticAt ℝ (fun d => plusArray N d r u p) c := by
  unfold plusArray readPlus
  apply analyticAt_const.fun_mul
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  apply Finset.analyticAt_fun_sum
  intro e _
  apply Finset.analyticAt_fun_sum
  intro f _
  exact analyticAt_const.fun_mul (analyticAt_tensor N c hc r _ _ _ _ _)

theorem analyticAt_minusArray (N : ℕ) (c : Parameters N) (hc : (c, 0) ∈ domain N)
    (r : ℕ) (u : Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    AnalyticAt ℝ (fun d => minusArray N d r u p) c := by
  unfold minusArray readMinus
  apply analyticAt_const.fun_mul
  apply Finset.analyticAt_fun_sum
  intro a _
  apply Finset.analyticAt_fun_sum
  intro b _
  apply Finset.analyticAt_fun_sum
  intro e _
  apply Finset.analyticAt_fun_sum
  intro f _
  exact analyticAt_const.fun_mul (analyticAt_tensor N c hc r _ _ _ _ _)

theorem analyticAt_plusRecords (N : ℕ) (c : Parameters N) (hc : (c, 0) ∈ domain N) :
    AnalyticAt ℝ (plusRecords N) c := by
  apply AnalyticAt.pi
  intro r
  apply AnalyticAt.pi
  intro q
  unfold plusRecords record average
  apply analyticAt_const.fun_mul
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply Finset.analyticAt_fun_sum
  intro τ _
  exact analyticAt_plusArray N c hc r.val _ _

theorem analyticAt_minusRecords (N : ℕ) (c : Parameters N) (hc : (c, 0) ∈ domain N) :
    AnalyticAt ℝ (minusRecords N) c := by
  apply AnalyticAt.pi
  intro r
  apply AnalyticAt.pi
  intro q
  unfold minusRecords record average
  apply analyticAt_const.fun_mul
  apply Finset.analyticAt_fun_sum
  intro σ _
  apply Finset.analyticAt_fun_sum
  intro τ _
  exact analyticAt_minusArray N c hc r.val _ _

def axisCLM (N : ℕ) (j : RealIndex N) : ℝ →L[ℝ] Parameters N := by
  classical
  exact ContinuousLinearMap.pi (fun i => if i = j then ContinuousLinearMap.id ℝ ℝ else 0)

theorem axisCLM_apply (N : ℕ) (j : RealIndex N) (t : ℝ) : axisCLM N j t = axis N j t := by
  classical
  funext i
  by_cases h : i = j
  · subst i
    simp [axisCLM, axis]
  · simp [axisCLM, axis, h]

theorem axis_zero (N : ℕ) (j : RealIndex N) : axis N j 0 = 0 :=
  (axisCLM_apply N j 0).symm.trans (axisCLM N j).map_zero

theorem hasDerivAt_axis (N : ℕ) (j : RealIndex N) :
    HasDerivAt (axis N j) (axis N j 1) 0 := by
  have he : (axisCLM N j : ℝ → Parameters N) = axis N j := funext (axisCLM_apply N j)
  have h : HasFDerivAt (axisCLM N j : ℝ → Parameters N) (axisCLM N j) 0 :=
    (axisCLM N j).hasFDerivAt
  simpa only [he] using h.hasDerivAt

theorem deriv_plusArray_axis (N : ℕ) (j : RealIndex N) (r : ℕ)
    (u : Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    deriv (fun t : ℝ => plusArray N (axis N j t) r u p) 0 =
      MovingPairedFreeJets.movingPlus N j.1.1 (unitAmplitude j.2) (point N j.1.1 j.1.2) r u p := by
  unfold plusArray tensor MovingPairedFreeJets.movingPlus MovingPairedFrameJets.realTensor
  simp_rw [movingJet_axis]

theorem deriv_minusArray_axis (N : ℕ) (j : RealIndex N) (r : ℕ)
    (u : Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    deriv (fun t : ℝ => minusArray N (axis N j t) r u p) 0 =
      MovingPairedFreeJets.movingMinus N j.1.1 (unitAmplitude j.2) (point N j.1.1 j.1.2) r u p := by
  unfold minusArray tensor MovingPairedFreeJets.movingMinus MovingPairedFrameJets.realTensor
  simp_rw [movingJet_axis]

theorem hasDerivAt_plusArray_axis (N : ℕ) (j : RealIndex N) (r : ℕ)
    (u : Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    HasDerivAt (fun t : ℝ => plusArray N (axis N j t) r u p)
      (MovingPairedFreeJets.movingPlus N j.1.1 (unitAmplitude j.2) (point N j.1.1 j.1.2) r u p) 0 := by
  have h := (analyticAt_plusArray N 0 (zero_mem_domain N 0) r u p).differentiableAt.hasFDerivAt
  have hd := h.comp_hasDerivAt_of_eq 0 (hasDerivAt_axis N j) (axis_zero N j).symm
  exact hd.differentiableAt.hasDerivAt.congr_deriv (deriv_plusArray_axis N j r u p)

theorem hasDerivAt_minusArray_axis (N : ℕ) (j : RealIndex N) (r : ℕ)
    (u : Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    HasDerivAt (fun t : ℝ => minusArray N (axis N j t) r u p)
      (MovingPairedFreeJets.movingMinus N j.1.1 (unitAmplitude j.2) (point N j.1.1 j.1.2) r u p) 0 := by
  have h := (analyticAt_minusArray N 0 (zero_mem_domain N 0) r u p).differentiableAt.hasFDerivAt
  have hd := h.comp_hasDerivAt_of_eq 0 (hasDerivAt_axis N j) (axis_zero N j).symm
  exact hd.differentiableAt.hasDerivAt.congr_deriv (deriv_minusArray_axis N j r u p)

theorem hasDerivAt_average {r : ℕ} (A : ℝ → Array r) (B : Array r)
    (h : ∀ u p, HasDerivAt (fun t => A t u p) (B u p) 0)
    (u : Slots r → SpinIndex) (p : Fin r → SpinIndex) :
    HasDerivAt (fun t => average (A t) u p) (average B u p) 0 := by
  unfold average
  exact (HasDerivAt.fun_sum (fun σ _ => HasDerivAt.fun_sum (fun τ _ => h _ _))).const_mul _

theorem hasDerivAt_plusRecords_axis (N : ℕ) (j : RealIndex N) (r : Fin (N + 1))
    (q : Fin (r.val + 5) × Fin (r.val + 1)) :
    HasDerivAt (fun t : ℝ => plusRecords N (axis N j t) r q)
      ((if r.val = j.1.1.val then unitAmplitude j.2 else 0) *
        ((point N j.1.1 j.1.2) ^ q.1.val * (conj (point N j.1.1 j.1.2)) ^ q.2.val)) 0 := by
  have h := hasDerivAt_average (r := r.val) (fun t => plusArray N (axis N j t) r.val)
    (MovingPairedFreeJets.movingPlus N j.1.1 (unitAmplitude j.2) (point N j.1.1 j.1.2) r.val)
    (hasDerivAt_plusArray_axis N j r.val) (canonical q.1) (Spinor.canonicalSlots q.2)
  have he : average (MovingPairedFreeJets.movingPlus N j.1.1 (unitAmplitude j.2)
      (point N j.1.1 j.1.2) r.val) =
      MovingPairedFreeJets.movingPlus N j.1.1 (unitAmplitude j.2) (point N j.1.1 j.1.2) r.val := by
    rw [MovingPairedFreeJets.movingPlus_eq _ _ _ _ _ (Nat.le_of_lt_succ r.isLt)]
    exact average_eq (ofInput_compatible _)
  change HasDerivAt _ (record (average _) q) 0 at h
  rw [he, MovingPairedFreeJets.original_record_movingPlus _ _ _ _ _
    (Nat.le_of_lt_succ r.isLt)] at h
  exact h

theorem hasDerivAt_minusRecords_axis (N : ℕ) (j : RealIndex N) (r : Fin (N + 1))
    (q : Fin (r.val + 5) × Fin (r.val + 1)) :
    HasDerivAt (fun t : ℝ => minusRecords N (axis N j t) r q)
      ((if r.val = j.1.1.val then conj (unitAmplitude j.2) else 0) *
        ((conj (point N j.1.1 j.1.2)) ^ q.1.val * (point N j.1.1 j.1.2) ^ q.2.val)) 0 := by
  have h := hasDerivAt_average (r := r.val) (fun t => minusArray N (axis N j t) r.val)
    (MovingPairedFreeJets.movingMinus N j.1.1 (unitAmplitude j.2) (point N j.1.1 j.1.2) r.val)
    (hasDerivAt_minusArray_axis N j r.val) (canonical q.1) (Spinor.canonicalSlots q.2)
  have he : average (MovingPairedFreeJets.movingMinus N j.1.1 (unitAmplitude j.2)
      (point N j.1.1 j.1.2) r.val) =
      MovingPairedFreeJets.movingMinus N j.1.1 (unitAmplitude j.2) (point N j.1.1 j.1.2) r.val := by
    rw [MovingPairedFreeJets.movingMinus_eq _ _ _ _ _ (Nat.le_of_lt_succ r.isLt)]
    exact average_eq (ofNegative_compatible _)
  change HasDerivAt _ (record (average _) q) 0 at h
  rw [he, MovingPairedFreeJets.original_record_movingMinus _ _ _ _ _
    (Nat.le_of_lt_succ r.isLt)] at h
  exact h

end ProjectiveTwistorEinsteinGerms.SelectedWaveReadouts
