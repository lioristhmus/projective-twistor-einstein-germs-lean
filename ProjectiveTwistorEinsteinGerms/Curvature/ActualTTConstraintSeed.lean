module

public import ProjectiveTwistorEinsteinGerms.Curvature.TTInitialData
public import ProjectiveTwistorEinsteinGerms.Curvature.SelectedWaveAxes
public import ProjectiveTwistorEinsteinGerms.Curvature.ActualConstraintNormalAnalytic

/-!
# Actual selected TT data and the auxiliary Gaussian constraint seed

The physical A/B are the existing normalized real paired waves, with
B = half the actual physical time derivative.  The auxiliary Gaussian
data are their negatives, as required before the manuscript's opposite-
signature metric negation.  Real basis vectors are fixed first; only their
finite amplitude coordinates are complexified linearly.  This is initial
seed data, not an Einstein family or a CK existence theorem.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.ActualTTConstraintSeed

open FixedTangent PlaneWaves PhysicalFrame PhysicalTT RealTT TimeGauge LorentzWavePair
open FiniteMoments NormalizedProfiles NormalizedRealWaves SelectedCoherentBasis SelectedLorentzPrefix
open GaussianCoordinateResidual GaussianCoordinateConnection ActualConstraintJets CKConstraintNormal
open scoped BigOperators Topology
open Filter

abbrev Mode (N : ℕ) := RealIndex N
abbrev Parameters (N : ℕ) := Mode N → ℂ

def physicalSpatialCLM : SpatialPoint →L[ℂ] Point :=
  ContinuousLinearMap.pi (fun a => ∑ i : SpatialIndex,
    frame i.succ a • (ContinuousLinearMap.proj i : SpatialPoint →L[ℂ] ℂ))

def gaussianSpatialCLM : Point →L[ℂ] SpatialPoint :=
  ContinuousLinearMap.pi (fun i => (ContinuousLinearMap.proj (chartIndex i.succ) : Point →L[ℂ] ℂ))

def seedPointCLM : Point →L[ℂ] Point := physicalSpatialCLM.comp gaussianSpatialCLM

def physicalA (N : ℕ) (nu : Mode N) (x : Point) : SpatialMatrix := fun i j =>
  frameSum (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1) (sourceFrequency N)
    (nullCovector (point N nu.1.1 nu.1.2)) (gaugedPolarization (point N nu.1.1 nu.1.2))
    (seedPointCLM x) i.succ j.succ

def physicalB (N : ℕ) (nu : Mode N) (x : Point) : SpatialMatrix := fun i j =>
  frameSum (fun l => timeAmplitude
    (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1 l) (sourceFrequency N l)
      (nullCovector (point N nu.1.1 nu.1.2))) (sourceFrequency N)
    (nullCovector (point N nu.1.1 nu.1.2)) (gaugedPolarization (point N nu.1.1 nu.1.2))
    (seedPointCLM x) i.succ j.succ

def A (N : ℕ) (nu : Mode N) (x : Point) : SpatialMatrix := fun i j => -physicalA N nu x i j
def B (N : ℕ) (nu : Mode N) (x : Point) : SpatialMatrix := fun i j => -physicalB N nu x i j

def aVariation (N : ℕ) (c : Parameters N) (x : Point) : SpatialMatrix := fun i j =>
  ∑ nu, c nu * A N nu x i j

def bVariation (N : ℕ) (c : Parameters N) (x : Point) : SpatialMatrix := fun i j =>
  ∑ nu, c nu * B N nu x i j

def barGamma (N : ℕ) (c : Parameters N) (x : Point) : SpatialMatrix := fun i j =>
  (1 : SpatialMatrix) i j + aVariation N c x i j

def rawB (N : ℕ) (c : Parameters N) (x : Point) : SpatialMatrix := bVariation N c x

def inverseTrace (N : ℕ) (c : Parameters N) (x : Point) : ℂ :=
  ∑ i : SpatialIndex, ∑ j : SpatialIndex, (barGamma N c x)⁻¹ i j * rawB N c x i j

def Sigma (N : ℕ) (c : Parameters N) (x : Point) : SpatialMatrix := fun i j =>
  rawB N c x i j - barGamma N c x i j * inverseTrace N c x / 3

def amplitudeLine (N : ℕ) (w : Parameters N) (s : ℂ) : Parameters N := fun nu => s * w nu

theorem gaussianSpatialCLM_slice (t : ℂ) (y : SpatialPoint) :
    gaussianSpatialCLM (slicePoint t y) = y := by
  funext i
  exact slicePoint_spatial t y i

theorem physicalSpatialCLM_real (y : SpatialIndex → ℝ) :
    physicalSpatialCLM (fun i => (y i : ℂ)) = TTInitialData.spatialPoint y := by
  funext a
  simp [physicalSpatialCLM, TTInitialData.spatialPoint, smul_eq_mul, mul_comm]

theorem seedPoint_slice_real (t : ℂ) (y : SpatialIndex → ℝ) :
    seedPointCLM (slicePoint t (fun i => (y i : ℂ))) = TTInitialData.spatialPoint y := by
  change physicalSpatialCLM (gaussianSpatialCLM (slicePoint t (fun i => (y i : ℂ)))) = _
  rw [gaussianSpatialCLM_slice]
  exact physicalSpatialCLM_real y

theorem physicalA_real (N : ℕ) (nu : Mode N) (y : SpatialIndex → ℝ) (i j : SpatialIndex) :
    physicalA N nu (slicePoint 0 (fun a => (y a : ℂ))) i j =
      TTInitialData.initialA N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2)
        (point N nu.1.1 nu.1.2) y i j := by
  simp only [physicalA, seedPoint_slice_real, TTInitialData.initialA]

theorem physicalB_real (N : ℕ) (nu : Mode N) (y : SpatialIndex → ℝ) (i j : SpatialIndex) :
    physicalB N nu (slicePoint 0 (fun a => (y a : ℂ))) i j =
      TTInitialData.initialB N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2)
        (point N nu.1.1 nu.1.2) y i j := by
  simp only [physicalB, seedPoint_slice_real, TTInitialData.initialB_eq]

theorem physicalA_reality (N : ℕ) (nu : Mode N) (y : SpatialIndex → ℝ) (i j : SpatialIndex) :
    starRingEnd ℂ (physicalA N nu (slicePoint 0 (fun a => (y a : ℂ))) i j) =
      physicalA N nu (slicePoint 0 (fun a => (y a : ℂ))) i j := by
  simp_rw [physicalA_real]
  exact TTInitialData.initialA_reality N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2)
    (point N nu.1.1 nu.1.2) y i j

theorem physicalB_reality (N : ℕ) (nu : Mode N) (y : SpatialIndex → ℝ) (i j : SpatialIndex) :
    starRingEnd ℂ (physicalB N nu (slicePoint 0 (fun a => (y a : ℂ))) i j) =
      physicalB N nu (slicePoint 0 (fun a => (y a : ℂ))) i j := by
  simp_rw [physicalB_real]
  exact TTInitialData.initialB_reality N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2)
    (point N nu.1.1 nu.1.2) y i j

theorem physicalA_TT_real (N : ℕ) (nu : Mode N) (y : SpatialIndex → ℝ) :
    (∑ i : SpatialIndex, physicalA N nu (slicePoint 0 (fun a => (y a : ℂ))) i i) = 0 ∧
      (∀ j : SpatialIndex, (∑ i : SpatialIndex, TTInitialData.spatialPartial i
        (fun u => physicalA N nu (slicePoint 0 (fun a => (u a : ℂ))) i j) y) = 0) := by
  simp_rw [physicalA_real]
  exact TTInitialData.initialA_TT N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2)
    (point N nu.1.1 nu.1.2) y

theorem physicalB_TT_real (N : ℕ) (nu : Mode N) (y : SpatialIndex → ℝ) :
    (∑ i : SpatialIndex, physicalB N nu (slicePoint 0 (fun a => (y a : ℂ))) i i) = 0 ∧
      (∀ j : SpatialIndex, (∑ i : SpatialIndex, TTInitialData.spatialPartial i
        (fun u => physicalB N nu (slicePoint 0 (fun a => (u a : ℂ))) i j) y) = 0) := by
  simp_rw [physicalB_real]
  exact TTInitialData.initialB_TT N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2)
    (point N nu.1.1 nu.1.2) y

theorem A_TT_real (N : ℕ) (nu : Mode N) (y : SpatialIndex → ℝ) :
    (∑ i : SpatialIndex, A N nu (slicePoint 0 (fun a => (y a : ℂ))) i i) = 0 ∧
      (∀ j : SpatialIndex, (∑ i : SpatialIndex, TTInitialData.spatialPartial i
        (fun u => A N nu (slicePoint 0 (fun a => (u a : ℂ))) i j) y) = 0) := by
  simpa only [A, TTInitialData.spatialPartial, deriv.fun_neg, Finset.sum_neg_distrib, neg_eq_zero] using
    physicalA_TT_real N nu y

theorem B_TT_real (N : ℕ) (nu : Mode N) (y : SpatialIndex → ℝ) :
    (∑ i : SpatialIndex, B N nu (slicePoint 0 (fun a => (y a : ℂ))) i i) = 0 ∧
      (∀ j : SpatialIndex, (∑ i : SpatialIndex, TTInitialData.spatialPartial i
        (fun u => B N nu (slicePoint 0 (fun a => (u a : ℂ))) i j) y) = 0) := by
  simpa only [B, TTInitialData.spatialPartial, deriv.fun_neg, Finset.sum_neg_distrib, neg_eq_zero] using
    physicalB_TT_real N nu y

theorem physicalB_half_time (N : ℕ) (nu : Mode N) (x : Point) (i j : SpatialIndex) :
    physicalB N nu x i j = (1 / 2 : ℂ) * framePartial 0
      (fun z => frameSum (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1)
        (sourceFrequency N) (nullCovector (point N nu.1.1 nu.1.2))
          (gaugedPolarization (point N nu.1.1 nu.1.2)) z i.succ j.succ) (seedPointCLM x) :=
  (frameSum_time_data _ _ _ _ _ _ _).symm

theorem B_half_time_auxiliary (N : ℕ) (nu : Mode N) (x : Point) (i j : SpatialIndex) :
    B N nu x i j = (1 / 2 : ℂ) * framePartial 0
      (fun z => -frameSum (sourceAmplitude N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1)
        (sourceFrequency N) (nullCovector (point N nu.1.1 nu.1.2))
          (gaugedPolarization (point N nu.1.1 nu.1.2)) z i.succ j.succ) (seedPointCLM x) := by
  unfold B
  rw [physicalB_half_time]
  simp only [framePartial, deriv.fun_neg, mul_neg]

theorem selected_axis_A (N : ℕ) (nu : Mode N) (x : Point) (i j : SpatialIndex) :
    (∑ a, ∑ b, (SelectedWaveFamily.metric N (SelectedWaveAxes.axis N nu 1, seedPointCLM x) a b -
      FixedTangent.metric a b) * frame i.succ a * frame j.succ b) = physicalA N nu x i j := by
  have hm := congrFun (SelectedWaveAxes.metric_axis N nu 1) (seedPointCLM x)
  rw [hm]
  exact metricFamily_variation_frame N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2) 1
    (nullCovector (point N nu.1.1 nu.1.2)) (gaugedPolarization (point N nu.1.1 nu.1.2))
      (seedPointCLM x) i.succ j.succ

private theorem frameSum_symmetric {I : Type*} [Fintype I] (amp : I → ℂ) (tau : I → ℝ)
    (k p : Covector) (x : Point) (i j : Fin 4) : frameSum amp tau k p x i j = frameSum amp tau k p x j i := by
  unfold frameSum pairedFrameWave
  apply Finset.sum_congr rfl
  intro l _
  simp only [frameWave_eq]
  ring

theorem A_symmetric (N : ℕ) (nu : Mode N) (x : Point) (i j : SpatialIndex) : A N nu x i j = A N nu x j i :=
  congrArg Neg.neg (frameSum_symmetric _ _ _ _ _ _ _)

theorem B_symmetric (N : ℕ) (nu : Mode N) (x : Point) (i j : SpatialIndex) : B N nu x i j = B N nu x j i :=
  congrArg Neg.neg (frameSum_symmetric _ _ _ _ _ _ _)

theorem A_trace (N : ℕ) (nu : Mode N) (x : Point) : (∑ i : SpatialIndex, A N nu x i i) = 0 := by
  have ht := (normalized_gauged_TT N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2)
    (point N nu.1.1 nu.1.2) (seedPointCLM x)).1
  simpa only [A, physicalA, Finset.sum_neg_distrib, neg_eq_zero] using ht

theorem B_trace (N : ℕ) (nu : Mode N) (x : Point) : (∑ i : SpatialIndex, B N nu x i i) = 0 := by
  have ht := (normalized_gauged_time_TT N nu.1.1 (SelectedWaveAxes.unitAmplitude nu.2)
    (point N nu.1.1 nu.1.2) (seedPointCLM x)).1
  simp_rw [frameSum_time_data] at ht
  simpa only [B, physicalB, Finset.sum_neg_distrib, neg_eq_zero] using ht

private theorem analyticAt_frameSum_complex {I : Type*} [Fintype I] (amp : I → ℂ) (tau : I → ℝ)
    (k p : Covector) (x : Point) (i j : Fin 4) : AnalyticAt ℂ (fun y => frameSum amp tau k p y i j) x := by
  unfold frameSum pairedFrameWave
  apply Finset.analyticAt_fun_sum
  intro l _
  exact (analyticAt_frameWave (amp l) (tau l) k p x i j).fun_add
    (analyticAt_frameWave (starRingEnd ℂ (amp l)) (-tau l) (sigma k) (sigma p) x i j)

theorem analyticAt_A (N : ℕ) (nu : Mode N) (x : Point) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun y => A N nu y i j) x :=
  ((analyticAt_frameSum_complex _ _ _ _ (seedPointCLM x) i.succ j.succ).comp
    (f := seedPointCLM) (seedPointCLM.analyticAt x)).neg

theorem analyticAt_B (N : ℕ) (nu : Mode N) (x : Point) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun y => B N nu y i j) x :=
  ((analyticAt_frameSum_complex _ _ _ _ (seedPointCLM x) i.succ j.succ).comp
    (f := seedPointCLM) (seedPointCLM.analyticAt x)).neg

theorem analyticAt_barGamma (N : ℕ) (u : Parameters N × Point) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun v : Parameters N × Point => barGamma N v.1 v.2 i j) u := by
  unfold barGamma aVariation
  apply analyticAt_const.fun_add
  apply Finset.analyticAt_fun_sum
  intro nu _
  exact (((ContinuousLinearMap.proj nu : Parameters N →L[ℂ] ℂ).analyticAt u.1).comp
    (f := fun v : Parameters N × Point => v.1) analyticAt_fst).fun_mul
      ((analyticAt_A N nu u.2 i j).comp (f := fun v : Parameters N × Point => v.2) analyticAt_snd)

theorem analyticAt_rawB (N : ℕ) (u : Parameters N × Point) (i j : SpatialIndex) :
    AnalyticAt ℂ (fun v : Parameters N × Point => rawB N v.1 v.2 i j) u := by
  unfold rawB bVariation
  apply Finset.analyticAt_fun_sum
  intro nu _
  exact (((ContinuousLinearMap.proj nu : Parameters N →L[ℂ] ℂ).analyticAt u.1).comp
    (f := fun v : Parameters N × Point => v.1) analyticAt_fst).fun_mul
      ((analyticAt_B N nu u.2 i j).comp (f := fun v : Parameters N × Point => v.2) analyticAt_snd)

theorem barGamma_zero (N : ℕ) (x : Point) : barGamma N 0 x = 1 := by
  funext i j
  simp [barGamma, aVariation]

theorem rawB_zero (N : ℕ) (x : Point) : rawB N 0 x = 0 := by
  funext i j
  simp [rawB, bVariation]

theorem inverseTrace_zero (N : ℕ) (x : Point) : inverseTrace N 0 x = 0 := by
  simp [inverseTrace, rawB_zero]

theorem Sigma_zero (N : ℕ) (x : Point) : Sigma N 0 x = 0 := by
  funext i j
  simp [Sigma, rawB_zero, inverseTrace_zero]

theorem barGamma_symmetric (N : ℕ) (c : Parameters N) (x : Point) (i j : SpatialIndex) :
    barGamma N c x i j = barGamma N c x j i := by
  have hdiag : (1 : SpatialMatrix) i j = (1 : SpatialMatrix) j i := by
    simp only [Matrix.one_apply, eq_comm]
  unfold barGamma aVariation
  rw [hdiag]
  apply congrArg (fun z : ℂ => (1 : SpatialMatrix) j i + z)
  apply Finset.sum_congr rfl
  intro nu _
  rw [A_symmetric]

theorem inverseTrace_metric (N : ℕ) (c : Parameters N) (x : Point) (hd : (barGamma N c x).det ≠ 0) :
    (∑ i : SpatialIndex, ∑ j : SpatialIndex, (barGamma N c x)⁻¹ i j * barGamma N c x i j) = 3 := by
  have hi := Matrix.nonsing_inv_mul (barGamma N c x) (isUnit_iff_ne_zero.mpr hd)
  have hdiag (i : SpatialIndex) : (∑ j : SpatialIndex, (barGamma N c x)⁻¹ i j * barGamma N c x i j) = 1 := by
    calc
      _ = ((barGamma N c x)⁻¹ * barGamma N c x) i i := by
        rw [Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro j _
        exact congrArg (fun z : ℂ => (barGamma N c x)⁻¹ i j * z) (barGamma_symmetric N c x i j)
      _ = 1 := by simp only [hi, Matrix.one_apply, ite_true]
  simp only [hdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  norm_num

theorem Sigma_tracefree (N : ℕ) (c : Parameters N) (x : Point) (hd : (barGamma N c x).det ≠ 0) :
    (∑ i : SpatialIndex, ∑ j : SpatialIndex, (barGamma N c x)⁻¹ i j * Sigma N c x i j) = 0 := by
  have hc : (∑ i : SpatialIndex, ∑ j : SpatialIndex,
      (barGamma N c x)⁻¹ i j * (barGamma N c x i j * inverseTrace N c x / 3)) =
      (inverseTrace N c x / 3) *
        (∑ i : SpatialIndex, ∑ j : SpatialIndex, (barGamma N c x)⁻¹ i j * barGamma N c x i j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  unfold Sigma
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hc, inverseTrace_metric N c x hd]
  change inverseTrace N c x - inverseTrace N c x / 3 * 3 = 0
  ring

theorem analyticAt_Sigma (N : ℕ) (u : Parameters N × Point) (hd : (barGamma N u.1 u.2).det ≠ 0)
    (i j : SpatialIndex) : AnalyticAt ℂ (fun v : Parameters N × Point => Sigma N v.1 v.2 i j) u := by
  have ht : AnalyticAt ℂ (fun v : Parameters N × Point => inverseTrace N v.1 v.2) u := by
    unfold inverseTrace
    apply Finset.analyticAt_fun_sum
    intro a _
    apply Finset.analyticAt_fun_sum
    intro b _
    exact (AnalyticMatrixInverse.analyticAt_inverse_component
      (fun v : Parameters N × Point => barGamma N v.1 v.2) (analyticAt_barGamma N u) hd a b).fun_mul
        (analyticAt_rawB N u a b)
  exact (analyticAt_rawB N u i j).fun_sub (((analyticAt_barGamma N u i j).fun_mul ht).div_const)

theorem amplitudeLine_zero (N : ℕ) (w : Parameters N) : amplitudeLine N w 0 = 0 := by
  funext nu
  simp [amplitudeLine]

private theorem sum_line_hasDerivAt {I : Type*} [Fintype I] (w F : I → ℂ) :
    HasDerivAt (fun s : ℂ => ∑ nu, (s * w nu) * F nu) (∑ nu, w nu * F nu) 0 := by
  simpa only [one_mul] using!
    HasDerivAt.fun_sum (u := Finset.univ) (fun nu _ =>
      ((hasDerivAt_id (0 : ℂ)).mul_const (w nu)).mul_const (F nu))

theorem barGamma_hasDerivAt_line (N : ℕ) (w : Parameters N) (x : Point) (i j : SpatialIndex) :
    HasDerivAt (fun s : ℂ => barGamma N (amplitudeLine N w s) x i j) (aVariation N w x i j) 0 :=
  (sum_line_hasDerivAt w (fun nu => A N nu x i j)).const_add ((1 : SpatialMatrix) i j)

theorem rawB_hasDerivAt_line (N : ℕ) (w : Parameters N) (x : Point) (i j : SpatialIndex) :
    HasDerivAt (fun s : ℂ => rawB N (amplitudeLine N w s) x i j) (bVariation N w x i j) 0 :=
  sum_line_hasDerivAt w (fun nu => B N nu x i j)

theorem bVariation_trace (N : ℕ) (w : Parameters N) (x : Point) :
    (∑ i : SpatialIndex, bVariation N w x i i) = 0 := by
  unfold bVariation
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, B_trace, mul_zero, Finset.sum_const_zero]

theorem inverseTrace_hasDerivAt_line (N : ℕ) (w : Parameters N) (x : Point) :
    HasDerivAt (fun s : ℂ => inverseTrace N (amplitudeLine N w s) x) 0 0 := by
  have hg (i j : SpatialIndex) : AnalyticAt ℂ (fun s : ℂ => barGamma N (amplitudeLine N w s) x i j) 0 := by
    unfold barGamma aVariation amplitudeLine
    apply analyticAt_const.fun_add
    apply Finset.analyticAt_fun_sum
    intro nu _
    exact (analyticAt_id.fun_mul analyticAt_const).fun_mul analyticAt_const
  have hd : (barGamma N (amplitudeLine N w 0) x).det ≠ 0 := by
    rw [amplitudeLine_zero, barGamma_zero]
    simp
  have hG (i j : SpatialIndex) :=
    (AnalyticMatrixInverse.analyticAt_inverse_component
      (fun s : ℂ => barGamma N (amplitudeLine N w s) x) hg hd i j).differentiableAt.hasDerivAt
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hG i j).fun_mul (rawB_hasDerivAt_line N w x i j)))
  apply h.congr_deriv
  simpa [amplitudeLine_zero, rawB_zero, barGamma_zero, Matrix.one_apply, ite_mul] using
    bVariation_trace N w x

theorem Sigma_hasDerivAt_line (N : ℕ) (w : Parameters N) (x : Point) (i j : SpatialIndex) :
    HasDerivAt (fun s : ℂ => Sigma N (amplitudeLine N w s) x i j) (bVariation N w x i j) 0 := by
  have h := (rawB_hasDerivAt_line N w x i j).fun_sub
    (((barGamma_hasDerivAt_line N w x i j).fun_mul (inverseTrace_hasDerivAt_line N w x)).div_const 3)
  simpa only [Sigma, amplitudeLine_zero, inverseTrace_zero, mul_zero, zero_mul,
    zero_add, zero_div, sub_zero] using! h

theorem neg_aVariation (N : ℕ) (w : Parameters N) (x : Point) (i j : SpatialIndex) :
    -aVariation N w x i j = ∑ nu, w nu * physicalA N nu x i j := by
  simp only [aVariation, A, mul_neg, Finset.sum_neg_distrib, neg_neg]

theorem neg_bVariation (N : ℕ) (w : Parameters N) (x : Point) (i j : SpatialIndex) :
    -bVariation N w x i j = ∑ nu, w nu * physicalB N nu x i j := by
  simp only [bVariation, B, mul_neg, Finset.sum_neg_distrib, neg_neg]

theorem negated_barGamma_hasDerivAt_line (N : ℕ) (w : Parameters N) (x : Point) (i j : SpatialIndex) :
    HasDerivAt (fun s : ℂ => -barGamma N (amplitudeLine N w s) x i j)
      (∑ nu, w nu * physicalA N nu x i j) 0 :=
  (barGamma_hasDerivAt_line N w x i j).neg.congr_deriv (neg_aVariation N w x i j)

theorem negated_Sigma_hasDerivAt_line (N : ℕ) (w : Parameters N) (x : Point) (i j : SpatialIndex) :
    HasDerivAt (fun s : ℂ => -Sigma N (amplitudeLine N w s) x i j)
      (∑ nu, w nu * physicalB N nu x i j) 0 :=
  (Sigma_hasDerivAt_line N w x i j).neg.congr_deriv (neg_bVariation N w x i j)

theorem eventually_seed_units (N : ℕ) (x : Point) :
    ∀ᶠ u : Parameters N × Point in 𝓝 ((0 : Parameters N), x),
      (barGamma N u.1 u.2).det ≠ 0 ∧ (barGamma N u.1 u.2)⁻¹ 0 0 ≠ 0 := by
  apply eventually_joint_normal_units (barGamma N) (analyticAt_barGamma N (0, x))
  · rw [barGamma_zero]
    simp
  · rw [barGamma_zero]
    simp

end ProjectiveTwistorEinsteinGerms.ActualTTConstraintSeed
