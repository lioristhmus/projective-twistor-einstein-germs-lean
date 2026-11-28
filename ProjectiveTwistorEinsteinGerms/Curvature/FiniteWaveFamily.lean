module

public import ProjectiveTwistorEinsteinGerms.Analysis.AnalyticMatrixInverse
public import ProjectiveTwistorEinsteinGerms.Curvature.WaveMetricGeometry

/-!
# Actual finite wave-family metric and its joint analytic local inverse

The same ordinary matrix inverse is proved two-sided on an explicit open
joint parameter/coordinate domain containing every flat parameter point.
Physical Lorentz pairing and the original full free-jet map remain separate.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.FiniteWaveFamily

open FixedTangent PlaneWaves
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι]

abbrev Parameters (ι : Type*) := ι → ℂ
abbrev Joint (ι : Type*) := Parameters ι × Point

def metric (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)
    (u : Joint ι) : Matrix Index Index ℂ := fun b c =>
  FixedTangent.metric b c + ∑ j, u.1 j * wave (amplitude j) (τ j) (k j) (p j) u.2 b c

def inverse (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)
    (u : Joint ι) : Matrix Index Index ℂ := (metric amplitude τ k p u)⁻¹

def domain (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector) : Set (Joint ι) :=
  {u | (metric amplitude τ k p u).det ≠ 0}

theorem analyticAt_metric_component (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)
    (u : Joint ι) (b c : Index) :
    AnalyticAt ℂ (fun v => metric amplitude τ k p v b c) u := by
  unfold metric
  apply analyticAt_const.fun_add
  apply Finset.analyticAt_fun_sum
  intro j _
  exact (((ContinuousLinearMap.proj j : Parameters ι →L[ℂ] ℂ).analyticAt u.1).comp
    analyticAt_fst).fun_mul ((analyticAt_wave (amplitude j) (τ j) (k j) (p j) u.2 b c).comp
      analyticAt_snd)

theorem analyticAt_metric_entries (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)
    (u : Joint ι) : AnalyticAt ℂ (fun v b c => metric amplitude τ k p v b c) u :=
  AnalyticMatrixInverse.analyticAt_entries _ (analyticAt_metric_component amplitude τ k p u)

theorem metric_zero (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector) (x : Point) :
    metric amplitude τ k p (0, x) = FixedTangent.metric := by
  ext b c
  simp [metric]

theorem det_metric_ne_zero : FixedTangent.metric.det ≠ 0 :=
  (Matrix.isUnit_det_of_right_inverse FixedTangent.metric_mul_self).ne_zero

theorem zero_mem_domain (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector) (x : Point) :
    (0, x) ∈ domain amplitude τ k p := by
  change (metric amplitude τ k p (0, x)).det ≠ 0
  rw [metric_zero]
  exact det_metric_ne_zero

theorem domain_open (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector) :
    IsOpen (domain amplitude τ k p) := by
  have h : Continuous (fun u => (metric amplitude τ k p u).det) :=
    continuous_iff_continuousAt.mpr (fun u =>
      (AnalyticMatrixInverse.analyticAt_det _ (analyticAt_metric_component amplitude τ k p u)).continuousAt)
  exact isOpen_ne.preimage h

theorem inverse_on_domain (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)
    (u : Joint ι) (hu : u ∈ domain amplitude τ k p) :
    metric amplitude τ k p u * inverse amplitude τ k p u = 1 ∧
      inverse amplitude τ k p u * metric amplitude τ k p u = 1 :=
  ⟨Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hu),
   Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu)⟩

theorem analyticAt_inverse_component (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)
    (u : Joint ι) (hu : u ∈ domain amplitude τ k p) (b c : Index) :
    AnalyticAt ℂ (fun v => inverse amplitude τ k p v b c) u :=
  AnalyticMatrixInverse.analyticAt_inverse_component _
    (analyticAt_metric_component amplitude τ k p u) hu b c

theorem analyticAt_inverse_entries (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)
    (u : Joint ι) (hu : u ∈ domain amplitude τ k p) :
    AnalyticAt ℂ (fun v b c => inverse amplitude τ k p v b c) u :=
  AnalyticMatrixInverse.analyticAt_entries _ (analyticAt_inverse_component amplitude τ k p u hu)

theorem analyticAt_metric_entries_real (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)
    (u : Joint ι) : AnalyticAt ℝ (fun v b c => metric amplitude τ k p v b c) u :=
  (analyticAt_metric_entries amplitude τ k p u).restrictScalars

theorem analyticAt_inverse_entries_real (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector)
    (u : Joint ι) (hu : u ∈ domain amplitude τ k p) :
    AnalyticAt ℝ (fun v b c => inverse amplitude τ k p v b c) u :=
  (analyticAt_inverse_entries amplitude τ k p u hu).restrictScalars

theorem inverse_zero (amplitude : ι → ℂ) (τ : ι → ℝ) (k p : ι → Covector) (x : Point) :
    inverse amplitude τ k p (0, x) = metricInverse := by
  have hi := inverse_on_domain amplitude τ k p (0, x) (zero_mem_domain amplitude τ k p x)
  have hl : inverse amplitude τ k p (0, x) * FixedTangent.metric = 1 := by
    simpa only [metric_zero] using hi.2
  have hr : FixedTangent.metric * metricInverse = 1 := by
    rw [metricInverse_eq_metric, metric_mul_self]
  exact left_inv_eq_right_inv hl hr

end ProjectiveTwistorEinsteinGerms.FiniteWaveFamily
