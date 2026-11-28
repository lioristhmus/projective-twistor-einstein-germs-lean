module

public import ProjectiveTwistorEinsteinGerms.Analysis.CKConstraintNormal
public import ProjectiveTwistorEinsteinGerms.Curvature.WaveMetricGeometry
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Actual Gaussian metric, inverse, Ricci and Einstein residual components

The metric here is the coordinate construction `-dt^2 + gamma`.  `chartIndex`
only encodes the four Gaussian coordinate labels in the existing `Index` type.
Its time label `00` is not the original Hermitian physical frame vector E0,
and no identification with the original spin solder is asserted.

All curvature contractions use the existing actual coordinate LC curvature.
Opposite-signature transfer, Gaussian Ricci identities, mixed Ricci symmetry,
contracted Bianchi and analytic evolution remain separate obligations.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.GaussianCoordinateResidual

open FixedTangent PlaneWaves CoordinateFields CKConstraintNormal
open scoped BigOperators

abbrev SpatialField := Point → SpatialMatrix

def chartIndex : Fin 4 ≃ Index := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm

def chartMatrix (M : Matrix Index Index ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  fun a b => M (chartIndex a) (chartIndex b)

theorem chartMatrix_injective : Function.Injective chartMatrix := by
  intro M N h
  ext a b
  have he := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ =>
    A (chartIndex.symm a) (chartIndex.symm b)) h
  simpa only [chartMatrix, Equiv.apply_symm_apply] using he

theorem chartMatrix_mul (M N : Matrix Index Index ℂ) :
    chartMatrix (M * N) = chartMatrix M * chartMatrix N := by
  ext a b
  change (∑ k, M (chartIndex a) k * N k (chartIndex b)) =
    ∑ k : Fin 4, M (chartIndex a) (chartIndex k) * N (chartIndex k) (chartIndex b)
  exact (chartIndex.sum_comp (fun k => M (chartIndex a) k * N k (chartIndex b))).symm

theorem chartMatrix_one : chartMatrix (1 : Matrix Index Index ℂ) = 1 := by
  ext a b
  simp [chartMatrix, Matrix.one_apply]

def blockMetric (gamma : SpatialMatrix) : Matrix (Fin 4) (Fin 4) ℂ :=
  Fin.cases (Fin.cases (-1) (fun _ => 0))
    (fun i => Fin.cases 0 (fun j => gamma i j))

theorem blockMetric_time_time (gamma : SpatialMatrix) : blockMetric gamma 0 0 = -1 := rfl

theorem blockMetric_time_spatial (gamma : SpatialMatrix) (i : SpatialIndex) :
    blockMetric gamma 0 i.succ = 0 := rfl

theorem blockMetric_spatial_time (gamma : SpatialMatrix) (i : SpatialIndex) :
    blockMetric gamma i.succ 0 = 0 := rfl

theorem blockMetric_spatial_spatial (gamma : SpatialMatrix) (i j : SpatialIndex) :
    blockMetric gamma i.succ j.succ = gamma i j := rfl

theorem blockMetric_mul_spatial (G gamma : SpatialMatrix) (i j : SpatialIndex) :
    (blockMetric G * blockMetric gamma) i.succ j.succ = (G * gamma) i j := by
  simp [Matrix.mul_apply, Fin.sum_univ_succ, blockMetric]

theorem blockMetric_mul_one (G gamma : SpatialMatrix) (h : G * gamma = 1) :
    blockMetric G * blockMetric gamma = 1 := by
  ext a b
  refine Fin.cases ?_ (fun i => ?_) a
  · refine Fin.cases ?_ (fun j => ?_) b
    · norm_num [Matrix.mul_apply, Fin.sum_univ_succ, blockMetric]
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, blockMetric, Matrix.one_apply]
      exact Ne.symm (Fin.succ_ne_zero j)
  · refine Fin.cases ?_ (fun j => ?_) b
    · simp [Matrix.mul_apply, Fin.sum_univ_succ, blockMetric]
    · rw [blockMetric_mul_spatial, h]
      simp [Matrix.one_apply]

def metric (gamma : SpatialField) : MetricField := fun x a b =>
  blockMetric (gamma x) (chartIndex.symm a) (chartIndex.symm b)

def inverse (gamma : SpatialField) : MetricField := metric (fun x => (gamma x)⁻¹)

theorem chart_metric (gamma : SpatialField) (x : Point) :
    chartMatrix (metric gamma x) = blockMetric (gamma x) := by
  ext a b
  simp [chartMatrix, metric]

theorem chart_inverse (gamma : SpatialField) (x : Point) :
    chartMatrix (inverse gamma x) = blockMetric ((gamma x)⁻¹) :=
  chart_metric (fun y => (gamma y)⁻¹) x

theorem metric_inverse (gamma : SpatialField) (x : Point) (hdet : (gamma x).det ≠ 0) :
    metric gamma x * inverse gamma x = 1 ∧ inverse gamma x * metric gamma x = 1 := by
  constructor
  · apply chartMatrix_injective
    rw [chartMatrix_mul, chart_metric, chart_inverse, chartMatrix_one]
    exact blockMetric_mul_one _ _ (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet))
  · apply chartMatrix_injective
    rw [chartMatrix_mul, chart_metric, chart_inverse, chartMatrix_one]
    exact blockMetric_mul_one _ _ (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet))

def coordinateRicci (gamma : SpatialField) (x : Point) : Matrix (Fin 4) (Fin 4) ℂ :=
  chartMatrix (fun a b => WaveMetricGeometry.ricci (metric gamma) (inverse gamma) x a b)

def hamiltonian (gamma : SpatialField) (Lambda : ℂ) (x : Point) : ℂ :=
  coordinateRicci gamma x 0 0 + Lambda

def momentum (gamma : SpatialField) (x : Point) (i : SpatialIndex) : ℂ :=
  coordinateRicci gamma x 0 i.succ

def einsteinResidual (gamma : SpatialField) (Lambda : ℂ) (x : Point) :
    Matrix Index Index ℂ := fun a b =>
  WaveMetricGeometry.ricci (metric gamma) (inverse gamma) x a b -
    WaveMetricGeometry.scalarCurvature (metric gamma) (inverse gamma) x / 2 * metric gamma x a b +
      Lambda * metric gamma x a b

theorem inverse_metric_trace (gamma : SpatialMatrix)
    (hsym : ∀ i j, gamma i j = gamma j i) (hdet : gamma.det ≠ 0) :
    (∑ i, ∑ j, gamma⁻¹ i j * gamma i j) = 3 := by
  calc
    _ = ∑ i, ∑ j, gamma⁻¹ i j * gamma j i := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hsym i j]
    _ = ∑ i, (gamma⁻¹ * gamma) i i := rfl
    _ = 3 := by
      rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet)]
      norm_num [Fin.sum_univ_three, Matrix.one_apply]

theorem scalar_coordinates (gamma : SpatialField) (x : Point) :
    WaveMetricGeometry.scalarCurvature (metric gamma) (inverse gamma) x =
      ∑ a : Fin 4, ∑ b : Fin 4,
        blockMetric ((gamma x)⁻¹) a b * coordinateRicci gamma x a b := by
  unfold WaveMetricGeometry.scalarCurvature
  rw [← chartIndex.sum_comp (fun a => ∑ b,
    inverse gamma x a b * WaveMetricGeometry.ricci (metric gamma) (inverse gamma) x a b)]
  apply Finset.sum_congr rfl
  intro a _
  rw [← chartIndex.sum_comp (fun b => inverse gamma x (chartIndex a) b *
    WaveMetricGeometry.ricci (metric gamma) (inverse gamma) x (chartIndex a) b)]
  change (∑ b : Fin 4, chartMatrix (inverse gamma x) a b * coordinateRicci gamma x a b) = _
  rw [chart_inverse]

theorem scalar_eq_fourLambda_sub_hamiltonian (gamma : SpatialField) (Lambda : ℂ) (x : Point)
    (hsym : ∀ i j, gamma x i j = gamma x j i) (hdet : (gamma x).det ≠ 0)
    (hspatial : ∀ i j, coordinateRicci gamma x i.succ j.succ = Lambda * gamma x i j) :
    WaveMetricGeometry.scalarCurvature (metric gamma) (inverse gamma) x =
      4 * Lambda - hamiltonian gamma Lambda x := by
  have hrow (a : Fin 4) :
      (∑ b : Fin 4, blockMetric ((gamma x)⁻¹) a b * coordinateRicci gamma x a b) =
        blockMetric ((gamma x)⁻¹) a 0 * coordinateRicci gamma x a 0 +
          ∑ j : SpatialIndex, blockMetric ((gamma x)⁻¹) a j.succ *
            coordinateRicci gamma x a j.succ := Fin.sum_univ_succ _
  have hcontract :
      (∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma x)⁻¹ i j * (Lambda * gamma x i j)) =
        Lambda * (∑ i : SpatialIndex, ∑ j : SpatialIndex, (gamma x)⁻¹ i j * gamma x i j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [scalar_coordinates, Fin.sum_univ_succ]
  simp_rw [hrow]
  simp only [blockMetric_time_time, blockMetric_time_spatial, blockMetric_spatial_time,
    blockMetric_spatial_spatial, neg_one_mul, zero_mul, Finset.sum_const_zero,
    zero_add, add_zero, hspatial]
  rw [hcontract, inverse_metric_trace (gamma x) hsym hdet]
  unfold hamiltonian
  ring

theorem einsteinResidual_coordinates (gamma : SpatialField) (Lambda : ℂ) (x : Point)
    (a b : Fin 4) :
    chartMatrix (einsteinResidual gamma Lambda x) a b = coordinateRicci gamma x a b -
      WaveMetricGeometry.scalarCurvature (metric gamma) (inverse gamma) x / 2 *
        blockMetric (gamma x) a b + Lambda * blockMetric (gamma x) a b := by
  change coordinateRicci gamma x a b -
    WaveMetricGeometry.scalarCurvature (metric gamma) (inverse gamma) x / 2 *
      chartMatrix (metric gamma x) a b + Lambda * chartMatrix (metric gamma x) a b = _
  rw [chart_metric]

theorem einsteinResidual_time_time (gamma : SpatialField) (Lambda : ℂ) (x : Point)
    (hsym : ∀ i j, gamma x i j = gamma x j i) (hdet : (gamma x).det ≠ 0)
    (hspatial : ∀ i j, coordinateRicci gamma x i.succ j.succ = Lambda * gamma x i j) :
    chartMatrix (einsteinResidual gamma Lambda x) 0 0 = hamiltonian gamma Lambda x / 2 := by
  rw [einsteinResidual_coordinates, scalar_eq_fourLambda_sub_hamiltonian gamma Lambda x
    hsym hdet hspatial, blockMetric_time_time]
  unfold hamiltonian
  ring

theorem einsteinResidual_time_spatial (gamma : SpatialField) (Lambda : ℂ) (x : Point)
    (i : SpatialIndex) :
    chartMatrix (einsteinResidual gamma Lambda x) 0 i.succ = momentum gamma x i := by
  rw [einsteinResidual_coordinates, blockMetric_time_spatial]
  simp only [mul_zero, sub_zero, add_zero, momentum]

theorem einsteinResidual_spatial_time (gamma : SpatialField) (Lambda : ℂ) (x : Point)
    (i : SpatialIndex) :
    chartMatrix (einsteinResidual gamma Lambda x) i.succ 0 = coordinateRicci gamma x i.succ 0 := by
  rw [einsteinResidual_coordinates, blockMetric_spatial_time]
  simp only [mul_zero, sub_zero, add_zero]

theorem einsteinResidual_spatial_spatial (gamma : SpatialField) (Lambda : ℂ) (x : Point)
    (hsym : ∀ i j, gamma x i j = gamma x j i) (hdet : (gamma x).det ≠ 0)
    (hspatial : ∀ i j, coordinateRicci gamma x i.succ j.succ = Lambda * gamma x i j)
    (i j : SpatialIndex) :
    chartMatrix (einsteinResidual gamma Lambda x) i.succ j.succ =
      hamiltonian gamma Lambda x / 2 * gamma x i j := by
  rw [einsteinResidual_coordinates, scalar_eq_fourLambda_sub_hamiltonian gamma Lambda x
    hsym hdet hspatial, blockMetric_spatial_spatial, hspatial]
  ring

end ProjectiveTwistorEinsteinGerms.GaussianCoordinateResidual
