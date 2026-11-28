module

public import ProjectiveTwistorEinsteinGerms.Curvature.GaussianCoordinateResidual

/-!
# Actual coordinate LC coefficients of the same Gaussian metric

The metric, inverse and chart encoding are exactly those constructed in
`GaussianCoordinateResidual`.  Every coefficient is derived from its actual
coordinate derivative and the existing lowered Christoffel formula.
No Gaussian-Christoffel witness or analytic PDE solution is assumed.
Gaussian time label 00 is a chart label, not the original physical E0.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.GaussianCoordinateConnection

open FixedTangent PlaneWaves CoordinateFields CoordinateCurvature CKConstraintNormal
open GaussianCoordinateResidual
open scoped BigOperators

def chartPartial (a : Fin 4) (f : Point → ℂ) (x : Point) : ℂ :=
  coordPartial (chartIndex a) f x

def spatialFirst (gamma : SpatialField) (x : Point) (a : Fin 4) (i j : SpatialIndex) : ℂ :=
  chartPartial a (fun y => gamma y i j) x

def extrinsic (gamma : SpatialField) (x : Point) (i j : SpatialIndex) : ℂ :=
  (1 / 2 : ℂ) * spatialFirst gamma x 0 i j

def firstChart (gamma : SpatialField) (x : Point) (a b c : Fin 4) : ℂ :=
  metricFirst (metric gamma) x (chartIndex a) (chartIndex b) (chartIndex c)

theorem firstChart_eq (gamma : SpatialField) (x : Point) (a b c : Fin 4) :
    firstChart gamma x a b c = chartPartial a (fun y => blockMetric (gamma y) b c) x := by
  unfold firstChart metricFirst chartPartial
  have hf : (fun y => metric gamma y (chartIndex b) (chartIndex c)) =
      (fun y => blockMetric (gamma y) b c) := by
    funext y
    exact congrArg (fun M => M b c) (chart_metric gamma y)
  rw [hf]

theorem firstChart_time_time (gamma : SpatialField) (x : Point) (a : Fin 4) :
    firstChart gamma x a 0 0 = 0 := by
  rw [firstChart_eq]
  simp [chartPartial, coordPartial, blockMetric]

theorem firstChart_time_spatial (gamma : SpatialField) (x : Point) (a : Fin 4)
    (i : SpatialIndex) : firstChart gamma x a 0 i.succ = 0 := by
  rw [firstChart_eq]
  simp [chartPartial, coordPartial, blockMetric]

theorem firstChart_spatial_time (gamma : SpatialField) (x : Point) (a : Fin 4)
    (i : SpatialIndex) : firstChart gamma x a i.succ 0 = 0 := by
  rw [firstChart_eq]
  simp [chartPartial, coordPartial, blockMetric]

theorem firstChart_spatial_spatial (gamma : SpatialField) (x : Point) (a : Fin 4)
    (i j : SpatialIndex) : firstChart gamma x a i.succ j.succ = spatialFirst gamma x a i j := by
  rw [firstChart_eq]
  rfl

theorem spatialFirst_symmetric (gamma : SpatialField)
    (hsym : ∀ y i j, gamma y i j = gamma y j i) (x : Point) (a : Fin 4)
    (i j : SpatialIndex) : spatialFirst gamma x a i j = spatialFirst gamma x a j i := by
  unfold spatialFirst
  rw [show (fun y => gamma y i j) = (fun y => gamma y j i) from funext (fun y => hsym y i j)]

theorem extrinsic_symmetric (gamma : SpatialField)
    (hsym : ∀ y i j, gamma y i j = gamma y j i) (x : Point) (i j : SpatialIndex) :
    extrinsic gamma x i j = extrinsic gamma x j i := by
  unfold extrinsic
  rw [spatialFirst_symmetric gamma hsym x 0 i j]

def lowerChart (gamma : SpatialField) (x : Point) (a b c : Fin 4) : ℂ :=
  lowerConnection (metricFirst (metric gamma) x) (chartIndex a) (chartIndex b) (chartIndex c)

theorem lowerChart_eq (gamma : SpatialField) (x : Point) (a b c : Fin 4) :
    lowerChart gamma x a b c =
      (firstChart gamma x a b c + firstChart gamma x b a c - firstChart gamma x c a b) / 2 := rfl

theorem lowerChart_time_time (gamma : SpatialField) (x : Point) (c : Fin 4) :
    lowerChart gamma x 0 0 c = 0 := by
  refine Fin.cases ?_ (fun i => ?_) c
  · simp [lowerChart_eq, firstChart_time_time]
  · simp [lowerChart_eq, firstChart_time_spatial, firstChart_time_time]

theorem lowerChart_time_spatial_time (gamma : SpatialField) (x : Point) (i : SpatialIndex) :
    lowerChart gamma x 0 i.succ 0 = 0 := by
  simp [lowerChart_eq, firstChart_spatial_time, firstChart_time_time, firstChart_time_spatial]

theorem lowerChart_spatial_time_time (gamma : SpatialField) (x : Point) (i : SpatialIndex) :
    lowerChart gamma x i.succ 0 0 = 0 := by
  simp [lowerChart_eq, firstChart_spatial_time, firstChart_time_time]

theorem lowerChart_spatial_spatial_time (gamma : SpatialField) (x : Point)
    (i j : SpatialIndex) : lowerChart gamma x i.succ j.succ 0 = -extrinsic gamma x i j := by
  rw [lowerChart_eq, firstChart_spatial_time, firstChart_spatial_time, firstChart_spatial_spatial]
  unfold extrinsic
  ring

theorem lowerChart_time_spatial_spatial (gamma : SpatialField) (x : Point)
    (i j : SpatialIndex) : lowerChart gamma x 0 i.succ j.succ = extrinsic gamma x i j := by
  rw [lowerChart_eq, firstChart_spatial_spatial, firstChart_time_spatial, firstChart_time_spatial]
  unfold extrinsic
  ring

theorem lowerChart_spatial_time_spatial (gamma : SpatialField) (x : Point)
    (i j : SpatialIndex) : lowerChart gamma x i.succ 0 j.succ = extrinsic gamma x i j := by
  rw [lowerChart_eq, firstChart_time_spatial, firstChart_spatial_spatial, firstChart_spatial_time]
  unfold extrinsic
  ring

def spatialLowerConnection (gamma : SpatialField) (x : Point) (i j k : SpatialIndex) : ℂ :=
  (spatialFirst gamma x i.succ j k + spatialFirst gamma x j.succ i k -
    spatialFirst gamma x k.succ i j) / 2

theorem lowerChart_spatial_spatial_spatial (gamma : SpatialField) (x : Point)
    (i j k : SpatialIndex) :
    lowerChart gamma x i.succ j.succ k.succ = spatialLowerConnection gamma x i j k := by
  rw [lowerChart_eq, firstChart_spatial_spatial, firstChart_spatial_spatial,
    firstChart_spatial_spatial]
  rfl

/-- Direction, input vector, output vector are the three indices in that order. -/
def chartConnection (gamma : SpatialField) (x : Point) (a b c : Fin 4) : ℂ :=
  connection (metric gamma) (inverse gamma) x (chartIndex a) (chartIndex b) (chartIndex c)

theorem chartConnection_eq_sum (gamma : SpatialField) (x : Point) (a b c : Fin 4) :
    chartConnection gamma x a b c =
      ∑ n : Fin 4, blockMetric ((gamma x)⁻¹) c n * lowerChart gamma x a b n := by
  unfold chartConnection connection Matrix.mulVec dotProduct
  rw [← chartIndex.sum_comp (fun n => inverse gamma x (chartIndex c) n *
    lowerConnection (metricFirst (metric gamma) x) (chartIndex a) (chartIndex b) n)]
  apply Finset.sum_congr rfl
  intro n _
  change chartMatrix (inverse gamma x) c n * lowerChart gamma x a b n = _
  rw [chart_inverse]

theorem chartConnection_time_time (gamma : SpatialField) (x : Point) (c : Fin 4) :
    chartConnection gamma x 0 0 c = 0 := by
  simp only [chartConnection_eq_sum, lowerChart_time_time, mul_zero, Finset.sum_const_zero]

theorem chartConnection_time_spatial_time (gamma : SpatialField) (x : Point) (i : SpatialIndex) :
    chartConnection gamma x 0 i.succ 0 = 0 := by
  rw [chartConnection_eq_sum, Fin.sum_univ_succ]
  simp [blockMetric, lowerChart_time_spatial_time]

theorem chartConnection_spatial_time_time (gamma : SpatialField) (x : Point) (i : SpatialIndex) :
    chartConnection gamma x i.succ 0 0 = 0 := by
  rw [chartConnection_eq_sum, Fin.sum_univ_succ]
  simp [blockMetric, lowerChart_spatial_time_time]

theorem chartConnection_spatial_spatial_time (gamma : SpatialField) (x : Point)
    (i j : SpatialIndex) : chartConnection gamma x i.succ j.succ 0 = extrinsic gamma x i j := by
  rw [chartConnection_eq_sum, Fin.sum_univ_succ]
  simp [blockMetric, lowerChart_spatial_spatial_time]

theorem chartConnection_time_spatial_spatial (gamma : SpatialField) (x : Point)
    (i k : SpatialIndex) : chartConnection gamma x 0 i.succ k.succ =
      ∑ j : SpatialIndex, (gamma x)⁻¹ k j * extrinsic gamma x i j := by
  rw [chartConnection_eq_sum, Fin.sum_univ_succ]
  simp [blockMetric, lowerChart_time_spatial_spatial]

theorem chartConnection_spatial_time_spatial (gamma : SpatialField) (x : Point)
    (i k : SpatialIndex) : chartConnection gamma x i.succ 0 k.succ =
      ∑ j : SpatialIndex, (gamma x)⁻¹ k j * extrinsic gamma x i j := by
  rw [chartConnection_eq_sum, Fin.sum_univ_succ]
  simp [blockMetric, lowerChart_spatial_time_spatial]

theorem chartConnection_spatial_spatial_spatial (gamma : SpatialField) (x : Point)
    (i j k : SpatialIndex) : chartConnection gamma x i.succ j.succ k.succ =
      ∑ n : SpatialIndex, (gamma x)⁻¹ k n * spatialLowerConnection gamma x i j n := by
  rw [chartConnection_eq_sum, Fin.sum_univ_succ]
  simp [blockMetric, lowerChart_spatial_spatial_spatial]

end ProjectiveTwistorEinsteinGerms.GaussianCoordinateConnection
