module

public import ProjectiveTwistorEinsteinGerms.Formal.ParallelVariation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalActualVariationGram

open FixedTangent FormalNormalMetric FormalParallelHomogeneity FormalSpatialParallelFrame
open FormalParallelVariation
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R] [Algebra ℂ R]

def initialBasis (j : Index) : Index → R := fun i => (1 : Matrix Index Index R) i j

/-- Readout of the ACTUAL t*P^-1 coordinate-variation candidate on original basis vectors.
The original curvature/Jacobi equation is not assumed or claimed here. -/
def variationReadout (g : Metric R) : Metric R :=
  fun i j => jacobiSpatial g (initialBasis j) i

theorem variationReadout_eq_reverse (g : Metric R) : variationReadout g = spatialReverse g := by
  funext i j
  change jacobiSpatial g (initialBasis j) i = spatialReverse g i j
  rw [congrFun (jacobiSpatial_eq_actual_inverse g (initialBasis j)) i]
  calc
    _ = (spatialReverse g *
        (MvPowerSeries.C : R →+* Series R).mapMatrix (1 : Matrix Index Index R)) i j := rfl
    _ = _ := by rw [map_one,mul_one]

def tangentMatrix : Metric R :=
  (MvPowerSeries.C : R →+* Series R).mapMatrix (metricOver R)

theorem tangentMatrix_eq_eta : tangentMatrix (R := R) = eta := rfl

def variationGram (g : Metric R) : Metric R :=
  (variationReadout g).transpose * tangentMatrix * variationReadout g

/-- The finite Gram expression of this actual candidate recovers the SAME g.
Identifying the candidate with the original completed-C Jacobi solution remains open. -/
theorem variationGram_eq_metric (g : Metric R) (hg : IsMarkedMetric g) :
    variationGram g = g := by
  have hc : (spatialTransport g).transpose * g * spatialTransport g = tangentMatrix := by
    rw [tangentMatrix_eq_eta]
    exact spatialTransport_preserves_metric g hg
  unfold variationGram
  rw [variationReadout_eq_reverse,← hc]
  calc
    _ = (spatialTransport g * spatialReverse g).transpose * g *
        (spatialTransport g * spatialReverse g) := by
      simp only [Matrix.transpose_mul,Matrix.mul_assoc]
    _ = g := by
      rw [spatialTransport_mul_reverse,Matrix.transpose_one,one_mul,mul_one]

end ProjectiveTwistorEinsteinGerms.FormalActualVariationGram
