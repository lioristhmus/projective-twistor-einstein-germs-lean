module

public import ProjectiveTwistorEinsteinGerms.Formal.ActualJacobiEquation
public import ProjectiveTwistorEinsteinGerms.Formal.ActualVariationGram

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.FormalActualJacobiRecovery

open FixedTangent FormalNormalMetric FormalParallelTransport FormalParallelVariation
open FormalActualVariationGram FormalTimeRadialCurvature FormalActualJacobiEquation
open scoped BigOperators Matrix

variable {R : Type*} [CommRing R] [Algebra ℂ R]

/-- Shifted finite coefficient readout of the original initialized formal Jacobi recursion.
For an arbitrary K this is a total coefficient definition, not a t=1 evaluation. -/
def recurrenceReadout (K : TimeMatrix R) : Metric R := fun i j d =>
  MvPowerSeries.coeff d (PowerSeries.coeff (d.degree + 1)
    (FormalJacobi.series K (fun k => MvPowerSeries.C (initialBasis j k)) i))

theorem recurrenceReadout_coeff (K : TimeMatrix R) (i j : Index) (d : Index →₀ ℕ) :
    MvPowerSeries.coeff d (recurrenceReadout K i j) =
      MvPowerSeries.coeff d (PowerSeries.coeff (d.degree + 1)
        (FormalJacobi.series K (fun k => MvPowerSeries.C (initialBasis j k)) i)) := rfl

def recurrenceGram (K : TimeMatrix R) : Metric R :=
  (recurrenceReadout K).transpose * tangentMatrix * recurrenceReadout K

/-- On the ACTUAL same-g K, initialized recursion uniqueness identifies this
readout with the already constructed finite actual coordinate-variation readout. -/
theorem recurrenceReadout_eq_actual (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) :
    recurrenceReadout (parallelJacobiOperator g) = variationReadout g := by
  funext i j
  apply MvPowerSeries.ext
  intro d
  change MvPowerSeries.coeff d (recurrenceReadout (parallelJacobiOperator g) i j) =
    MvPowerSeries.coeff d (jacobiSpatial g (initialBasis j) i)
  rw [recurrenceReadout_coeff,jacobiSpatial_coeff]
  have h := jacobiField_eq_series g hg hGeo (initialBasis j)
  exact congrArg (fun f : Index → PowerSeries (Series R) =>
    MvPowerSeries.coeff d (PowerSeries.coeff (d.degree + 1) (f i))) h.symm

/-- The finite Gram of the actual-K initialized Jacobi recursion recovers SAME g. -/
theorem recurrenceGram_eq_metric (g : Metric R) (hg : IsMarkedMetric g)
    (hGeo : GeodesicNormal g) : recurrenceGram (parallelJacobiOperator g) = g := by
  unfold recurrenceGram
  rw [recurrenceReadout_eq_actual g hg hGeo]
  exact variationGram_eq_metric g hg

/-- Marked geodesic metrics are determined by their ACTUAL parallel radial K.
Connecting this K to the source completed curvature list remains a separate gate. -/
theorem metric_unique_of_actual_parallel_K (g h : Metric R)
    (hg : IsMarkedMetric g) (hh : IsMarkedMetric h)
    (hgGeo : GeodesicNormal g) (hhGeo : GeodesicNormal h)
    (hK : parallelJacobiOperator g = parallelJacobiOperator h) : g = h := by
  calc
    g = recurrenceGram (parallelJacobiOperator g) := (recurrenceGram_eq_metric g hg hgGeo).symm
    _ = recurrenceGram (parallelJacobiOperator h) := congrArg recurrenceGram hK
    _ = h := recurrenceGram_eq_metric h hh hhGeo

end ProjectiveTwistorEinsteinGerms.FormalActualJacobiRecovery
