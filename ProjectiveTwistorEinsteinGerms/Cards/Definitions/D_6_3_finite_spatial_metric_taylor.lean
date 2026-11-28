module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_spatial_taylor_slice
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import ProjectiveTwistorEinsteinGerms.Formal.MetricNaturality
public import ProjectiveTwistorEinsteinGerms.Formal.NormalGaussEquivalence
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Amplitude
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open FormalNormalMetric FormalMetricNaturality
open scoped Topology BigOperators

/-- Take the actual spatial Taylor coefficient first, then its retained amplitude jet. -/
def finiteSpatialMetricTaylor (N : ℕ) (g : ℂ → MetricField) :
    FormalNormalMetric.Metric (JetAlgebra N) :=
  fun i j d => jetTrunc N (fun e => MvPowerSeries.coeff d
    (spatialTaylorSlice (fun z => g z.1 z.2 i j) e))

end ProjectiveTwistorEinsteinGerms.Cards
