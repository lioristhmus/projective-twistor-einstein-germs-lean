module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_finite_spatial_metric_taylor
public import ProjectiveTwistorEinsteinGerms.Analysis.ActualRadialNormalBridge
public import ProjectiveTwistorEinsteinGerms.Formal.MetricNaturality
public import ProjectiveTwistorEinsteinGerms.Formal.NormalGaussEquivalence

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Amplitude
open ActualMetricCovariantSlotCommutator (ordinaryMetricInverse)
open FormalNormalMetric FormalMetricNaturality
open scoped Topology BigOperators

/-- Internal auxiliary card (§6.3). Transport the ordinary radial equation to the actual finite coefficient ring.
The ordinary representatives may have arbitrary higher amplitude coefficients in their marked Gram matrices. -/
def T_6_3_finite_spatial_metric_taylor_marked_normal : Prop :=
  ∀ (N : ℕ) (g : ℂ → MetricField),
    (∀ i j, AnalyticAt ℂ (fun z : ℂ × Point => g z.1 z.2 i j) (0, 0)) →
    (∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), ∀ i j, g z.1 z.2 i j = g z.1 z.2 j i) →
    (∀ᶠ z in 𝓝 ((0 : ℂ), (0 : Point)), (g z.1 z.2).det ≠ 0 ∧
      ∀ m : Index, (∑ a : Index, ∑ b : Index,
        connection (g z.1) (ordinaryMetricInverse (g z.1)) z.2 a b m * z.2 a * z.2 b) = 0) →
    (∀ i j, jetTrunc N (fun e => g e 0 i j) = metricOver (JetAlgebra N) i j) →
    (IsMarkedMetric (finiteSpatialMetricTaylor N g) ∧
    GeodesicNormal (finiteSpatialMetricTaylor N g))

end ProjectiveTwistorEinsteinGerms.Cards
