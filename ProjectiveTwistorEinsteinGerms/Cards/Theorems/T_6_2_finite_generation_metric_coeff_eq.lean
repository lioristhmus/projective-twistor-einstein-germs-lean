module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_generation_interfaces_v2

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Amplitude
open ActualNonlinearMetricPullback (pullback)
open scoped Topology

/-- Two finite marked normal Einstein formal metrics with the same label and records agree (`finiteGenerationMetric_coeff_eq`). -/
def T_6_2_finite_generation_metric_coeff_eq : Prop :=
  ∀ {N : ℕ}
    {Λ : ℂ}
    {U : OriginalInputRep}
    {G J : FormalNormalMetric.Metric (JetAlgebra N)}
    (_ : IsFiniteGenerationMetric N Λ U G)
    (_ : IsFiniteGenerationMetric N Λ U J)
    (i j : Index)
    (d : Index →₀ ℕ),
    (MvPowerSeries.coeff d (G i j) = MvPowerSeries.coeff d (J i j))

end ProjectiveTwistorEinsteinGerms.Cards
