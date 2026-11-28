module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_finite_side_interfaces_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology

/-- Existence of the finite normalization with the Cartan metric as representative (`fnc_launchFiniteSourceNormalization`). -/
def T_6_2_launch_finite_source_normalization : Prop :=
  ∀ {k : ℕ}
    {P : GenerationPresentation}
    {a : GenerationInput k}
    {E : Sec5ExecutionTranscript k}
    {W : CartanGenerationWitness k}
    {B : AnalyticGenerationNormalization k}
    {J : CartanMetricJets k}
    (_ : HasSec5ExecutionTranscript P a E)
    (_ : IsCartanGenerationWitness P a W)
    (_ : IsLaunchAnalyticNormalization P a W B)
    (_ : IsCartanMetricJets a W J)
    (_ : FNCFreshOpticsShrinkable P W B)
    (_ : FNCTransportBCSupply a E W),
    (∃ F : FiniteGenerationNormalization k, IsLaunchFiniteSourceNormalization P a E F)

end ProjectiveTwistorEinsteinGerms.Cards
