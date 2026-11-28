module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Analytic.Basic
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_finite_side_interfaces_v1

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Metric Amplitude
open ActualNonlinearMetricPullback (pullback)
open scoped Topology

/-- Parts (b)(c) of the metric transport from the raw exponential-flow interface
(`fnc_transportBC_of_expFlow` of finite-normalization-cartan v007). -/
def T_6_2_transport_bc_of_exp_flow : Prop :=
  FNCExpFlowSupply →
    ∀ (P : GenerationPresentation) (k : ℕ) (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
      (W : CartanGenerationWitness k) (J : CartanMetricJets k),
      HasSec5ExecutionTranscript P a E → HasMarkedReadoutMetrics a E →
      IsCartanGenerationWitness P a W → IsCartanMetricJets a W J → FNCTransportBCSupply a E W

end ProjectiveTwistorEinsteinGerms.Cards
