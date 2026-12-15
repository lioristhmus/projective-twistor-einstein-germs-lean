module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_noncircular_trial_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_moser_step_defs_v1

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Set

/-- The independently constructed normalized support of the uncorrected
trial coincides on the common retained cover with the graph of the same
fixed-rule execution. The comparison includes its moving first prolongation. -/
def T_h_5_trial_stored_graph_v1 : Prop :=
  ∀ {k : ℕ} {P : GenerationPresentation} {a : GenerationInput k} {E : Sec5ExecutionTranscript k}
    {N : ℕ} {p : GenerationParam k},
    HasFixedRuleSec5Transcript P a E → p ∈ a.base →
    HasNonCircularSec5TrialStageAt P a E N p →
    let C := E.trial N p
    let T := E.trialReadout N p
    ∀ R : JointFiniteScalarRepresentative C,
      ∀ x ∈ Metric.ball (0 : MPt) (min R.baseRadius T.pointRadius),
        ∀ i q, q ∈ finiteScalarDirectionDomain (min R.directionRadius T.directionRadius) →
          R.scalar i x q = C.graph i x q ∧
          ∀ ε : ℂ,
            k5Jet1 (fun b => jetLift (N+1) (R.scalar i x b) ε) q =
              k5Jet1 (ft4GraphLift C.graph ε i x) q

end ProjectiveTwistorEinsteinGerms.Cards

end
