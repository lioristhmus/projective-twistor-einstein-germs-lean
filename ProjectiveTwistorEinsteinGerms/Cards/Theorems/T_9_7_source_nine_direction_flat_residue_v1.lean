module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_5_9_prefix_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_3_launch_comparison_defs_v1
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_jet_truncation

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude Filter Set Metric
open scoped Topology

/-- At every interior point of the retained readout ball, the stage's flat
scalar residue supplies the nine flat covectors of the actual raw graph. -/
def T_9_7_source_nine_direction_flat_residue_v1 : Prop :=
  ∀ {k : ℕ} (P : GenerationPresentation) (a : GenerationInput k) (E : Sec5ExecutionTranscript k)
    (N : ℕ) (p : GenerationParam k) (x : MPt),
    HasFixedRuleSec5Transcript P a E → p ∈ a.base →
    x ∈ ball (0 : MPt) (E.readout N p).pointRadius →
    let v := fun j c => jetTrunc N (fun ε => nineSpinEntries
      (nineGraphCovectors ((E.readout N p).lift.graph ε (false,false)) x j) c)
    ∀ j c, residue N (v j c) = algebraMap ℚ ℂ (nineFlatCovectors j c)

end ProjectiveTwistorEinsteinGerms.Cards

end
