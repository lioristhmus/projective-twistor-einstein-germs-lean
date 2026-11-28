module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10

/-!
# Direct analytic generation normalization (Section 6.2, Proposition 6.2)

Formalizes `LaunchDirectAnalyticNormalization` from registered
`ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10`:
for every valid generation presentation `P` and generation input `a`, there exist a Cartan
generation witness `W` and an analytic generation normalization `B` satisfying
`IsCartanGenerationWitness P a W` and `IsLaunchAnalyticNormalization P a W B`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 Proposition 6.2 (L1226–1278).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Direct analytic generation normalization (`LaunchDirectAnalyticNormalization`, Proposition 6.2). -/
def T_6_2_launch_direct_analytic_normalization_v2 : Prop :=
  LaunchDirectAnalyticNormalization

end ProjectiveTwistorEinsteinGerms.Cards
