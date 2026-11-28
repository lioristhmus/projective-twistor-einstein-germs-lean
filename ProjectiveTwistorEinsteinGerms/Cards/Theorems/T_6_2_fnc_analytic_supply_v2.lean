module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_finite_side_interfaces_v1

/-!
# Premise 2: analytic normalization supply with shrinkable fresh optics (Section 6.2)

Formalizes `FNCAnalyticSupply` from registered
`ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_finite_side_interfaces_v1`:
for every valid generation presentation `P` and generation input `a`, there exist a Cartan
generation witness `W` and an analytic generation normalization `B` satisfying
`IsCartanGenerationWitness P a W`, `IsLaunchAnalyticNormalization P a W B`, and
`FNCFreshOpticsShrinkable P W B`.

Manuscript: `source/paper-v1.0/manuscript.md`, §6.2 Proposition 6.2 (L1226–1278).
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Premise 2 (`FNCAnalyticSupply`): Cartan witness and analytic generation normalization with
shrinkable fresh optics for every generation presentation and input. -/
def T_6_2_fnc_analytic_supply_v2 : Prop :=
  FNCAnalyticSupply

end ProjectiveTwistorEinsteinGerms.Cards
