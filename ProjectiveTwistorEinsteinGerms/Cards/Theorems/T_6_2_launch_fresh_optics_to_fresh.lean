module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_6_2_normalization_successor_v10

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Amplitude
open scoped Topology

/-- The successor fresh optics (sixteen conjuncts) imply the old fresh optics of
`D_2_4_generation_interfaces_v2` (the first fifteen conjuncts). -/
def T_6_2_launch_fresh_optics_to_fresh : Prop :=
  ∀ {P : GenerationPresentation} {D : GenerationDomains}
    {Y : StoredRayTuple ℂ} {S : RayTuple K5Chart} {g : MetricField},
    IsLaunchFreshStoredOptics P D Y S g → IsFreshStoredOptics P D Y S g

end ProjectiveTwistorEinsteinGerms.Cards
