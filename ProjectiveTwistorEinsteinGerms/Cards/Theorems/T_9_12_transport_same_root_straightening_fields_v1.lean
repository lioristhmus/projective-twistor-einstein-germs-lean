module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_9_10_independent_rooted_source_counit_v1

@[expose] public section

set_option autoImplicit false

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Set

/-- Compare two presentations of the same marked original root only through
the four fields read by the actual straightening. The caller's selected
root and frame are not replaced by the other root. -/
def T_9_12_transport_same_root_straightening_fields_v1 : Prop :=
  ∀ {ι α : Type} {Q : IndependentOperatorTuple ι} {x : MPt → MPt}
    (R_chosen R_source : H1LocalSlitProjectiveCalibrationV1 (α := α) (fun _ : MPt => Q) x),
    (∀ c, 0 ∈ R_chosen.X c → 0 ∈ R_source.X c) →
    (∀ c, R_chosen.index c = R_source.index c) →
    (∀ c, R_chosen.V c = R_source.V c) →
    (∀ c, R_chosen.standard c 0 = R_source.standard c 0) →
    SameSourceOldStraightening R_source → SameSourceOldStraightening R_chosen

end ProjectiveTwistorEinsteinGerms.Cards

end
