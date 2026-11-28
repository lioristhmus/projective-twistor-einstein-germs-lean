module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open PlaneWaves CoordinateFields

/-- Two metric germs are fixed-mark isometric exactly when some map germ is a fixed-mark
isometry from the first to the second (the two definitions differ only in naming the map). -/
def T_2_4_fixed_mark_isometric_iff_via : Prop :=
  ∀ g h : MetricField, FixedMarkIsometric g h ↔ ∃ F : Point → Point, IsFixedMarkIsometryVia F g h

end ProjectiveTwistorEinsteinGerms.Cards
