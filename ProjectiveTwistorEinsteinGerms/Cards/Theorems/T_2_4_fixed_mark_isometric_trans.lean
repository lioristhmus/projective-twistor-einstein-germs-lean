module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Fixed-mark isometry of metric germs is transitive, and equal germs are fixed-mark
isometric (through the identity map). -/
def T_2_4_fixed_mark_isometric_trans : Prop :=
  (∀ g h k : MetricField, FixedMarkIsometric g h → FixedMarkIsometric h k →
    FixedMarkIsometric g k) ∧
  (∀ g h : MetricField, g =ᶠ[𝓝 (0 : Point)] h → FixedMarkIsometric g h)

end ProjectiveTwistorEinsteinGerms.Cards
