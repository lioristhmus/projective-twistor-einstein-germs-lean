module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields WithLp

/-- The physical projectivized null directions over an actual inner point
form a compact sky in the quotient topology of the full direction bundle. -/
def T_4_2_short_sky_compact : Prop :=
  ∀ (g : MetricField) (r : ℝ) (x : Point), ‖(toLp 2 x : EuclideanSpace ℂ Index)‖ < r →
    IsCompact {P : ShortDirection g r | ∃ k : Point, shortRep P x k}
end ProjectiveTwistorEinsteinGerms.Cards
