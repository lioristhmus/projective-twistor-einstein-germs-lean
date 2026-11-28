module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- Near any concrete null direction, the radial frame supplies one common
spinor chart and a continuous angular readout in its open buffered parent. -/
def T_4_2_short_open_spin_chart : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (R r : ℝ),
    IsRadialFrameOn g R F → r ≤ R → ∀ q : ShortNullCone g r,
      ∃ (c : Bool × Bool) (Z : ShortNullCone g r → ℂ × ℂ),
        ‖Z q‖ ≤ 1 ∧ ContinuousAt Z q ∧
        ∀ᶠ v in 𝓝 q, ‖Z v‖ < 5/4 ∧
          ∃ a : ℂˣ, v.val.2 = (a:ℂ) • (F v.val.1).mulVec (nullDir c (Z v))
end ProjectiveTwistorEinsteinGerms.Cards
