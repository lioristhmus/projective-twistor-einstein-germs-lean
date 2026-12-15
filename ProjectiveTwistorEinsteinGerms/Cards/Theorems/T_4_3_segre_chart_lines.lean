module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent

/-- All charts of the marked Segre cone describe exactly the nonzero
determinant-zero vectors up to scale, with the usual product-chart
identification, including poles. -/
def T_4_3_segre_chart_lines : Prop :=
  (∀ (c d : Bool × Bool) (z w : ℂ × ℂ), P1P1Same c.1 c.2 z d.1 d.2 w ↔
     ∃ t : ℂ, t ≠ 0 ∧ nullDir c z = t • nullDir d w) ∧
  (∀ v : MPt, v ≠ 0 → v (0,0) * v (1,1) - v (0,1) * v (1,0) = 0 →
    ∃ (c : Bool × Bool) (z : ℂ × ℂ) (t : ℂ), t ≠ 0 ∧ v = t • nullDir c z)

end ProjectiveTwistorEinsteinGerms.Cards
