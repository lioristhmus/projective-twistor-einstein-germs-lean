module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ

/-!
# Fixed-mark isometries with a named map (manuscript 168, 644)

`IsFixedMarkIsometryVia F g h`: the map germ `F` is a fixed-mark isometry from the germ of `g`
to the germ of `h`: `F` is analytic at the mark, `F 0 = 0`, `DF(0) = id` (it preserves the
marked tangent and spin frame, with the identity spin lift), and `F^* h = g` near the mark.
This is the body of `FixedMarkIsometric g h` (`D_2_4_einstein_germ`) with the map named, so that
statements can say that the isometry induced by a comparison of ray objects is its own map germ
`ψ` (full faithfulness, Proposition 4.3). `FixedMarkIsometric g h ↔ ∃ F, IsFixedMarkIsometryVia
F g h` holds by unfolding the definitions.
-/

@[expose] public section

noncomputable section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology

/-- `F` is a fixed-mark isometry from the germ of `g` to the germ of `h`. -/
def IsFixedMarkIsometryVia (F : Point → Point) (g h : MetricField) : Prop :=
  AnalyticAt ℂ F 0 ∧ F 0 = 0 ∧
    HasFDerivAt F (ContinuousLinearMap.id ℂ Point) 0 ∧
    ActualNonlinearMetricPullback.pullback F h =ᶠ[𝓝 (0 : Point)] g

end ProjectiveTwistorEinsteinGerms.Cards
