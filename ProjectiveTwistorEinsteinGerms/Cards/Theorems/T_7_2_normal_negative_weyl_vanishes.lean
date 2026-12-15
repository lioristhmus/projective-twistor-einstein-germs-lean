module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- For a marked normal Einstein metric on the ball of radius `ρ` with a radially parallel frame
`E`, if every negative free record vanishes, the negative Weyl spinor read in `E` vanishes at
every point of the ball. -/
def T_7_2_normal_negative_weyl_vanishes : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ g ρ → IsRadialFrameOn g ρ E →
    (∀ r, germMinusRecord Λ g r = 0) →
    ∀ x ∈ Metric.ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
      negativeWeylSpinor Λ g E x A B C D = 0

end ProjectiveTwistorEinsteinGerms.Cards
