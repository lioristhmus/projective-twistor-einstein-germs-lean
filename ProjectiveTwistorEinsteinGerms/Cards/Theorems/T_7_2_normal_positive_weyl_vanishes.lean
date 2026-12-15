module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_einstein_germ
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_germ_records
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_1_normal_frames
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_7_2_weyl_spinors

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter
open scoped Topology BigOperators

/-- Spin factors interchanged: positive free records all zero ⇒ the positive Weyl spinor read in a
radially parallel frame vanishes on the whole normal ball. -/
def T_7_2_normal_positive_weyl_vanishes : Prop :=
  ∀ (Λ : ℂ) (g : MetricField) (ρ : ℝ) (E : Point → Matrix Index Index ℂ),
    IsMarkedNormalEinsteinOn Λ g ρ → IsRadialFrameOn g ρ E →
    (∀ r, germPlusRecord Λ g r = 0) →
    ∀ x ∈ Metric.ball (0 : Point) ρ, ∀ A B C D : SpinIndex,
      positiveWeylSpinor Λ g E x A B C D = 0

end ProjectiveTwistorEinsteinGerms.Cards
