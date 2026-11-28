module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Set

/-- Local continuous, coordinate-normalized representatives in the actual
projective metric-null cone over the inner ball. -/
def T_4_2_short_local_representatives : Prop :=
  ∀ (g : MetricField) (r : ℝ) (P : ShortDirection g r),
    ∃ (i : Index) (U : Set (ShortDirection g r)) (L : ShortDirection g r → Point × Point),
      IsOpen U ∧ P ∈ U ∧ ContinuousOn L U ∧
      ∀ Q ∈ U, shortRep Q (L Q).1 (L Q).2 ∧ (L Q).2 i = 1
end ProjectiveTwistorEinsteinGerms.Cards
