module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- For convergent directions and concrete representatives, the limiting
position and limiting nonzero velocity represent the limiting direction. -/
def T_4_2_short_rep_limits : Prop :=
  ∀ (g : MetricField) (r : ℝ) (P : ShortDirection g r) (x v : Point)
    (A : ℕ → ShortDirection g r) (X V : ℕ → Point),
    Tendsto A atTop (𝓝 P) → Tendsto X atTop (𝓝 x) → Tendsto V atTop (𝓝 v) →
    v ≠ 0 → (∀ n, shortRep (A n) (X n) (V n)) → shortRep P x v

end ProjectiveTwistorEinsteinGerms.Cards
