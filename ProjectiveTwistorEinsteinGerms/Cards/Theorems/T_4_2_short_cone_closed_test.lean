module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation
public import Mathlib.Topology.Sequences

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- The concrete projectivization is open. Relative closedness of any set of
projective pairs may be checked on convergent pairs of actual cone vectors. -/
def T_4_2_short_cone_closed_test : Prop :=
  ∀ (g : MetricField) (r : ℝ),
    let π := Quotient.mk (shortLineSetoid g r)
    IsOpenQuotientMap π ∧ ∀ E : Set (ShortDirection g r × ShortDirection g r),
      IsClosed E ↔ ∀ (u : ℕ → ShortNullCone g r × ShortNullCone g r) (q : ShortNullCone g r × ShortNullCone g r),
        (∀ n, (π (u n).1,π (u n).2) ∈ E) → Tendsto u atTop (𝓝 q) → (π q.1,π q.2) ∈ E
end ProjectiveTwistorEinsteinGerms.Cards
