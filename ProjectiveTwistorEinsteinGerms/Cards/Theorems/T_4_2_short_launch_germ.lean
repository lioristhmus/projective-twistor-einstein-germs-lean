module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Topology Filter WithLp

/-- A small disc of every admissible nonzero null geodesic is one short
step inside the Hermitian inner ball, with all restart conditions satisfied. -/
def T_4_2_short_launch_germ : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r : ℝ), IsHitFlowData g F γ ρ₀ R K T → r ≤ R →
    ∀ (x k : Point), ‖(toLp 2 x : EuclideanSpace ℂ Index)‖ < r → ‖k‖ < K → k ≠ 0 →
      metricPair (g x) k k = 0 →
      ∀ᶠ t in 𝓝 (0 : ℂ), ∀ P Q : ShortDirection g r,
        shortRep P x k → shortRep Q (γ x k t) (deriv (γ x k) t) →
        shortFlowStep g γ r R K T P Q
end ProjectiveTwistorEinsteinGerms.Cards
