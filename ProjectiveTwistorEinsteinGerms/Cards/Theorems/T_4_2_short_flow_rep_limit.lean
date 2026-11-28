module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- A convergent sequence of actual projective flow lifts in a buffered
parent retains both the limiting flow position and the projective velocity. -/
def T_4_2_short_flow_rep_limit : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r : ℝ), IsHitFlowData g F γ ρ₀ R K T →
    ∀ (q : Point × Point × ℂ) (u : ℕ → Point × Point × ℂ)
      (P : ShortDirection g r) (A : ℕ → ShortDirection g r),
      q ∈ flowDom R K T → 1/100 < ‖q.2.1‖ →
      Tendsto u atTop (𝓝 q) → Tendsto A atTop (𝓝 P) →
      (∀ n, shortRep (A n) (γ (u n).1 (u n).2.1 (u n).2.2)
                            (deriv (γ (u n).1 (u n).2.1) (u n).2.2)) →
      shortRep P (γ q.1 q.2.1 q.2.2) (deriv (γ q.1 q.2.1) q.2.2)
end ProjectiveTwistorEinsteinGerms.Cards
