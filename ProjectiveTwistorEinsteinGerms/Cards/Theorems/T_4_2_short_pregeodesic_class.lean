module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_short_leaf_relation
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_hit_atlas

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Topology Filter WithLp

/-- Every connected holomorphic immersed null pregeodesic in the inner ball
projects to a single physical short-ray class. Its affine speed may vary freely. -/
def T_4_2_short_pregeodesic_class : Prop :=
  ∀ (g : MetricField) (F : Point → Matrix Index Index ℂ) (γ : Point → Point → ℂ → Point)
    (ρ₀ R K T r : ℝ), IsHitFlowData g F γ ρ₀ R K T → r ≤ R →
    ∀ (D : Set ℂ) (c : ℂ → Point) (P : ℂ → ShortDirection g r),
      IsOpen D → IsPreconnected D →
      (∀ t ∈ D, AnalyticAt ℂ c t ∧ shortRep (P t) (c t) (deriv c t) ∧
        ∃ accelCoeff : ℂ, deriv (deriv c) t + christoffelAction g (c t) (deriv c t) (deriv c t) = accelCoeff • deriv c t) →
      ∀ s ∈ D, ∀ t ∈ D, shortFlowRelated g γ r R K T (P s) (P t)
end ProjectiveTwistorEinsteinGerms.Cards
