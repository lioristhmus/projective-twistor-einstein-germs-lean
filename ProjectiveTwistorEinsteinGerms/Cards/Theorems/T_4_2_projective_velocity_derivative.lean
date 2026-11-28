module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open FixedTangent PlaneWaves CoordinateFields Topology Filter


/-- A varying holomorphic representative of the projective velocity can be
used to test for a null pregeodesic. The scalar relating the representatives
is recovered locally, with no holomorphic choice supplied as an assumption. -/
def T_4_2_projective_velocity_derivative : Prop :=
  ∀ (g : MetricField) (c k : ℂ → Point) (p : ℂ),
    AnalyticAt ℂ c p → AnalyticAt ℂ k p → k p ≠ 0 → deriv c p ≠ 0 →
    (∀ᶠ t in 𝓝 p, ∃ b : ℂ, deriv c t = b • k t) →
    ((∃ a : ℂ, deriv (deriv c) p + christoffelAction g (c p) (deriv c p) (deriv c p) = a • deriv c p) ↔
     (∃ b : ℂ, deriv k p + christoffelAction g (c p) (deriv c p) (k p) = b • k p))
end ProjectiveTwistorEinsteinGerms.Cards
