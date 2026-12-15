module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section
namespace ProjectiveTwistorEinsteinGerms.Cards
open PlaneWaves CoordinateFields

/-- The actual affine-time velocity of the named geodesic flow is
holomorphic jointly in starting point, starting velocity and time. -/
def T_4_3_joint_flow_velocity : Prop :=
  ∀ (g : MetricField) (R K Tm : ℝ) (γ : Point → Point → ℂ → Point),
    IsGeodesicFlowOn g R K Tm γ →
    ∀ u ∈ flowDom R K Tm, DifferentiableAt ℂ
      (fun v : Point × Point × ℂ => deriv (γ v.1 v.2.1) v.2.2) u

end ProjectiveTwistorEinsteinGerms.Cards
