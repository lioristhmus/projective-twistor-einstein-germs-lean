module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_ray_base_pullback
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Base pullback by a holomorphic germ with the identity marked derivative
preserves the regular-normal ray object. The metric recovered from the relabeled
incidence is the actual pullback of any metric recovered from the original. -/
def T_4_3_ray_object_pullback : Prop :=
  ∀ (Λ : ℂ) (ι : Type) (S : RayTuple ι) (F : MPt → MPt),
    AnalyticAt ℂ F 0 → F 0 = 0 → HasFDerivAt F (ContinuousLinearMap.id ℂ MPt) 0 →
    IsRayObjectT Λ S →
    IsRayObjectT Λ (rayBasePullback F S) ∧
      ∀ g, RayRecoversT S g →
        RayRecoversT (rayBasePullback F S) (ActualNonlinearMetricPullback.pullback F g)

end ProjectiveTwistorEinsteinGerms.Cards
