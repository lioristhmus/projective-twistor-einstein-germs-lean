module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_3_ray_base_pullback
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_4_isometry_via

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The connection, curvature, soldering map and recovered metric under base pullback
in the same frame fibers (manuscript 613–644). The derivative of the reparametrization
is the actual complex Fréchet derivative. -/
def T_4_3_ray_frame_pullback : Prop :=
  ∀ (F : MPt → MPt) (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ))
    (ξ : MPt → Fin 6 → ℂ) (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) (x : MPt),
    AnalyticAt ℂ F x → (∀ l k, DifferentiableAt ℂ (fun y => A y l k) (F x)) →
      DifferentiableAt ℂ ξ (F x) →
    (∀ l k, DifferentiableAt ℂ (fun y => rayPullbackConnection F A y l k) x) ∧
    (∀ v, rayTheta (rayPullbackConnection F A) (ξ ∘ F) x v =
      rayTheta A ξ (F x) (fderiv ℂ F x v)) ∧
    (∀ v w, rayCurv (rayPullbackConnection F A) x v w =
      rayCurv A (F x) (fderiv ℂ F x v) (fderiv ℂ F x w)) ∧
    ActualNonlinearMetricPullback.pullback F (rayMetric A ξ Hm) x =
      rayMetric (rayPullbackConnection F A) (ξ ∘ F) (Hm ∘ F) x

end ProjectiveTwistorEinsteinGerms.Cards
