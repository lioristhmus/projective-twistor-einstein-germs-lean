module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The recovered metric on arbitrary vectors (manuscript 617, `g(v, w) = H(θ(v), θ(w))`):
`metricPair (rayMetric A ξ Hm y) w u = H_y(θ_y(w), θ_y(u))`, the definition of `rayMetric` on
the coordinate basis extended bilinearly. -/
def T_4_3_metric_pair_theta : Prop :=
  ∀ (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ξ : MPt → (Fin 6 → ℂ))
    (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) (y w u : MPt),
    metricPair (rayMetric A ξ Hm y) w u =
      bundleForm (Hm y) (rayTheta A ξ y w) (rayTheta A ξ y u)

end ProjectiveTwistorEinsteinGerms.Cards
