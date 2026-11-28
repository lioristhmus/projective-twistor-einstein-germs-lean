module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_2_2_ray_frame
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The Einstein equation from normality (manuscript 640): if the projected middle curvature is
`θ(R(v, w)u - (Λ/3)(g(w, u) v - g(v, u) w))` for the recovered metric `g = rayMetric A ξ Hm`
(nondegenerate at `x`) and N1–N3 hold at `x`, then the trace in four dimensions,
`Ric_mid = Ric(g) - Λ g`, vanishes: `Ric(g) = Λ g` at `x` (library Ricci with the matrix
inverse of `g`). -/
def T_4_3_frame_einstein : Prop :=
  ∀ (Λ : ℂ) (A : MPt → Fin 6 → Fin 6 → (MPt →L[ℂ] ℂ)) (ιI ξ : MPt → (Fin 6 → ℂ))
    (Hm : MPt → Matrix (Fin 6) (Fin 6) ℂ) (x : MPt),
    (rayMetric A ξ Hm x).det ≠ 0 →
    (∀ v w u : MPt,
      rayProj Λ (Hm x) (ιI x) (ξ x) ((rayCurv A x v w).mulVec (rayTheta A ξ x u)) =
        rayTheta A ξ x (fun m =>
          (∑ a, ∑ b, ∑ c, v a * w b * u c *
            raisedCurvature (rayMetric A ξ Hm)
              (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm))
              x a b c m) -
          (Λ / 3) * (metricPair (rayMetric A ξ Hm x) w u * v m -
            metricPair (rayMetric A ξ Hm x) v u * w m))) →
    IsRegularNormalAt Λ A ιI ξ Hm x →
    ∀ b c, WaveMetricGeometry.ricci (rayMetric A ξ Hm)
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse (rayMetric A ξ Hm)) x b c =
      Λ * rayMetric A ξ Hm x b c

end ProjectiveTwistorEinsteinGerms.Cards
