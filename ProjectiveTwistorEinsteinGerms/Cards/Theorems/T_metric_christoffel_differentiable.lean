module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Christoffel symbols of a holomorphic nondegenerate metric germ are differentiable: if every
entry of the metric field `g` is complex differentiable and `det (g x) ≠ 0` at every point `x`
near the mark, then near the mark every Christoffel symbol
`connection g (ordinaryMetricInverse g) · a b m` is complex differentiable. -/
def T_metric_christoffel_differentiable : Prop :=
  ∀ g : MetricField,
    (∀ᶠ x in nhds (0 : Point), (∀ a b, DifferentiableAt ℂ (fun y => g y a b) x) ∧
      (g x).det ≠ 0) →
    ∀ᶠ x in nhds (0 : Point), ∀ a b m, DifferentiableAt ℂ (fun y => connection g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y a b m) x

end ProjectiveTwistorEinsteinGerms.Cards
