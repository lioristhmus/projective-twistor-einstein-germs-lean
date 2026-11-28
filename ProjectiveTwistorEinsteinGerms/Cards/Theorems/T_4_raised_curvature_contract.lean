module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- The library curvature contracted with three vectors:
`R(v, w)u = ∂_v(Γ(w, u)) - ∂_w(Γ(v, u)) + Γ(v, Γ(w, u)) - Γ(w, Γ(v, u))` (constant `v, w, u`,
`∂` the coordinate-line derivatives of the Christoffel symbols of `g`, inverse
`ordinaryMetricInverse g`). -/
def T_4_raised_curvature_contract : Prop :=
  ∀ (g : MetricField) (x v w u : Point) (m : Index),
    (∑ a, ∑ b, ∑ c, v a * w b * u c * raisedCurvature g
      (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) x a b c m) =
      (∑ a, v a * ∑ b, ∑ c, w b * u c * coordPartial a (fun y => connection g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y b c m) x) -
      (∑ a, w a * ∑ b, ∑ c, v b * u c * coordPartial a (fun y => connection g
        (ActualMetricCovariantSlotCommutator.ordinaryMetricInverse g) y b c m) x) +
      christoffelAction g x v (christoffelAction g x w u) m -
      christoffelAction g x w (christoffelAction g x v u) m

end ProjectiveTwistorEinsteinGerms.Cards
