module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields Filter Topology

/-- The coordinate Christoffel symbols `Γ^m_{ab} = connection g inv x a b m` of a metric field
that is symmetric near `x`, with `g x · inv x = 1`, are torsion-free and metric at `x`:
`Γ^m_{ab} = Γ^m_{ba}` and `∂_a g_{bc} = Σ_m (Γ^m_{ab} g_{mc} + Γ^m_{ac} g_{bm})`. -/
def T_4_christoffel_levi_civita : Prop :=
  ∀ (g inv : MetricField) (x : Point), g x * inv x = 1 →
    (∀ᶠ y in 𝓝 x, ∀ a b, g y a b = g y b a) →
    (∀ a b m, connection g inv x a b m = connection g inv x b a m) ∧
    (∀ a b c, metricFirst g x a b c =
      ∑ m, (connection g inv x a b m * g x m c + connection g inv x a c m * g x b m))

end ProjectiveTwistorEinsteinGerms.Cards
