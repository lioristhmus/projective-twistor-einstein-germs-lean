module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_4_2_canonical_ray

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

open FixedTangent PlaneWaves CoordinateFields

/-- Uniqueness of the Levi-Civita connection at a point (Koszul): if `g x` is symmetric with
`g x · inv x = 1`, and coefficients `Γ a b m` (`∇_a ∂_b = Σ_m Γ a b m ∂_m`) are torsion-free and
metric at `x` (`∂_a g_{bc} = Σ_m (Γ a b m g_{mc} + Γ a c m g_{bm})`), then they are the
coordinate Christoffel symbols `connection g inv x a b m`. -/
def T_4_3_levi_civita_unique : Prop :=
  ∀ (g inv : MetricField) (x : Point) (Γ : Index → Index → Index → ℂ),
    g x * inv x = 1 → (∀ a b, g x a b = g x b a) →
    (∀ a b m, Γ a b m = Γ b a m) →
    (∀ a b c, metricFirst g x a b c = ∑ m, (Γ a b m * g x m c + Γ a c m * g x b m)) →
    ∀ a b m, Γ a b m = connection g inv x a b m

end ProjectiveTwistorEinsteinGerms.Cards
