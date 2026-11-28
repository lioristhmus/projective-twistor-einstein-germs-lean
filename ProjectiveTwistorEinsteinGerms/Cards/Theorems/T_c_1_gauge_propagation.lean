module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_c_1_flat_linear

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Gauge propagation (manuscript 2987): if `h̄` is holomorphic on an open set `U` with
`□ h̄ = −2T` and `∂^a T_ab = 0` there, then each component of `β_b = ∂^a h̄_ab` satisfies
`□ β_b = 0` on `U`. -/
def T_c_1_gauge_propagation : Prop :=
  ∀ ε : ℂ, (ε = 1 ∨ ε = -1) →
    ∀ (U : Set C1Pt) (hb T : C1Field), IsOpen U → DifferentiableOn ℂ hb U →
      (∀ x ∈ U, ∀ a b, c1Box ε (c1Comp hb a b) x = -2 * T x a b) →
      (∀ x ∈ U, ∀ b, c1Div ε T b x = 0) →
        ∀ x ∈ U, ∀ b, c1Box ε (c1Div ε hb b) x = 0

end ProjectiveTwistorEinsteinGerms.Cards
