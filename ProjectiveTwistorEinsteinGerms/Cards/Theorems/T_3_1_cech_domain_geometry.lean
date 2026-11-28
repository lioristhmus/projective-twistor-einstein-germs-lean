module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_cech_chart

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- Basic geometry of the standard neighborhoods: chart pieces and overlap are open;
the transition maps the overlap to itself and is an involution there; the sets
shrink with `δ` and `ρ`; and for `0 < δ`, `1 < ρ` the two chart pieces cover the
whole zero line (north points `(0, ζ)` with `|ζ| < ρ`, the rest in the south piece). -/
def T_3_1_cech_domain_geometry : Prop :=
  ∀ δ ρ : ℝ,
    IsOpen (cechChartDomain δ ρ) ∧ IsOpen (cechOverlapDomain δ ρ) ∧
    (∀ p ∈ cechOverlapDomain δ ρ,
        cechSouthCoord p ∈ cechOverlapDomain δ ρ ∧ cechSouthCoord (cechSouthCoord p) = p) ∧
    (∀ δ' ρ' : ℝ, δ' ≤ δ → ρ' ≤ ρ →
        cechChartDomain δ' ρ' ⊆ cechChartDomain δ ρ ∧
          cechOverlapDomain δ' ρ' ⊆ cechOverlapDomain δ ρ) ∧
    (0 < δ → 1 < ρ → ∀ z : ℂ,
        ((0 : CechFiber), z) ∈ cechChartDomain δ ρ ∨
          (z ≠ 0 ∧ cechSouthCoord ((0 : CechFiber), z) ∈ cechChartDomain δ ρ))

end ProjectiveTwistorEinsteinGerms.Cards
