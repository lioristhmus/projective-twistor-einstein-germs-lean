module
public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section
noncomputable section
namespace ProjectiveTwistorEinsteinGerms.Cards
open Set

/-- Internal auxiliary card (§5): two holomorphic `0`-cochains `f, g` on the four-chart cover of
radius `r > 1` with the same `𝒪(1,1)` coboundary on all overlaps and the same values at the four
northern points `(0,0), (1,0), (0,1), (1,1)` agree on every chart domain. -/
def T_5_normalized_scalar_graph_uniqueness : Prop :=
  ∀ (r : ℝ), 1 < r → ∀ (f g : P1P1Chart → ℂ × ℂ → ℂ),
    IsP1P1Cochain0 r f → IsP1P1Cochain0 r g →
    (∀ σ τ, ∀ q ∈ p1p1Overlap r σ τ, p1p1CechDelta0 1 1 f σ τ q = p1p1CechDelta0 1 1 g σ τ q) →
    (∀ a b : Bool, let q : ℂ × ℂ := ((if a then 1 else 0),(if b then 1 else 0))
      f (false,false) q = g (false,false) q) →
    ∀ σ q, q ∈ p1p1ChartDomain r → f σ q = g σ q

end ProjectiveTwistorEinsteinGerms.Cards
