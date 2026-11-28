module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The Čech differential of a holomorphic family of `0`-cochains is a holomorphic family of
`1`-cochains: for every complex normed space `E`, set `P ⊆ E`, integers `a, b` and radius `R`,
if `f` satisfies `IsP1P1Family0 P R f`, then `(σ, τ, t) ↦ δ(f(t))_{στ}` satisfies
`IsP1P1Family1 P R`. -/
def T_p1p1_cech_delta0_family : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (P : Set E) (a b : ℤ) (R : ℝ)
    (f : P1P1Chart → E → ℂ × ℂ → ℂ),
    IsP1P1Family0 P R f →
      IsP1P1Family1 P R (fun σ τ t => p1p1CechDelta0 a b (fun ρ => f ρ t) σ τ)

end ProjectiveTwistorEinsteinGerms.Cards
