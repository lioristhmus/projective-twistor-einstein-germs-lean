module

public import ProjectiveTwistorEinsteinGerms.Cards.Definitions.D_p1p1_cech

@[expose] public section

namespace ProjectiveTwistorEinsteinGerms.Cards

/-- The `𝒪(a,b)` transitions compose on triple overlaps: reading from `υ` to `τ` and then from
`τ` to `σ` is reading from `υ` to `σ`, at every point of `U_σ ∩ U_τ ∩ U_υ` (in `σ`-coordinates)
of the four-chart product cover of radius `R`. -/
def T_p1p1_cech_read_comp : Prop :=
  ∀ (a b : ℤ) (R : ℝ) (σ τ υ : P1P1Chart) (g : ℂ × ℂ → ℂ),
    ∀ p ∈ p1p1Overlap3 R σ τ υ,
      p1p1Read a b σ τ (p1p1Read a b τ υ g) p = p1p1Read a b σ υ g p

end ProjectiveTwistorEinsteinGerms.Cards
